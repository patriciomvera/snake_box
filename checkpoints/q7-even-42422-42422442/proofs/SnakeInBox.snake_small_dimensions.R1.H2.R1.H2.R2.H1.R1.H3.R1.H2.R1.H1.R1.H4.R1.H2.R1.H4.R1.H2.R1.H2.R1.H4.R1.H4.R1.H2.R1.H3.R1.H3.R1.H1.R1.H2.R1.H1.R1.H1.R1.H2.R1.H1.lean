import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304157634752) (lf 9445831934216913190948) (lf 57349)) (node (lf 810742502202318980) (lf 711647912404434960) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325167) (lf 1144006672785342504) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 116011630624824) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3309875) (lf 1071984262045827120) (lf 110510650499207)) (node (lf 11611234443) (lf 113261241024536) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 113262583349326) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 639585917098639368) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3408241) (lf 1044938474891575356) (lf 113810124955787)) (node (lf 16308920467) (lf 900806791724777500) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 1071972719187050508) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 9445615748240659480588) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080579607) (lf 107212987695134) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 116554675683356) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 950357389050527782) (lf 16711885001) (lf 16711885001)) (node (lf 16980599019) (lf 8781505944386189901844) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1153012772662345766) (lf 1089541)) (node (lf 127005875364007) (lf 7600977371862391160848) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 112161729544268) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1044951124644003900) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3178821) (lf 8781496953679609561138) (lf 2885804043)) (node (lf 26941189349415) (lf 98962489376792) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 954875277631717452) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411798191) (lf 6936723444023752441864) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854089) (lf 3391869) (lf 1071971067906326608) (lf 26939175854089)) (node (lf 31339638464533) (lf 1134999473395925020) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 122605076840462) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 1071934784022183950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671579275) (lf 12885688355) (lf 10671579275) (lf 10671579275)) (node (lf 12684976283) (lf 6715398556030482104350) (lf 12684976283) (lf 12684976283)) (node (lf 1827019) (lf 1153044111294464038) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672121417788) (lf 6567788577942053109796) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 846770195682263082) (lf 11074117765)) (node (lf 31338833174537) (lf 116553869918232) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 1116998272382074926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 950373883738456132) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474236461066) (lf 3440975) (lf 936852081955274808) (lf 9887797112474236461066)) (node (lf 61027123585039) (lf 136352327729176) (lf 61027123585039) (lf 61027123585039)) (node (lf 990906280989769868) (lf 1004393985495842824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449944113) (lf 1098953083654176776) (lf 7449944113) (lf 7449944113))) (node (node (lf 79724123619464) (lf 13086457880) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 918829986595848220) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 950373880517230612) (lf 729111) (lf 729111)) (node (lf 16712130791) (lf 6567806583544469602324) (lf 16712130791) (lf 16712130791))) (node (node (lf 999903581552459918) (lf 136352529055840) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570810909) (lf 105563720253470) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 14160429104) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 1071946878650023972) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 134148203675696) (lf 11208351879)) (node (lf 128104447385737) (lf 1116979577059786776) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1116991671688233012) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1099005866588143720) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3375457) (lf 1071984262045827128) (lf 43433863667727)) (node (lf 3288719401) (lf 116554675683352) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 122604674187272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 6936615359831718608908) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 107214061027356) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 112163071557660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 950362886474530852) (lf 1630359) (lf 1630359)) (node (lf 141303956300021) (lf 801722104780570644) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 319523) (lf 1116971880478343184) (lf 319523) (lf 319523)) (node (lf 69823216672815) (lf 864786797241417768) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 950363986925699122) (lf 1826975) (lf 1826975)) (node (lf 8658083961) (lf 90167201693732) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 936839987327270950) (lf 77978150488493595035746308)) (node (lf 1026919682631049348) (lf 819749699845537808) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551833759) (lf 810743601981456430) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 127558314950712) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3522871) (lf 134148204101680) (lf 110512261111941)) (node (lf 1053937981860438154) (lf 139649520484376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262138234951729288) (lf 1135023667215827028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 6567707497755597504520) (lf 7315742797) (lf 7315742797))) (node (node (lf 6420178585566483398790) (lf 3228021) (lf 1153024867290677308) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 1116979577059786780) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 950349690858405902) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676557187076642734132) (lf 9445804899425009385484) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 138551552737404) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 136347495694364) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 1004406082137194534) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 936830093601931284) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 9445579733737291612198) (lf 4630585349)) (node (lf 1035927981531660455) (lf 9150539902853831098384) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 97926681115941660810297348) (lf 138550008840288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 103361341546556) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3293509) (lf 9445588747533616136242) (lf 11476770955)) (node (lf 34637904994343) (lf 918834384642424856) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1135023662652194900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983758) (lf 765686707202113544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1140957193) (lf 3539325) (lf 1071984262045859944) (lf 1140957193)) (node (lf 64325524299813) (lf 100067101294620) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974708232082422267924) (lf 950349691261059092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 1152999578523238414) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4093878299) (lf 139651064529022) (lf 4093878299) (lf 4093878299)) (node (lf 16845889715) (lf 9297942726354516951070) (lf 16845889715) (lf 16845889715)) (node (lf 2056403) (lf 116009885696042) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 8560036937906308562980) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 97860293378096) (lf 13221798021)) (node (lf 26940786647049) (lf 139646432673816) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 954858784957300782) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1071972722945146948) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 3391829) (lf 1098981670956531768) (lf 112709673787531)) (node (lf 131403384971431) (lf 954873077803057176) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 950357387037261832) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315726417) (lf 846751503984590856) (lf 7315726417) (lf 7315726417))) (node (node (lf 114358941221000) (lf 107214597963800) (lf 114358941221000) (lf 114358941221000)) (node (lf 1098981675319574676) (lf 1135002771930857500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777875) (lf 122605479493652) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 801722100888240148) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612369) (lf 79166716444688) (lf 2080612369) (lf 2080612369)) (node (lf 12953559221) (lf 900806793335734302) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 122608297689136) (lf 8389369885) (lf 8389369885)) (node (lf 141304358953199) (lf 6936777502612443775012) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7305658333200028598407) (lf 3260715) (lf 1044938474622779440) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 810740295393411096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 105565330866230) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425608) (lf 130856849883244) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590043146) (lf 3490145) (lf 140746079174712) (lf 81605370723245044590043146)) (node (lf 1466419) (lf 136347495694360) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1099000913752653832) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 9002677717688710758412) (lf 16846332147) (lf 16846332147))) (node (node (lf 83417800140907063963435012) (lf 12885450780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 136352327729180) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 1044951123033391140) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283609) (lf 882786895388934164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10773132748219717271556) (lf 756683904920027152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575599) (lf 7527091329569755938856) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1044957721042681906) (lf 942181) (lf 942181)) (node (lf 70926889590881) (lf 7674692301558441803812) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1153012772662280230) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 810727104206766096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922748) (lf 1116988376643207214) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 130856849883192) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 846774590507515954) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 95663954444312) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 139650862661728) (lf 5302231115) (lf 5302231115)) (node (lf 8523735147) (lf 6125057697579801018376) (lf 8523735147) (lf 8523735147))) (node (node (lf 7600842271574581174406) (lf 3408249) (lf 8781587032269226901566) (lf 7600842271574581174406)) (node (lf 33538661834773) (lf 783718697226534940) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912791167120) (lf 950357387439915022) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104664576213) (lf 6936741461720796839950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 819742003734659206) (lf 107214061436974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308765289750364200) (lf 1144052852273938460) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 614427) (lf 1044951123167608870) (lf 614427) (lf 614427)) (node (lf 68727732084845) (lf 9003056024455457079316) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 1153012772662771750) (lf 2483200005)) (node (lf 1384489) (lf 11542954008) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 6715425586424339398702) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 1098994320172548156) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3424585) (lf 8781695112063214223410) (lf 11476885643)) (node (lf 61027123601455) (lf 1116992771199516696) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724082829) (lf 14965956656) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 936823494652854280) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 44533509398541) (lf 3441023) (lf 1153052355081388140) (lf 44533509398541)) (node (lf 103915996995749) (lf 113261241024540) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 116008409235476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 7674584206371291693076) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537050976269) (lf 109964249792584) (lf 33537050976269) (lf 33537050976269)) (node (lf 16845791403) (lf 810734800788160542) (lf 16845791403) (lf 16845791403)) (node (lf 2056347) (lf 950367284923760682) (lf 2056347) (lf 2056347)) (node (lf 1153060609606975708) (lf 765702100364902436) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 1071954575231434800) (lf 2617319431)) (node (lf 57727112224777) (lf 810734797835190296) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 819754094670823476) (lf 15503777927) (lf 15503777927)) (node (lf 8121032805) (lf 116012436258896) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 3539285) (lf 1098986069003108408) (lf 112711552868493)) (node (lf 105015105872015) (lf 927853678659469336) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 1004406080123928584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315529777) (lf 7674728314962298044424) (lf 7315529777) (lf 7315529777))) (node (node (lf 10403094675) (lf 113262784528408) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 954862082686615580) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 950350791846445092) (lf 1777815) (lf 1777815)) (node (lf 2039929) (lf 1044916484390125588) (lf 2039929) (lf 2039929))) (node (node (lf 6509813777) (lf 810727101253746704) (lf 6509813777) (lf 6509813777)) (node (lf 16980091061) (lf 1134993975838244894) (lf 16980091061) (lf 16980091061)) (node (lf 138553297895628) (lf 14966161456) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445881521099733975230) (lf 8560090981101837107236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 1044939574134423600) (lf 40134926082057)) (node (lf 1342097980609806346) (lf 92365419511832) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 128106595147913) (lf 1144014369366736950) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 1099009165123027054) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113809185431691) (lf 3342691) (lf 8781505966376422457404) (lf 113809185431691)) (node (lf 11289920812058490978322) (lf 1144050653250650136) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436465225) (lf 116007872364556) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 1152998479011119116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 13087014940) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 109957605818396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 1071972720797663268) (lf 6510288969) (lf 6510288969)) (node (lf 1153058410315284696) (lf 1098959680723943444) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10773348927598900822020) (lf 105562780172304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691372703) (lf 105564391342120) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 1098994319501459506) (lf 942187) (lf 942187)) (node (lf 141304359002305) (lf 9002857874867945439268) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 936839987327336486) (lf 1204363)) (node (lf 100616656707719) (lf 105562780729360) (lf 100616656707719) (lf 100616656707719)) (node (lf 17181450428) (lf 100067101638710) (lf 17181450428) (lf 17181450428)) (node (lf 7315693605) (lf 140752454680632) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3309885) (lf 1071954575231483954) (lf 1138699)) (node (lf 103365704237196) (lf 900818886352863256) (lf 103365704237196) (lf 103365704237196)) (node (lf 13893197963) (lf 7600977402648716738632) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 6936714436824497684488) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 3506553) (lf 1153029265337188420) (lf 1140973581)) (node (lf 64324987412501) (lf 918826688060915740) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 950363984509779982) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 8781451897892126474254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410057) (lf 1135014320561684532) (lf 3825410057) (lf 3825410057)) (node (lf 12819341467) (lf 756691605259616286) (lf 12819341467) (lf 12819341467)) (node (lf 1810643) (lf 1071972720931880998) (lf 1810643) (lf 1810643)) (node (lf 68726792364093) (lf 1153002877058121748) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 57727112241189) (lf 12885131288) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840311429) (lf 819750796135940142) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1153044112770859068) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3457357) (lf 1098976173398786098) (lf 42333143965709)) (node (lf 61026049810447) (lf 112163071557656) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510062301325) (lf 1004380791356112904) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 9002812823478508863496) (lf 7449976913) (lf 7449976913))) (node (node (lf 79724190736521) (lf 107212047581200) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 138550008840220) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 122605479067668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 747678905762365460) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 1144026468625399884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004373065121946) (lf 9371765731446508404766) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6510321741) (lf 1098994318964588586) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 846766893926055972) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 114354578456624) (lf 10134560903)) (node (lf 57728185999369) (lf 918821190502694936) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 918833286473154612) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 127557509677160) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891648401546) (lf 3359067) (lf 1071971067906097208) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 954876376337989656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717199) (lf 1004417075240370184) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380159482921549904) (lf 9002947931467330224136) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 12013756563) (lf 138551552344088) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 954863182198259740) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827015) (lf 950357388916310052) (lf 1827015) (lf 1827015)) (node (lf 113643749955258445950812216) (lf 1153002877057630228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6509764625) (lf 918813493921251344) (lf 6509764625) (lf 6509764625)) (node (lf 139101174472877) (lf 9372080983420424912926) (lf 139101174472877) (lf 139101174472877)) (node (lf 1040479) (lf 140752454680624) (lf 1040479) (lf 1040479)) (node (lf 2105473) (lf 9445534696641506197540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 1071971067906097200) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 100067101294616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107668906181) (lf 927853686309896268) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 5239505895649074839560) (lf 8255283307) (lf 8255283307))) (node (node (lf 96217938927759) (lf 3309933) (lf 8560226102284798001212) (lf 96217938927759)) (node (lf 12148170899) (lf 783713199668314140) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 950367282910494732) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867109) (lf 1098955282677432332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 954862087049461892) (lf 878297595452440606) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 1144026463994478620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 1153044111160246308) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 846758101054357524) (lf 2056315) (lf 2056315))) (node (node (lf 99517145063557) (lf 79171279880208) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 7822338313941447966760) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 116011093688376) (lf 1925349) (lf 1925349)) (node (lf 1157564759124410560) (lf 9002947946860493013028) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 6936741474914936373286) (lf 90117)) (node (lf 1026919682631073957) (lf 864783497095872528) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325151) (lf 9298275998224501112872) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 116012436029496) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111943) (lf 3391797) (lf 1099005860212703280) (lf 110512261111943)) (node (lf 15772000427) (lf 116559775957016) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 1135020368680943694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 6936615357632695353352) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3441009) (lf 9445777904215524180028) (lf 96217938911367)) (node (lf 1089971177462849682) (lf 918821190502694940) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510223377) (lf 1098994316951322636) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582389300) (lf 9445669791436188024844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3691192343) (lf 1135014319085289502) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 1117009263874179100) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006204616) (lf 116009617260582) (lf 136354006204616) (lf 136354006204616)) (node (lf 2072827) (lf 9002866873271107174420) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3293453) (lf 8560136018197622521894) (lf 872488965)) (node (lf 127005338427527) (lf 918813495263854608) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 116559776055380) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044957721713770556) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3195205) (lf 9002857882564526833714) (lf 5033287691)) (node (lf 34637904994347) (lf 1116991671687872536) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 9298113888429124780108) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452495) (lf 7674593206973476683784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 3416479) (lf 1153035862406955088) (lf 44531361898505)) (node (lf 64325255864357) (lf 1144006672784883740) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1071972719321268238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 1152999578522812430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302683) (lf 12885688387) (lf 1302683) (lf 1302683)) (node (lf 16845873323) (lf 864786796570329118) (lf 16845873323) (lf 16845873323)) (node (lf 2056415) (lf 116009885630506) (lf 2056415) (lf 2056415)) (node (lf 114852675792886373586534460) (lf 747687701855387684) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 9445579735936314867754) (lf 13221601413)) (node (lf 57728185999399) (lf 6442680344) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 1135012670891589678) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1044951125180874820) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 1044938474622779448) (lf 9887797112474035109892)) (node (lf 91277957943850287122137102) (lf 138551351017496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990904631520952460) (lf 950352988990685192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657952817) (lf 1152996279987929096) (lf 8657952817) (lf 8657952817))) (node (node (lf 936828446616682632) (lf 107212987154456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 927837185984806940) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 1044951121959649300) (lf 974919) (lf 974919)) (node (lf 16712130743) (lf 765693304271880212) (lf 16712130743) (lf 16712130743))) (node (node (lf 999903581552427150) (lf 138551552344160) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 173726931255324) (lf 1116998271308333086) (lf 173726931255324) (lf 173726931255324)) (node (lf 6241820701) (lf 14965735472) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 1098968476816900132) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 140746078748720) (lf 13355835527)) (node (lf 92919873962120) (lf 1134993975837704216) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729796874249) (lf 1135006070466150452) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1099005867393450088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81604190059559036492267526) (lf 3408225) (lf 1153049056546455608) (lf 81604190059559036492267526)) (node (lf 3288719377) (lf 1117009263874179096) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 1071972718918615048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 7674485122781442850828) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 107214463729692) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 113262583201820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 1004406082002976804) (lf 2023575) (lf 2023575)) (node (lf 136905775554793) (lf 9002812830075578630164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 1134986279256260624) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 864790095776350248) (lf 69823216672799) (lf 69823216672799)) (node (lf 106390194929471084095537232) (lf 950367285460631602) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023808609) (lf 1071946878650089508) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1044926379994775590) (lf 1106053)) (node (lf 1368103) (lf 105564660170768) (lf 1368103) (lf 1368103)) (node (lf 140200551768223) (lf 819750801236213806) (lf 140200551768223) (lf 140200551768223)) (node (lf 1089999768121016514) (lf 14160855096) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 110512261177481) (lf 3178809) (lf 140746079174704) (lf 110512261177481)) (node (lf 103915460059301) (lf 810743593928343576) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 1144030866470584404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501005) (lf 666607515399782408) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 9445804925813288452156) (lf 7600770206283894702214)) (node (lf 31339638579221) (lf 1134993975837704220) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 1004393985898496014) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028083) (lf 6567779558648170446862) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546503) (lf 878300895061114926) (lf 10671546503) (lf 10671546503)) (node (lf 66524279119897) (lf 138546787385372) (lf 66524279119897) (lf 66524279119897)) (node (lf 761883) (lf 1004407181648838694) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 9002947938064399990804) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3260687) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 1035923583082487942) (lf 9298275985030361579536) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115943859833552900) (lf 139649520484448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 122608163848252) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3342661) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 26941189316623) (lf 927841584031383576) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1144030862041153620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 7674611221371986198536) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 26939175837705) (lf 3359103) (lf 1153049056546488424) (lf 26939175837705)) (node (lf 64325524299797) (lf 12886310940) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771093) (lf 950350790772703252) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513108) (lf 6567779561946705330196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946329101) (lf 918844288233209928) (lf 1946329101) (lf 1946329101)) (node (lf 12819194011) (lf 9371729702649489375262) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 122606955462698) (lf 1728667) (lf 1728667)) (node (lf 141304224719037) (lf 8781397866791225835556) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 846774590507466800) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 756691601501437976) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 1135002771931267118) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 1098994320709419076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3424597) (lf 1153024867290284088) (lf 112711552835723)) (node (lf 105015105904783) (lf 109957605818392) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 116007603994632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726385) (lf 8781496930589865377800) (lf 7315726385) (lf 7315726385))) (node (node (lf 1204243) (lf 13087801368) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1144009971319816220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 1071972719723921428) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 81367618945044) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509813789) (lf 711647907975200784) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 927828391100006430) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 116011630624816) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953151) (lf 7010564478907416199204) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1122313) (lf 3309867) (lf 103361341259824) (lf 1122313)) (node (lf 127554691580040) (lf 105564390883352) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912455614661) (lf 1116998272918945846) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425576) (lf 134154579509356) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 1153052355081388088) (lf 81605370723245044590043142)) (node (lf 11289650596080848748562) (lf 138546787385368) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53331750412365) (lf 1153044109281198088) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 6567779557548658819084) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 13087801372) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322675) (lf 138551351017500) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 1044957720103157796) (lf 5973385289) (lf 5973385289)) (node (lf 141303956185305) (lf 936830091722686484) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10773348927599102173218) (lf 94567663894544) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953575583) (lf 7822239234749645635624) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 116010422992946) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 8560136017098110894116) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 801731996895559718) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9150395787665754980368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 105565197271092) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 134154579509304) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812293645844612) (lf 3178813) (lf 882803388063350834) (lf 900812293645844612)) (node (lf 846771849111306380) (lf 1135002771930857496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893214411) (lf 1135043458425127032) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 738665108900970504) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 9445804926912800079934) (lf 7600842271574514024582)) (node (lf 64325524299827) (lf 819747494782369820) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912656949392) (lf 116008006647822) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664576181) (lf 846754799298150414) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677893641) (lf 1144021519413788718) (lf 1677893641) (lf 1677893641)) (node (lf 11511308765289750364184) (lf 6420223629252828135454) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1007643) (lf 1044957720237375526) (lf 1007643) (lf 1007643)) (node (lf 68727732019261) (lf 9445777882225291624468) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 846770192460939306) (lf 4630683653)) (node (lf 26940786663461) (lf 95660598853656) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 864790096179003438) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1153024867290472508) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3457353) (lf 9003056040948131495986) (lf 13624500363)) (node (lf 61026184060943) (lf 1135007169977434136) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 950336496316022792) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 1044909887320358920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473609) (lf 3473791) (lf 1153055653616320620) (lf 3288473609)) (node (lf 103915996995733) (lf 116559775957020) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 122605479002132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 9002749779680795328532) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663780156267462668) (lf 1135017070347386952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 855787295240175770) (lf 864791194616905758) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9224371956932425629850) (lf 950373881993625642) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153060609606975676) (lf 9002776810074652622884) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 1098976173398310960) (lf 2617368583)) (node (lf 31339370061833) (lf 819741997224149016) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 954868686199095348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 122609506025552) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3359063) (lf 1153029265336860728) (lf 112711552835717)) (node (lf 131404458746023) (lf 954875276826345496) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 950363984107126792) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657903665) (lf 8560226073697495678984) (lf 8657903665) (lf 8657903665))) (node (node (lf 12013707411) (lf 116561319460888) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 98962489376796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 1004393987374891044) (lf 1728711) (lf 1728711)) (node (lf 66528306077753) (lf 81371108605972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946361873) (lf 819734300642705424) (lf 1946361873) (lf 1946361873)) (node (lf 16980091053) (lf 1144001175227203614) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 130856849883184) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 801730900873592868) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 1153029265336860720) (lf 79790579942186610048679940)) (node (lf 1342130966160039970) (lf 1116985074618007576) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 119311039013061) (lf 918844288031883336) (lf 119311039013061) (lf 119311039013061)) (node (lf 1117020815994978472) (lf 1099009165928333422) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 87420906365063) (lf 3342697) (lf 9445588753031174275132) (lf 87420906365063)) (node (lf 11289920813158002606098) (lf 1144052852273938456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223439) (lf 122604942131212) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 801717703244398604) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 136352529055772) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974220161190) (lf 1144024264971190300) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 1071979317867429924) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 1153002877057695764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517413531813) (lf 918813493921284112) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117047) (lf 1116998271979421736) (lf 140200686117047) (lf 140200686117047)) (node (lf 942147) (lf 1099000916571226162) (lf 942147) (lf 942147)) (node (lf 141304358969537) (lf 9445579732637779984420) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597579) (lf 3326217) (lf 1044926379994841126) (lf 1597579)) (node (lf 127005875314855) (lf 1116998270368808976) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 1116992774689718326) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 950363987596787772) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3326269) (lf 1098976173398360114) (lf 1006739467)) (node (lf 846771849111306380) (lf 918833285130780696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634004080183119200394) (lf 918844281589432392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 8560027915313891016712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854093) (lf 3539321) (lf 1044949470007853136) (lf 26939175854093)) (node (lf 33538930286629) (lf 954855485616750620) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990867) (lf 1004407180038225934) (lf 1990867) (lf 1990867)) (node (lf 139104933028021) (lf 9002812826777043746830) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252196339615170568) (lf 918841538581725238) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16845889725) (lf 9371702681051725103134) (lf 16845889725) (lf 16845889725)) (node (lf 1810635) (lf 1071979318001647654) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419804) (lf 9445804903823055896596) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 882798990016839722) (lf 11074084997)) (node (lf 31339370061863) (lf 109955994845208) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 9297978763947629002798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 950373883335802942) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887580933094851559428) (lf 3490125) (lf 9003083062545895768114) (lf 9887580933094851559428)) (node (lf 34637770711055) (lf 113262583201816) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 950340894362599432) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976881) (lf 846751500763332616) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697059469) (lf 107212047613968) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 139649520484380) (lf 134702322573461) (lf 134702322573461)) (node (lf 778329) (lf 950362885400789012) (lf 778329) (lf 778329)) (node (lf 8523800631) (lf 6936723450620822208532) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014031999119) (lf 113262784675918) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126003272882405530) (lf 900825489194156062) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389402717) (lf 1153037514493132842) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609204125884) (lf 936838887815643172) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 127550328602672) (lf 11208302727)) (node (lf 92919941079177) (lf 927828389891653656) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 927840485727911988) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 127558314983528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3391835) (lf 1098992666072973368) (lf 918828891447050372)) (node (lf 1071952929991475342) (lf 113256140750872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532684431) (lf 1044951121154342920) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380159482921353264) (lf 9445669789237164769288) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 7748434236364146507923) (lf 139651063988248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 100062001020956) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023647) (lf 1004400584444756004) (lf 2023647) (lf 2023647)) (node (lf 113643491687329514818043960) (lf 801722101290909716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1297053187236364304) (lf 927820693310210064) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 139100905971885) (lf 954857690277511208) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 116010422566962) (lf 778271) (lf 778271)) (node (lf 70927023841401) (lf 846766893926121508) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79791760605869320014209030) (lf 3195187) (lf 1098992666072973360) (lf 79791760605869320014209030)) (node (lf 11745468587) (lf 12886310936) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 954875284074168396) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 630578717843881992) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 3342701) (lf 936852083834486844) (lf 113810124972175)) (node (lf 16308936883) (lf 810734797835190300) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 950373879980359692) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867093) (lf 1152998479011184652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087049461892) (lf 107215269904414) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 954876376337989660) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 950352991003951142) (lf 8120901657) (lf 8120901657)) (node (lf 8523849851) (lf 8781496937186935144468) (lf 8523849851) (lf 8523849851))) (node (node (lf 125906229469349) (lf 1116971880478375952) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 9150539916047970631720) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 122608163455032) (lf 1990885) (lf 1990885)) (node (lf 1157564759124410560) (lf 9445777891021384646692) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 91263223595046) (lf 90119)) (node (lf 1026915284316102788) (lf 783720902826508304) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 105015642808479) (lf 9372062974519473537064) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990891) (lf 122609505796152) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3359031) (lf 1153049056546455600) (lf 92918464454789)) (node (lf 11745452171) (lf 11543511064) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 1144027567935701070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 7674485120582419595272) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 3457393) (lf 1071960072790048828) (lf 113810124955783)) (node (lf 1482805) (lf 954849988058529820) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1153037512479866892) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434528969722038816768052) (lf 9445777877827245113356) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136281) (lf 1135023662652096540) (lf 66524279136281) (lf 66524279136281)) (node (lf 778333) (lf 122606687027238) (lf 778333) (lf 778333)) (node (lf 17114816755) (lf 9002893894868871446548) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 846767996659007526) (lf 1409359877)) (node (lf 127005875298439) (lf 927820694518611984) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1117009267364134996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 103361341448252) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3227973) (lf 9445579740334361378866) (lf 9597722763)) (node (lf 26941189349391) (lf 1135006070465789976) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 954876377143345230) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 8560036922513145774088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473615) (lf 3441021) (lf 9445804936808404729936) (lf 3288473615)) (node (lf 64325255864341) (lf 95669054717980) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1071979316391034894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 846754802519474190) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 13087801440) (lf 1269907) (lf 1269907)) (node (lf 12819259563) (lf 7600842271570151194654) (lf 12819259563) (lf 12819259563)) (node (lf 1826971) (lf 122606955397162) (lf 1826971) (lf 1826971)) (node (lf 141304224768245) (lf 6936723459416915230756) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 9445777894319919530026) (lf 11074183301)) (node (lf 57727112241161) (lf 136347495137304) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 1144019870146347054) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 116011630952516) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474236461060) (lf 3490127) (lf 103361341259832) (lf 9887797112474236461060)) (node (lf 105015105904807) (lf 139650862661656) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989720716) (lf 116007603929096) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449747505) (lf 7674692286165279014920) (lf 7449747505) (lf 7449747505))) (node (node (lf 114358941237388) (lf 107214061027352) (lf 114358941237388) (lf 114358941237388)) (node (lf 846776247694688404) (lf 954858784151683100) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 581655) (lf 1044957719029415956) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 6936741465019331723284) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 139651063988320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 173731159187508) (lf 1135012669817847838) (lf 173731159187508) (lf 173731159187508)) (node (lf 8389369933) (lf 116011093688368) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711701987074490430) (lf 1153011673150652452) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 882808885621522480) (lf 11208417415)) (node (lf 127554691580068) (lf 1144001175226662936) (lf 127554691580068) (lf 127554691580068)) (node (lf 57730333745161) (lf 1144013269855109172) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 1153049062921994344) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370651179753903570950) (lf 3440993) (lf 130849266565176) (lf 81605370651179753903570950)) (node (lf 3288670225) (lf 1135023662652096536) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 1071979315988381704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 6567707499954620760076) (lf 7986896947) (lf 7986896947))) (node (node (lf 46732801155093) (lf 107214597963804) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 116561118134300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 950363985986175012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956300009) (lf 9445534687845413175316) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 417827) (lf 1143993478645219344) (lf 417827) (lf 417827)) (node (lf 69823216607263) (lf 810740298346299432) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 950373882530496562) (lf 843877) (lf 843877)) (node (lf 8658083937) (lf 1098968476816965668) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 91266713255974) (lf 1138821)) (node (lf 30239724216359) (lf 918828891647868944) (lf 30239724216359) (lf 30239724216359)) (node (lf 9371810785588483047582) (lf 105564794617902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 14966161464) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 3211577) (lf 1153052355081388080) (lf 756683911430455428)) (node (lf 95119232770189) (lf 105564793585688) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 136352327729248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590604) (lf 7674512142180183867400) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 9445831947411052724284) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 1144001175226662940) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912791199944) (lf 950352989393338382) (lf 114912791199944) (lf 114912791199944)) (node (lf 136905641320661) (lf 6936723447322287325198) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224791) (lf 878301994572759086) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 139646433230876) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 950367284655325222) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 1044916484659019796) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 936839989206581286) (lf 2483134469)) (node (lf 1035927981128999046) (lf 86863432089624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 1135043457082949752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099005867796758692) (lf 1071972722408276028) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11476787339) (lf 3375433) (lf 9002947954557074407474) (lf 11476787339)) (node (lf 61026184060967) (lf 954863182198259736) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 1144050653250650208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1076488969238724782) (lf 74770549178376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44531361882121) (lf 3383707) (lf 9445804950002544263272) (lf 44531361882121)) (node (lf 64324987297813) (lf 109962706092060) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1004393986301149204) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513076) (lf 738671706507608084) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 4093878293) (lf 927851487487967304) (lf 4093878293) (lf 4093878293)) (node (lf 16845889707) (lf 864790095105261598) (lf 16845889707) (lf 16845889707)) (node (lf 2056395) (lf 950362886877184042) (lf 2056395) (lf 2056395)) (node (lf 141304224522429) (lf 9002758795676143108132) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3277089) (lf 1044932977064558640) (lf 1105927)) (node (lf 31338833158153) (lf 94568603435032) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 1144009971320225838) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1153037516237963332) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3473749) (lf 1071961172301299768) (lf 95117487743109)) (node (lf 131404458746027) (lf 1117002666804314136) (lf 131404458746027) (lf 131404458746027)) (node (lf 100948774286038799349235726) (lf 122604673761288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657936465) (lf 9445579717244617195528) (lf 8657936465) (lf 8657936465))) (node (node (lf 3422724115) (lf 109964249595928) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319459988) (lf 819754091852234780) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777863) (lf 1098994317488193556) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 846758097833033748) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579601) (lf 94567663861776) (lf 2080579601) (lf 2080579601)) (node (lf 16980123837) (lf 954849988864278558) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 127558314950704) (lf 16980353237) (lf 16980353237)) (node (lf 141304358887615) (lf 7231925407792333471780) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134925950981) (lf 3326251) (lf 1071960072789655600) (lf 40134925950981)) (node (lf 127554691563656) (lf 918826688060915736) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595147973) (lf 954863183003811894) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 134155384815724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 3162467) (lf 1153055653616320568) (lf 87420906365067)) (node (lf 11289920813158069854242) (lf 139646433230872) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 5436465229) (lf 950340894631034892) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 9002749775282748817420) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 113262784528412) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642742935) (lf 139650862661660) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 116009483468836) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 1044916484390191124) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10773348921001831055364) (lf 783705503086903312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114341567) (lf 918839888374759464) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 1071972721737187378) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 846766897147379748) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 9002812839971183280166) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 9297969740255699828752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922748) (lf 918833291573428276) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 134155384815672) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294115631238) (lf 3244349) (lf 1044932977064607794) (lf 900812294115631238)) (node (lf 103365704237220) (lf 819754091852234776) (lf 103365704237220) (lf 103365704237220)) (node (lf 15772262603) (lf 1144050657679884408) (lf 15772262603) (lf 15772262603)) (node (lf 8523735119) (lf 6567779555349635563528) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 3449251) (lf 9445669822222513602628) (lf 1187857)) (node (lf 29140480991253) (lf 105564390883356) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 122605076414478) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 936826793187737614) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825410069) (lf 954870335466537012) (lf 3825410069) (lf 3825410069)) (node (lf 12819341491) (lf 6715371534432717832222) (lf 12819341491) (lf 12819341491)) (node (lf 104576584825608356753915930) (lf 116009617686566) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889492541) (lf 1071938082557493268) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 1153014971685535786) (lf 4630814725)) (node (lf 31338833174565) (lf 98959536390168) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 810743596881182766) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1153037515701092412) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 9445777898717966041138) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1144014369366392856) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1004379691844468744) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 801715504221143048) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398537) (lf 3506559) (lf 9445831974898843418734) (lf 44533509398537)) (node (lf 134702859460787) (lf 11543511068) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 950357387842568212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040562678857908) (lf 9445471637450629873684) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 927853686511222860) (lf 1302559) (lf 1302559)) (node (lf 1126004373065187498) (lf 7600878300367170224158) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 1044951123436044330) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 801730896981262372) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 1153019369732063280) (lf 4765048839)) (node (lf 57728186064937) (lf 105563719712792) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 105565196648500) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 1071979320820219984) (lf 8121032745) (lf 8121032745))) (node (node (lf 774698310208405636) (lf 3424599) (lf 1044949469739221048) (lf 774698310208405636)) (node (lf 131403384938639) (lf 112156629106712) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 950367282642059272) (lf 114912858300559) (lf 114912858300559)) (node (lf 7047094321) (lf 936823496532164616) (lf 7047094321) (lf 7047094321))) (node (node (lf 10403111059) (lf 13087014936) (lf 10403111059) (lf 10403111059)) (node (lf 65424767508531) (lf 1135006070465789980) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023635) (lf 950352990869733412) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950943320) (lf 1071938082557001748) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509797401) (lf 105562780139536) (lf 6509797401) (lf 6509797401)) (node (lf 106115557138605) (lf 9298275992726942973982) (lf 106115557138605) (lf 106115557138605)) (node (lf 794719) (lf 134154579509296) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 8781451909986754379812) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 1044949469739221040) (lf 79791760533807327459983364)) (node (lf 10994736874783047434250) (lf 95669054717976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035269) (lf 927851487286640712) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1153052361456877678) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 3178861) (lf 882808888305942588) (lf 96216999387271)) (node (lf 12282405043) (lf 756691601501437980) (lf 12282405043) (lf 12282405043)) (node (lf 5436465169) (lf 116007872430092) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867123) (lf 9002812825677532119052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 116558232961156) (lf 138551552344092) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974220161174) (lf 954875276826345500) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 1098994318561935396) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315186392) (lf 7010609506107596963860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 95119098552453) (lf 927820693310242832) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691307167) (lf 1135012670488936488) (lf 106115691307167) (lf 106115691307167)) (node (lf 106994141370981130044981282) (lf 1153037515030003762) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751809) (lf 9445588739837034741796) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1071947978161717286) (lf 1597587)) (node (lf 127004935774343) (lf 1135012668878323728) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 12886311008) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 950367286131720252) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3350935) (lf 1153019369732112434) (lf 2885787659)) (node (lf 103365704188044) (lf 927840484519739416) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679437) (lf 927851480844189768) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 747672308155727880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361898509) (lf 3187075) (lf 8781695128555888640080) (lf 44531361898509)) (node (lf 33538930286613) (lf 92365419511836) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 1044957718626762766) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 846754799298215950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080612379) (lf 107214598307894) (lf 2080612379) (lf 2080612379)) (node (lf 12685041835) (lf 94568603975710) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 1098994318696153126) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658419772) (lf 9445831925420820168724) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 1098971775351849002) (lf 13221568645)) (node (lf 26940786663433) (lf 112155286536216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 927847088032170030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 116011228299326) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 9445831941913494585394) (lf 81000833945388945089052676)) (node (lf 61027123585063) (lf 116561118134296) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 1004392885984198664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8657952873) (lf 936823494652919816) (lf 8657952873) (lf 8657952873))) (node (node (lf 114908697059465) (lf 810727101253836816) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 819750793317302300) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 950363984912433172) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 7674593213570546450452) (lf 16712130803) (lf 16712130803))) (node (node (lf 999886538786652302) (lf 116561319559252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1126004372394033306) (lf 918839887703670814) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321693) (lf 116010422517808) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 1044925280483147812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 7248216112) (lf 13355786375)) (node (lf 128104447402149) (lf 954849988058529816) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 954862083492184116) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 1071984268823871592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891648401540) (lf 3490139) (lf 1153035862406725688) (lf 918828891648401540)) (node (lf 1071961176664260750) (lf 1117005965339246616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125297862) (lf 1044957718224109576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380159482652917808) (lf 9445777875628221857800) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1220629) (lf 107212987154460) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1144014369366392860) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 116009483042852) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445145505848) (lf 6936777493816350752788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1297089471254298640) (lf 954842291477086224) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1564735) (lf 94569275064360) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 122607492333618) (lf 1827023) (lf 1827023)) (node (lf 8658083965) (lf 936838887815708708) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 79791760605869320014209028) (lf 3227955) (lf 1153035862406725680) (lf 79791760605869320014209028)) (node (lf 96218878664843) (lf 109962706092056) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668971721) (lf 112163071721548) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 6936606350433440595976) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198713999) (lf 3285391) (lf 8781587031169715273788) (lf 113811198713999)) (node (lf 12282388627) (lf 819741997224149020) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 1044951121422778380) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 846753703007846412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116560313360516) (lf 918841536971112478) (lf 116560313360516) (lf 116560313360516)) (node (lf 31339772813337) (lf 113256140750876) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 116009617195046) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 9002857866071852417044) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499013) (lf 1143993478645252112) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 1116985074618466344) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 116011227922488) (lf 1876163) (lf 1876163)) (node (lf 141304291885248) (lf 1098968476817391652) (lf 141304291885248) (lf 141304291885248)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 846767993437683750) (lf 155655)) (node (lf 1026919682362613892) (lf 810742500590780432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 140200551833775) (lf 9372080988917983051816) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925315) (lf 127557509644344) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3424567) (lf 130849266565168) (lf 110510650499205)) (node (lf 15772016811) (lf 138550008840216) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 116561118232660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1126030764498567338) (lf 6272559592575707807752) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 113811198828687) (lf 3482023) (lf 1098981670956924988) (lf 113811198828687)) (node (lf 33538930286643) (lf 86867861291036) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858316945) (lf 950340894765252622) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676543674628493180980) (lf 1152998479011610636) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546515) (lf 107215269986344) (lf 10671546515) (lf 10671546515)) (node (lf 31339638497305) (lf 1144030862041055260) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 950362886608748582) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 8560226080294565445652) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 8781496947082539794470) (lf 2483101701)) (node (lf 819750800968704134) (lf 954842292282884112) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 97926681079912863791333380) (lf 136350985551968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 116011094081596) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3260741) (lf 9002866889763781591090) (lf 10403029131)) (node (lf 61026184060971) (lf 105565330522136) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1117009263874277460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773255855) (lf 8781397851398063046664) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44533509398543) (lf 3506557) (lf 9445831958406169002064) (lf 44533509398543)) (node (lf 33538661720085) (lf 98967589650460) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 1098994317085540366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 9445579720543152078862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 136352529645688) (lf 1269899) (lf 1269899)) (node (lf 12819259547) (lf 783713203023888414) (lf 12819259547) (lf 12819259547)) (node (lf 1728715) (lf 950357389318963242) (lf 1728715) (lf 1728715)) (node (lf 141304224768189) (lf 7674593222366639472676) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 1153014971686027306) (lf 13221666949)) (node (lf 31339370061861) (lf 138546786828312) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 927837187193028654) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 122608700719172) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 3375445) (lf 1071960072789655608) (lf 95117487743115)) (node (lf 96218744414351) (lf 927851479636181016) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 122604673695752) (lf 1695823) (lf 1695823)) (node (lf 8657936489) (lf 8560136001704948105224) (lf 8657936489) (lf 8657936489))) (node (node (lf 114358941237384) (lf 107214463729688) (lf 114358941237384) (lf 114358941237384)) (node (lf 1098981675319574692) (lf 95663954444316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038938879508502) (lf 116008409726996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080612377) (lf 1144052856904466556) (lf 2080612377) (lf 2080612377)) (node (lf 1423205656064065564) (lf 1144019869072605214) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 6241755165) (lf 122608163455024) (lf 6241755165) (lf 6241755165)) (node (lf 141304358985967) (lf 801730897383931940) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 936852081955274800) (lf 13356032135)) (node (lf 1044928033423917192) (lf 94569274605592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 9372062981116543303732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 130856044576876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 134148204101688) (lf 81605370723237347941498886)) (node (lf 1369121227842846736) (lf 1144030862041055256) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1712209) (lf 1098994316682887176) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 666609714423037964) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 12885188636) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 12885688348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 950373881590972452) (lf 1777753) (lf 1777753)) (node (lf 141303956283625) (lf 846758097833099284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 711647907975233552) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 864791195287994408) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1044951123972915250) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 1153011673150717988) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1098969576328527910) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 94567664451600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953567420) (lf 95669055127598) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 130856044576824) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3227961) (lf 1153055653616320560) (lf 900799099506311300)) (node (lf 103915460059277) (lf 954858784151683096) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 138551351017568) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581174410) (lf 3375481) (lf 936853183346114622) (lf 7600842271574581174410)) (node (lf 33538661834789) (lf 94569274605596) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912791199888) (lf 122605076348942) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905641320629) (lf 8781397854696597929998) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 918841538044854318) (lf 12282159239) (lf 12282159239)) (node (lf 11511025036863824265240) (lf 1144050653250650140) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007691) (lf 1004417077253636134) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 8781695095570539806740) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 9445777892120896274470) (lf 4630618117)) (node (lf 1035927981531652230) (lf 92361661317144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 1144052855360962684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1071979319478042684) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3408201) (lf 1044932977333436466) (lf 13624270987)) (node (lf 34637904994319) (lf 100062001020952) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 1144052852273938528) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696787118) (lf 846751500763267080) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3288473613) (lf 3408255) (lf 9445831971600308535400) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 112161729380380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 950352989795991572) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 6936714443421567451156) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 4093878285) (lf 954873085252239432) (lf 4093878285) (lf 4093878285)) (node (lf 12013887643) (lf 7527082316872943042590) (lf 12013887643) (lf 12013887643)) (node (lf 1663131) (lf 950363986388828202) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 6567806592340562624548) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 97863783039024) (lf 1006706695)) (node (lf 57728185999397) (lf 783713199668314136) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 864791196093300788) (lf 13893165191) (lf 13893165191)) (node (lf 8121032807) (lf 1044951125986181200) (lf 8121032807) (lf 8121032807))) (node (node (lf 112709673787525) (lf 3490133) (lf 1153025966801928248) (lf 112709673787525)) (node (lf 131403384971407) (lf 1135017065582231576) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 950362884595482632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657936433) (lf 7674701293364533772296) (lf 8657936433) (lf 8657936433))) (node (node (lf 10134659219) (lf 112163272884248) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 105565196288028) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 1153037513016737812) (lf 2023641) (lf 2023641)) (node (lf 9372063017957968363702) (lf 936830091722620948) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6509813785) (lf 783705503086870544) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 1116979577060327454) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 14160855088) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 7674647265562168016932) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926016521) (lf 3457327) (lf 1153024867290284080) (lf 40134926016521)) (node (lf 1400875) (lf 954855485616750616) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1135007169977778230) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 140751649374316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96216999387275) (lf 3228003) (lf 855787290541670460) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 1135043453861691416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 950352989259120652) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 936825693676109836) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136283283) (lf 116561319460892) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 927851479636181020) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 122606553235492) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315284712) (lf 81371108671508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414891845003001860) (lf 810727101253779472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691372719) (lf 954868685393788968) (lf 106115691372719) (lf 106115691372719)) (node (lf 843843) (lf 1071979318806954034) (lf 843843) (lf 843843)) (node (lf 141304359002361) (lf 8781496945983028166692) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 846767993437749286) (lf 1597575)) (node (lf 100617059377319) (lf 918839886764146704) (lf 100617059377319) (lf 100617059377319)) (node (lf 17181450430) (lf 98967590010932) (lf 17181450430) (lf 17181450430)) (node (lf 7315693637) (lf 140751649374264) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294115631236) (lf 3277117) (lf 97863783088178) (lf 900812294115631236)) (node (lf 95119165653132) (lf 105565196288024) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980235) (lf 1144052856703139964) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 738665109437841416) (lf 8523735087) (lf 8523735087))) (node (node (lf 9346855575561) (lf 3473785) (lf 9445777908613570691140) (lf 9346855575561)) (node (lf 64324987412517) (lf 900812289282998300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 950362884998135822) (lf 1745107) (lf 1745107)) (node (lf 139104933028069) (lf 1152999578522746894) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 107214464090164) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819341483) (lf 864783498035396638) (lf 12819341483) (lf 12819341483)) (node (lf 1827037) (lf 122606687453222) (lf 1827037) (lf 1827037)) (node (lf 68727329366077) (lf 1098959680724369428) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 801734195918815274) (lf 9463472261)) (node (lf 22542605918217) (lf 100059182235672) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 864791195690647598) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1153024867290570812) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3440973) (lf 1071954575231909938) (lf 1155085)) (node (lf 61026049810471) (lf 109964048269336) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 950337595827666952) (lf 114912724033677) (lf 114912724033677)) (node (lf 8657952877) (lf 7674647250169005228040) (lf 8657952877) (lf 8657952877))) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 136350985551900) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 116008409301012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 6567788569145960087572) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112399) (lf 1135019269370642508) (lf 4228112399) (lf 4228112399)) (node (lf 1126004373065187482) (lf 819742000042917918) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321749) (lf 116009886122026) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606779068) (lf 90163711967268) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 103358120001584) (lf 9597689991)) (node (lf 57727649128457) (lf 900806791724777496) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 1116998272784728116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 1098994321514725456) (lf 7047028777) (lf 7047028777))) (node (node (lf 918813498284261508) (lf 3490135) (lf 114356457701432) (lf 918813498284261508)) (node (lf 131404458745999) (lf 1117004865827602456) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 950373879711924232) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657707057) (lf 8781587002582412951560) (lf 8657707057) (lf 8657707057))) (node (node (lf 12013723795) (lf 136352529055768) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 105565330522140) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 122606552743972) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950943288) (lf 1098959680723877908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509797393) (lf 900799095143333904) (lf 6509797393) (lf 6509797393)) (node (lf 139101174472885) (lf 9372062969021915398174) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 134155384815664) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 9002812838871671652388) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 114356457701424) (lf 79791760605864921497911300)) (node (lf 1342130965958639626) (lf 98967589650456) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912455598217) (lf 109964048465992) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1153055659186454644) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 3260781) (lf 9445615774628938547260) (lf 113809185431687)) (node (lf 133602945179827) (lf 94568603435036) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395977) (lf 950362884863918092) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306159701) (lf 936825693676175372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 116560313360530) (lf 139651063988252) (lf 116560313360530) (lf 116560313360530)) (node (lf 1107986125593821334) (lf 112156629106716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 1099000915631702052) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410180968664) (lf 7674692292762348781588) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 125905692598437) (lf 954842291477118992) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117023) (lf 1144019869743693864) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 1153044112099770418) (lf 1892581) (lf 1892581)) (node (lf 141304291885304) (lf 8560226089090658467876) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 873778601320824964) (lf 3195149) (lf 1098969576328593446) (lf 873778601320824964)) (node (lf 100617059360903) (lf 1144019868133081104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 954875282731991116) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 950373883201585212) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812062219) (lf 3547567) (lf 846774593728774194) (lf 1812062219)) (node (lf 1433647) (lf 954862082686615576) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 927853679867445324) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 747672308692598792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973577) (lf 3219847) (lf 9445777915210640457808) (lf 1140973577)) (node (lf 64325524332597) (lf 1116985074618007580) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 116008007073806) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 936826793187803150) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671579283) (lf 112163273834572) (lf 10671579283) (lf 10671579283)) (node (lf 12685041819) (lf 1135001674701570078) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 1099000915765919782) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658288700) (lf 747687701318516772) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1153014971685601322) (lf 10000375941)) (node (lf 57727649128487) (lf 113254932381720) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 105564793995310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1071979319612260414) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 855787287454646328) (lf 9887797105876965343236)) (node (lf 61026049777679) (lf 12885688344) (lf 61026049777679) (lf 61026049777679)) (node (lf 936861435992506508) (lf 950350789967396872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449944145) (lf 1044909887320424456) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697043081) (lf 107212048171024) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460773) (lf 105564793585692) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 950367283447365652) (lf 974937) (lf 974937)) (node (lf 17114800375) (lf 9002758786880050085908) (lf 17114800375) (lf 17114800375))) (node (node (lf 999903581552459926) (lf 1135023667417153620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 927847086958428190) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 122607492284464) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 90167201628196) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 130849266139184) (lf 10134610055)) (node (lf 128104447402121) (lf 86867861291032) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 1071984269629177960) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3318163) (lf 127550597431352) (lf 1171471)) (node (lf 26941189333009) (lf 1135020364117164056) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 116007604420616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380158383141290032) (lf 639588116121894924) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 46730922074131) (lf 11543273500) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307581975) (lf 109964048269340) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 122606552809508) (lf 2023623) (lf 2023623)) (node (lf 113643749955257345633878072) (lf 7231925398996240449556) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 303139) (lf 79171279847440) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 1116987276863143976) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 950362887414054962) (lf 2089183) (lf 2089183)) (node (lf 70927023841377) (lf 1044925280483213348) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 92918464454791) (lf 3277107) (lf 127550597431344) (lf 92918464454791)) (node (lf 129204361732267) (lf 112161729380376) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 1135019269169315916) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 7674476113383164837896) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911371) (lf 3375473) (lf 9445669817824467091516) (lf 96217938911371)) (node (lf 16308953267) (lf 105563719712796) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 116007872856076) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 9445579719443640451084) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 954870333990141982) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1144027563506122780) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885013) (lf 122606686961702) (lf 16711885013) (lf 16711885013)) (node (lf 16980599027) (lf 9445579723841686962196) (lf 16980599027) (lf 16980599027))) (node (node (lf 125906229502117) (lf 864777999537651728) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1134999473396383784) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 122608297689144) (lf 1925351) (lf 1925351)) (node (lf 141304291852480) (lf 1153011673151143972) (lf 141304291852480) (lf 141304291852480)))))))
set_option maxRecDepth 524288 in
private def p29530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac447d8ec51db63b6476a8797236218541798e7f0402242c75b83371d1a06c41e38895112e2024405890911ee1a342f887029217229c47d8ec51db63b6476a879723620bcc73f820105d2336447b880b1215336620e8edb1db223ec7628ed50f2e18547588cd719b21a3433a86cb227a3b4c31c860b0cd619b439e846d0de216b43c286ab0d520b3c26f48a79d6223ec7628edb1db23b548d8861505e639fc1008ed1083600bc252918b1d1a011410383371d6e1b8c453842708aa1b2c89e8ed3234718e4336490b912e06bc1e348a79db63b6447d8ec51daa1e5c30a82011d62229c405890b0e071c0c365913d0ea23b4c8ccc6390cd5462e252802f08361e5c30a81b10a420f1c21588a511292f6e17988fb1d8a460c5ed804523150bce47d8ec51db63b64100804117b60a3475582f31daa078c3cb91b722f746641e24bdf923a224a5edceb1234e081247dcedb1db23ac466b88fb067a3a3475e917b00820a4410291830c4a3b44769852104aa1d4c5ed918f17bd45ee47d8ebd06623adc19e8e8d1db63b641008e7f005645ec8c18ed10836186c2908705234610aa382c14d0dc6079445088a71006202c43c883512161c14177517b91f60cf474683311d6e053476d8ed90dc60794100828b1d560bcc76a867b013a09d4433880910fa0bc2382c705070a05aa47dceb1234e3b6c76c91bd1da2186c20d8203040e0a2c1488021008a3aac1798e7f1daa3a340f1809d0cf6129429082750856218c48e88a0901b018411542f39d563ac433982a505e6018474242f39d563ac414f8673054e08ac3228ed6840308041794677901a23ea1d8c91d10b5080618281e303ca3aac75b82011d7a19dc0fb828b1d8a0c7418f8e8d1db21bac1408283074a0ec41d791ba8cef3af40f28eb703c63aac182917b1d1a011410486291db20e7418f8ec48403078c7558edb040246fc76c42f3860a0bcc8de8ed108363b5476d8ed90c2a19dc10091bf1d5646c410380210082011473f8e8d013a12948bb918d04ed46c676a8eb10c4a46c28dec0490c56081a506c615083600bc252842b0e021a32100cedb1db20c141008045237a3a3233bcedb1db23b541828eb10cea19dc33d8ed71d5646fc8c182011da2003402082891cfe12fc16784a5141946fe14591be9db718a476a8eb10d961b3c89e8ed31db6469631c87670cd50bce18291a51d6e472c75e8307061a47248e38ec51db23aac0fb91b71daa219443388051012217443e82311d621b2c3678ed31db609748d58ea30dc20d4c1798007041d217e404885ea2f345e475848f18bea203447851c7860a0c2c1868e8d238e3b628e5d1a51d6e3ac48e591a90ce5472e8e48ebc909b23f442651c9860a0c1c185830d1d8a3a3476c828b238f011426dc6290411018e20f806309b6190c22951a78c4a469a8dfd1bf1d89471633d8272a34b46947468153008a0c140b951c388523b428e0c85b123a21c28dfc31f1d7946ee89d8153008a335c66c874d084216cc296817a8e9b182c00f82250c16007c3a691af831e0de28d2d1a522f63aaa8d2c305234a0d3c8d791bb1db246f61928ebca37718a43758209001e0c0a8dcc6eb0e5946968d291afa35e3af28dbc273236b19ec76a51af83ee0c14758831d064a3b1476c86eb1daa46bc8d9c25d23631b2c76951af9d6209ac8d591ad8d9e3b6a8d5c7ab0ece1cb28d2cebd063a0c947628ed904620c1475886290412008402080491cfe3b441ca809d1d9e0a8c138886310ca200c402885d234a3a8c8d4c25d234f45e476951a5883608442f291772347129476a51a190ba467e48f8864a33b0534175487f901621fa8cdc1b1013a0f0c1389199a31a224a8cbd18d1039465620e80490c5610f28c9c7cd0ffd464620e80490c5610fa8c7c57f0a6d462e73f8e8d0362462c768518d923a218a8c5ced5097e12945975189923e21ea8c3c00705dd13160098288897f13142cd84be91f31a3406188f91047237c41151859042229648688a4a30701243158204a303010406a517f86a63af2429c90d10a545f630c803103e145ee75e831d06163b141ce8eb6a2f31b2c76a5177903a22840618167085523be40488ef0be945d615582ad22e73a1476b80ad22e31a0c1444a0d9cfe3a140a1811b141904460f18053056a084a087c10f00260442515c6eb06721cc2514c383071a2a9a509ca1314521c04515516f80a218c4109516d84d6098c3128668a2d702cc2d95169815e16ca459c907116519ce7518eb105423aaa338c6730bee19c2271c5dd09c5459e1649162a2cb11e42368564a2c71a0c3565161a2c21b5436890dea2c3416c364905ca2bf0eec8aec78d0f16182a8adc1a1003d1236224844b045d121e246854d090d456620e852f0c4e1102340c6810cfe16ca8abc8e322ab248c4645153834202d2462c92311c512a624884a8901f203c46251518bba111c249850509bd453e3c1827b07a60ee2271c44709c545363c487d28d631e0c3dc46af9d3a3ab41218eb2876b1ac42ff86ae87670ed42d883b2a297061c0cf81c4a2931a7434f810ca28f0b5411751458c4219a28a1c1a3037d45062bd83850eb1161635f86b9220114ee28a853b0b0a149a62bcac118d60df462b513f9d1a065475e513d9dae3b5435d8eb08157029c05585b2a277054c181513983be07b289bc03f01ad) (ReplayFast.packedGroup 6 0x6c4432487b83be187419481ea90cb026c08d80ba90c715f42b24809808e14bc0bd480580ce08b2401c04722b11dde05b82988edf1dbc2a7877685e7069c0d2801e81ab3ac417991a901a919ce3228061228d17be0f1919a8403013400f40d5927a19cc7518eab03c60bcc11882011d7a17bc06a8eb706a6084442e880510ca21ec8d385f104e503561798231127a3aac0f18ea30ce617bc75e80d51d9e0d5c47a40d5901217bc453893d0ce63a8c75582f30462080475883951d8a242c0fc833706723a3476c8ed50cf61e5c431880310e2224c17380d5078d242e4858c1290c7078c42d88630426001413a490b87d23022404d13d05e617bc49e86731d463aac0f1823110120d3c47accd90421202649e86731d56078c40491b6903f247c40f480985e609ac31c81f30bde229c49e86731d463aac11882011d62218c4328803100a21c442e81111d0a0b9c08a88088bdf24f43398bdf10c6200c4388ebd1d4617bc1ab8ecf06a63adc1a782f311ea07cc3198ed70c5e229c49e86730462080475882e7022a242c404c2d71866282c00a83eb021117be1798ea3127a19cc75581e3046217bc0028cd9041d17be17988f503e607d4751862f0bde17ac2f28ebd114e24f43398eab03c608c4100880904ea3adc43188651006201444588a110ba083c000804d140e0e44746875102a605e48b6801f0a3e115420e91c2940f057449e86731d56078c17982310bd609d4431880311163af41008bda91eb3a8c3198ed70c5e17bc2f585e505e609ac3128ebd127a19cc75581e30462080447a80210082012402281f91cfe281c7688e8d1812027416b880904ea3b3c75b886306ae200c44588a107221d448b684550852147c2908a2b1db123d62f5893d0ce63aac0f182731d7a23d4179826b0c4a0824751893d0ce63aac0f182310402218c4328803100a222c42e838f041e00144048eb7066e44fa47ac2f304d618941048ea30bd63af449e867306a63adc19883391d8a23d476c40d5822a06c406a8e7e91eb24f475581e3040209cc431880311262822453cc0d1d6e2c84006893d0ce60bcc1188eb104d61894104833706620ce47468ec51db245cc431880310e2224c47a82e7022a45e445385e522fe3a1408d8e7f01ba127476a87970d1945fe10080a51cfe3b6e0d883c2914f303475b800d16420bcc135862504120cc449e823122e6218c401881d066e3a3476d8ea3114e3aaa8bcc00d16420bcc1358625041245cc4318803103a303475b8331066e3a3476d893d1d463aac11885eb114f044474280a5114d45ce04c893d0ce63aac138c1e304e13b6e04c893d0ce63aac0f1885d100a21948da8274981b026449e86731d56078c606885d100a21941384c0d8132202449e86731819202649e86731d463aac0f182f3046208042f585ed04ea2194433880510123af442e887d06a6461c1074c0d9d463aac0f182f3046245fc1084bdf927a3aac0f191b69643026449e86731d463aac0f182f3046230345908bde9da7219c42f811099b321744028865236d2c861798231127a19cc75581e3013217ac13a8863100621c47588c0d05ce2c8414c4c0d85e6026449e86731d56078c1188eb1052239fc76a867b04ea218c4018871181704bc1734bdf84e22194402885d02223a14052829897b744fc1c74a0b87da0c0c30286aa94130f143cb8ed4927b24f466c8ea2927b2f6c7678ebd127a0d4c1d28eb6927b2f6c767893d1d622f7c05480ad1cfe050c742811b0556281450583ef14112f7e5ed8ecf17be0b3489e4bdf97b63b3c49e8eb105121a0c76b82ad181a0f9c6054bdb927a3af417982311d622f6c401885b19b23a8c0f082a906ae2f7c108820f0c66014c8b94cd9a2f20bca5edc87117b60bcc1188eb1015202b473f8e85055e30c608d82e697b730c443882f317b607e449e82311d620a2414f82e7227a045416780d51d0a046c73f4bdb927a3b6c5ed86250412010466c8a079cfe08047588e850286046c5034bdb9db60bcc7588ed304d60b245ed4edb927a0bcc76d8ea322f309748bc8ed298631a0c89e493d9d623b54179893d23663a8a4c5c1a5076d24f649e8eb11daa0bcc105826b227a1a0c4c582a91d9e46b4405c6391015262e75e82f303ee07cc49e820b04d644f434186390402262c619860b23623adc1a98c3107ce1d1c1b951b1874a0bfc76783571861469e0f0835305d924f649e8cd9859e44f249ec29f1d623af41468e7f05e607cc11882011d0a050c08d893d05ce21c4401885b19b23a8c164913c99b30a7c5ef80531d9e3364109518b90b624748bac87105cd3b6e1008eb122ea302266cc633059a3b5a5efc29f03c20d5c108820f0c66014c76b82cf1d092f6e3608ed696430294485c1251d09242620d861b0a4210aa47dc045067a082243cc57d0a6920f648e88789023204441e42f385e63af247bc5ad09811eee5ef88788f671ecc2ce87ba914f39fc04e8ec51d6206c401587028e1306bc1e14703825e02ea220c41d08810bce1798e7f11f63b1476d8ed904023b5430a879717b646c4453841d009246f438182988e0f019c2b247038e06127422091950a3e15f438483371d6e1b8c3838909101222541e2480b8f9a1aaa384c51f1db21e5c30a8cd71d1a14d40d8802b0b9a0f1c5908895101220cc484816d071a1c22381c8a7237a)) (q (ReplayFast.packedGroup 6 0xbc60f282f085d70794175421383c2084a108c1e1042109de0f1827684e7078c139427983c609e2213c41b084d10a620d84288857106c21545298a2a14a20f5c1df03d507c60ef81f0899b175c26645278a2a149a291c5150a4517562ea85e28f8317643e041b98bb606e23e1c5d90f851efe2ec87be89a3175c26844cb8bae132a267c5d7099d07be0ef81ee83d3077c0f4459591d61652403c8eb100d00264868008906724344194817921a205a447c90d111d228e48f88a29063247c4184851923e214245cc9071171151e48a854691b3245448948d59246235245ac9231169220e491888291af24b446b489d913a23ca455c89d115520b646f882c9033237c40c489191fa224241ac8fd106917d648e85f4904f247441345f591da17d22cac8dd0b29235e46c859491ab236c2ca454791aa151a403c8d70a8d00264038008a4a718c410ac1e10429479e2ea91e6a35718848d545318afa172c29847c58bb21f128a0c73922813b5e2ef8ed6921300cc484427583c609d2515c6291455459e3229166a29b177c8a6443f883a10fa378c51b0de1056e28e815a8a73145c29c45338a2e14ca29bc5170a6d126e210849a8877107421d443d883a10f226fc5dd09bd114e20f845289c3177427044dd8bba1372272c5dd09c91f5e2ef87d68f9f177c3e747d38bbe1f4a0e1c5e1038506f62f081bc837f17840df47d18bbe1f423eac5df0fa9481e1fd9206a4271df490951cf8e8a473a8a5c5e1229507162f081c4a4a311242b2524f89f61a2c891524d888e1424245524b8922129a924c4930981491e07c924583460ffc0e0c5e10381490e310872b0c0219aa920c18306c93b5e3a48ed6a27b17742238564919f0c941968fda9197178489e447188e2159245bc3fb031a0dd23cfc5211ba91496380879e895b15ac28a85c90d1610949208525119e232c4758915124e22dc3d081af095949062e481ad03561e8425688bb924e23ac45d479f8a2a17241e0879e924b1894336479f8f3e059c492523f8af61bec8ff91fd0eb548f607680f3003d47fe2bd85c923fd48ee3c0877f0c1522c62cf85b10f71227e48a88b09087227c4215239841a401291bc75d121e24ae49685d912561f0243ec90d10f948d63a18774a39717842238509239548ce1c192318e721d72751c5e108123a8a917c0cf003d48b628a8524a45719548425229888a11a229ac57f0a69489e3f792258e7e1dc2911c1a7092e16ca755c5df1d5522f649688bca4431e0c1e8871b0f69487e31c86a8a43b1e0c1e891b0a4370f8490745358a2e14d290cc5410a7e0d9290bc5150ada059c37f85c30a4d14c628b85309d7b145c75e4905920e241290ac6550eb9484e2ef87ef0e7e1f4243cc5170b9a1c9c43c45358e3214d28a1c5e122851abe80582590d5d48462e787b6a41f08341b2520d926621be483886e94f7075453d492184de0eea1b9c3731241482e8fe8758a3ff14540b191fea41305c40b7801ea40f17840c681a3038948162e687b8a407124c2d94373924624421b8c3710ac60dca900c59d0b3e0eda8ffc6fb0a4d3aae1fe8eaaa3fb455448851478bc2451a8fdc515084a148a8fcc77b22fd221649688848d3f1a7c8fa51f7a30e243a469c92d11a6151a8fac7450e92182a8f9c9331187241c46151f18e4e17343da51ef87da0f3420a51ed8bc2100c8a151eb8aee194c3ae51ad8bb20f948d651e985ea0d228f3c57109fe178a8f2c0fb22a1478e28d85b2a3c318fc33651d5879a47528eec5e123b9477e2ad856323bb0fac8a145358b9a14d28edc0fd22a1212e44f884aa3b30d84443c915110d20ee48a883aa3af1d0439e860aa3ab1e0c3da51d38bbe0fdc3e885b1037d47463c387850c15473e28d87850de1463e28b918ea39b177c3c484030fad472e07d84dea393145c2e58534a38f145c29a4531885a14c28e1c507092612f28dfc5170a6123a647588e8a377062c04bc44b0ac9025604a800b012d46de34f86a50c1546d6387871f0c1546ce17a83b2a3630bd41db51ad8d2e1f0a8d4c5e107e206340df513d834203b40de4889913e2222464d13d1191466e4709187925a24aa5eec743031a0bd41ba4b0f834617848a183b7030e06341814a6797ba299c0ea8b0ea2ff176439d83e30f8145e6223848aa2e723143cf515992462482492c92522b2149a8b8c8cb0f3e24544925159922a232a8a3c3fb031a450a89fc921227b248c49748399192248c41c4ed98f121cfc2ef87f307da1f4276bc6390f9d231646289209dab1c2c38b860a909323ac424483f924620fa768c8e911d62462767c77b0f3d3b162bf877083db00d40f64ebd8b9610b42994eb781520b248b8485b90b6247440946498c92191c2b24eb18d061aaa755c7891d471d2c3e848058c922012746c5ff1d0b016c1154c0d8c4e14bc39a47cb8c4219aa1b5c3570c66303206ec63f06d5036606c800d01b91d3e2c08564898b191434184c5045d0dae030822e857318ec376836b0f961d943a742758cfa0ae405082749cff042402f8564912f23f444b4cd983ae28e2619c0a1056a09d2609c7430b02199c3b94c0d83be08d415e82109813106c252842a97bf463442748a991be22a25edc3b1109d2c86224848a94172bec51a81cf16a528260a98a07807e05ca49ec67b0d19242e225801e91eb106c2908428914f) (ReplayFast.packedGroup 6 0x3a6a9d0d3a1046a093475253a19d7e08dc80d539f920a239a9c7c5cd0b9e110274ec4550cd13a4674e824b047e095c7484e9da71e094411c8e9ca71f4e3c74952ef8d064bba9cec455084d4e6e01c8092a733002c00a8174a72f15cc27d87ed261d4e561648228840718a41015393a63219aa9c8c3191e7140ee290903a9feb433c1848ff4a61b4c343ae538f848a3e7a9c6c1cb039e29129c5c01902f529d659281d514e94e263f884169ec74e247b18fd7064a3caa7b1c32306423d8a9c4d09b1eb60cb47e35387807e05ea22cc7bd156a11629c2c50309f627629c1c1d714694e062dc85d4a6ff0fdc91e537d8b7213ec2ea4105820a040400f537b80864de605280d6a6ef1bcc29853758152035a9b9c045009214ca9b8c6030c0e1ab29b7c5f90d59258e0ea8962a6db08bc3a486450fad4dae2c684caa6cf46fc9b391c6a6d3471c8df815326cf011c0b95365a4761ba29b1c649045d4d862b0818b09be126400f4ebd8afa3af29afc03f008614ca91ed34524794a6e1dc929b076548f691e915ba68a070c0e0818b22b54d7607780f5003d4d6e042807f003d4d66052810c8d3f1f4434f87d2a6af022c0a35355879a0fac20a53538b5a12ea9a8c1a303814d3e1f08c34a69b15442b08488889f113c07b84dea697073c57d534983a227229a3c6050e614d160cf8187037d3e0635983e10d363e029a1c31306c14d0696a8426a4b7067c92d533f830e47721b9c75906e61e8a99ec27b05314cee0e38ae8a6731e248ef87d0a66f067c2d9533589ae143a999c03701ad4cc6275932f8922133a996c7e115d94cae0e98a2783aa289a994c27b07654c9e3778302a4d3062c934532587d60f2c20a531f81f20702256c4f9095906060c1818115f9474e2a7855123a5201e403875ca47f1ce491f5113820e070248dc853104120de37e86fb18b906460a781908eb71804398453b8d2e444a294c573263d115e28a8457118e23448aa88d3102224440cd845b0eb5116639d8ab088af145429d852908b2066c41b881111a6246c22b445988b21184469890f0eb54c8e3e29321a336175298fc56d0af62b82237c47d08de159298ec63d0c76159298dc5690ade15ac565531395c615d46534c67a6261f9463353198c421eca98bc1e303d94c5639d817d82fa1752989c7ed0fc23192988c4252459285637f8a14a61f1d64986ced10ba92ad639b873915694c2e39b873918e14c2605082a504e14c1e1f4930584f60ee2981c2830c1522264448936a6031bfc37e8ae4a3b31cec8ec8930a5ff467c43952f5a31a09e2495c3cd25e905f649588e082ef05f40078176a5fb4aa426852fb8c7e08ba97cc6970f894bde056801ea5eb0f9c20852f389ae1442978c77b0a494bbe0548288a5db10842d952a38dfa4a8a975c6290e55115e22b875aa5d30fa420852e78c7247423c3c217235e0dc417e801e8f0b1dd43c3878525cb18e4310860a985b1fb4616521d83464872971c0410411199632f86650c154b863c483b6a5bf1dec39b879b0eaa1ad43df52dda30a109a96dc28707714b6631f800b04594b5e3f38c28985b1fac61652d591562162969c6a30d3a182a968d187254e1f0c06f83dd03854b3e2298564a59b059c7bf51fd8a4647f43aa49198e02059c1e08f7c900f201c48c52cb8c424514964c6010e594b1e24b84c28dd31ba439652c586fe1d62961c7890fad4b0622384dc8f6348ec3d8458f8b1e12aa95fc2cf22c54af6021843aa57711148e252b981ee007a081c1c501ff03fc081801ea56f4a443dc52b58f060f443dc52b38e7e1f3a958c2ff0de14abe39d9264a55b198c30552ab8c561102954c8c311cd4a9e8c388bd0ef61a543df854309a14a9620481bea5470e2c3ac52a18b5a1ee294fc8c312661f12905d20b0a4d4a760c1837d03354a6e377913aa53317640c1873b100e24d43df5297899647cc3df52958ac606fa949c5c102ca1c0429352918b5a130a947c03d011d4a363a584090fad4a2e0358488a513199c331843ca50f100c9405285811e4a0e00a8172a5031e243e848479186211a04bc05f012d49fe91d85b2a4fb00f401b84bea4ab12543054405880a495293dc49509750bde3a382f70de149e62c787be811302242198484a4ef1dec39b87bea4eb45fc8fb9140a4e700640b952718c424514493c6010e55203e407892689b31a0426c849aa4630e14918526f888e137a266c445099949b62a881c4922b12542d9418f831e2452935c08b0b02199c9265269830e007a933c73724cb1dec3e05263834606f2930c68b0db546762c08667233a122292fc6270879497624984dc983b111426847358d321342397c7350bf61cba595d1570a4d29ee60e8a7b1655496e0c3815aa4b3184c4299138a4af188c21e5255842e0de28d7c219235d486e34586d8a3df1df43e751c58922132a8ddc2f506e146762af8772a2fb163c3d05177a37e45be023843c9867124c26f4c098d2e0f843e2492d8cce121a491c0091041247e223848280bb015c02e84de923b00e401e8532886b10d48df49158312007a489c41b22ed1c161868704921b1cec90d4907854617ba467c32b119d23f63f891ee83db187c0f648f38bc246ea476c1e1186523ae30b8c0891bf07948ce48dd848a45ba46dc1e32389178e0ef917c841f078410742ef83ca0bba176c1e505d9))) (q (q (ReplayFast.packedGroup 6 0x33aa668c2311b8e37ec129825519a2388c8e0c05b1ceb18fc1154e739ce6371c11d8dfa9ce7376411d8e6d9c1a1e5470c4dd99bb21e546e84da19b1236843ca8d969cd30cdc1dd410b82164f8a72ace550fbe1f6c5fe4e5598061f8c5ff410b879e042c05b8e5383e60a72723c1171c7f013c0394e2f86a62c4a6c9d1c1186134961ee840e97971d9c39542bd9a4a2f2c15882bc97972f2c6e44d259a4a38fc1578dd29a4334846b1cd4916ce073c51c4d498396071c55f4d218bc2346e57f8bc103aa295248dc91b017533961158cb1802e182a623c1cb172d30de16393d6858301449ff42bd853e0b0415e8d0f27ae35fa5e5c29f05660ab468d93d71b152eae1a882ec8b2b0d5c108410b879e042a0d4c1d71781042e0d48595060a358c01381e910a221cc4bc829f0bba177c1da810a972b014410a410b8352042c2ca83051ac6009c0f48855112e38bc73486cb0d9e397c73a8b951ce61e5c1e24b959c5e0c142ef8767243d25e609982e68b2b4fc42ca82948f8317742f080a50f811e4e16493fa8b2b042c0d48d6327e20c142ee829d0f262144439859512f2339473486cb0da2397c72a847f027e14424bcc29f27f921ee2ee85e100ae044a3c9c1eb0f2618647154595a8060c142ee85950f26213c1d8887b19ca39a436586d11cbe395423f851090f717742ef8683076a459c35482cf0c5e18e443d86cb1a4250146cb487b9b26501468e45958bba177c7158e2f0d961a0c35486391c45042e0d48d630b2a2e54085887b0d762eac670487b92f21aec670479383be07b40f481eb10f600c4309879292f304fc4bc4bab8bba1aec36089790a2211fc72d410b821625e636286bb1ca5042e182802703d2215c40c80a912f211540858bab022a04ec03b86bb009e34825d5c5dd0a1d042e01385dd0bc2034409980770d760134027810b1a4125e62ee897901a214425cad3f105292e4e33e827892f3177428647c182724fca3ccc11501ad1e4e30c8d491cb516569f8829c8993014c15f93fe86ab177c2f093f5081906a69f88295172a37246798d6327e20c146e8861903d6213c1d881a9053e0b2c16282cd1a1e35fc6e9805327fd06a61828dd10c3207ac42a8897109e20f46e481a90992371c18283c3078a1e5c6eb8355035a34cc19d8dbf07ce16549f145d380b6007a2cacdc30bbe17842ca85d31afe09941a993f917721a6c6e945d3a7f61a646e945958bba17845e581d514b50d562ef85e1172e25ec1aa840c899306a41828dd10c3207ac42a8897112237246e384c9074a0f0c6df83050bba071c6e1838f06a635fc9eb8d0f01c22b6a264cdc7060a391a1aac34f1cd906a61828dd10c3207ac42a88971b9232c46e385d30bbe17844bc83a507860f146df87990f261e546e181a906a60d546bf93d727f6343c6e98b930992165449a87c1174b2eac0e58c4c972717742f08ba50396311a4bcc3051ba218640f5884f107a37242f08c37174225e45c98e6d81520c142ad855d074a36fc1bb834505d6086401f814b003d30de1828dd10c3207ac42a88911b860e3c0e38bb5839e2d1a5cacd6327e20c142d285a307ba0ee41db827b05ea371c6e8861903d6215444b8b95176a103c61b4bb59b8e0c142ef8bb507c6391c6264bb587ba17842078ba2972b2e546e183571afe4f5c9fd8d0f0582374a5cac3050bba177c2f08e6d172a2ed45dc869b1ba64fe49fd82649cdb177c1f28c711c8f072c1e14d4999c235247368e470a5e4ee2a02c0530425500e08a82e6a803066403953ff8c66084a9fec5dd0bbe0ed29fbcc9103962db26b7c67d25fd358e9f88d6f1ac535ce5cb81cb17e1358e6b983cf1ac535ce1df82949adf4fc46b78d5727ee09fc6b993fca43f1fdc3c783c49ae717742ef86bb243e35ca9fbcd571ade4fdc9fecd5727fa35ba9fdc5dd0bbe4fea9fec6cb1ad54fee34186450d654fde9fb93f98bba177c34186390d654fde35d8d72a7eb16942d182f507754fce02b810aa7e307cc9f153ef9b4a4fa61468cf2a7c74fbc9f493e316394fbe2f093ef15e94fa60e393e8a7df17849f6cb9903aa292a9f5ca2f27d3072c53853e7963a4f9657a93e3839e28ba9f0c195145d4f7e05082a525ff4bfc17353dd97e22e5c0e58b14a7b7191440653d9805a07a29ebc5dd0bc202b40308112a7a74f4c7048dc30496357a9eac31d06423fc29e9d3d31b9a093c6ab53d3848e09546b553d18496094475653cf8b02024a05ec02f084e461405e53cd804e44e29e5c02d22714f2623b9194a5ff4bfc13c53c7859e0a2240dc8ab10354f1604e82a104f13d6e9e28f5b064e3f1a9e2c311061e3cb298fc3f5263d4f0e34d87c2a7831a6427984cea77f1bac18153bd806e04e49bc4a87967207545434c9989f6326264dc4ed09e2326a64cc4f309fe3262927c7eb249d4eee02c939aa37f15fc2e68719237d04060809152a4cf1f6c933527f8b9e49fa9dcc47b0c4600f421f53b78ae213bc2ea53b58ae24ece2dd85d4a7632adc2988ab8a75f01849b653ad89e61a549d487bf0a7e150c2ea93aba552132a9d4c933126a230c47484cb0a7a17529d3c57109fe05f29d2c6630ee5469e37191a6a74700f4311847b08794e3686b90590d96435206dc28d0082036a99dcb0d03aa2992530ca61179e4cec5c44a61a71a2c240ea8a60a7434e847ef8fa90482) (ReplayFast.packedGroup 6 0x25dc6ecc1d512b525ae4a581d512d5375e0c683789ba707cc1364dc98c1637244d24dd19ba2374c7f1830f218d374e18483071fdd37467ea9099063642826e6c955038e25c26e4c60b0fb210646e489c1079a270c3ee8ed9138937263f687e10fce27144d288fd1385371e1b8821904360bcc8ae83b69b870f3c6dfc1f3068d36ae078849909bd36962b485d49b3f13f49304d9b9f7a416c18d90689b2f3a449d04d8f842e0fe41bc4d8b8a5e10fa6c4c4012501361632e92ac8f4718e433f860a8f0b1f543c287d08f3b1e742c487a29aff02b434193c69ad71f6420c4d578af61ce40c19231070a243c44283629a8b2e7469cca85038e2cd2699c1d5173934b60e78a309a3b042c53d4d1597e62fbc37d8bf49a1f002c00681129a1706545184cf39396075c5164ceb8396073c9a44ce98d0e182a46ec1e111b9338602d808c99a346d43b94ccd8c4a01041024cc78c7e08a2660c6e305e132f61258a669973177c3fe4cb18c4a098401d8204857f097c15f4c3b9ad630ec6af4c8389462cba61dcccd04a2382261bc81910ad07460e88b66881b09fc13e840d196208b25dac1d514c52ea6322822c914f00ac45345a5838e2baa085c5a30b4a0f3c08593071a41246e48d8ba91aae09346634ba984a6091c65e491b9b86357c1248ccc90f711fc04846e1839e2c0a2cbc91b03e110363018223003d0d5631f822c857b016c02b82da844b0af411242eb8bd20bba15fc63f00b608b215dc67b04f1042e1e7810a844b17846478bc503962daa085c10b057e0b841128c37057e042c2068dd905760d0c1aa82ea8577178415d85a30b2e1ee46258ba903962d221aac1ad06a910361188229044e18fc02d840c844b08941e2c3e7081d0d562f08bb514650bae69c823b1a59089661d834f186e07fc0fe82bf0576042c11883051bb2152c1aa83a505020a0c9fd83c5112a21f4175822519ca1b8465c82ed0e2621ec6f742eb846208ac301863f003e052c1758ddd04aa37a261dc55b0aba0de41bb83a506a930de6a9810a90f717742ef8c43192e1a6c64147c18c8a08a215fcdc710f6374c15f8dcd0d6a374215fc87b1ba6042c6a987c11a1e0afc15d8231060a18fc115805b198e30dc9f7809b0046045c0d783c70176208c44c4c37a2f609d243dc2bf021608c49fd864527ea08a215fc7c10216343c6e18d7f0486373443d82bf056a374c9fc8da490f721ec9fe8dd290f71f04687810b1aa60aec18285dd0bbe45ec13a93ef10f634cc0d88cd090f735fc6e185a30ab615742cb8337068636fc1bb87b906a630ea3e0c2bb02160c1406f8dc71b8630dc6bf8241198e1f0443d8cf3013202b40d78da527fa0f1c6e988930cfa0adc97a42bb821617742ef82bb19c20ed46608d0f1ba630dc6bf8dc30482331c3e0887b19e602b40d78da5056e33465a58695168533062f085dd19a2043c08582bb186e177c1da8ce91b0a366c1298cc1027a1b146c74ce98bc2177408785df076a08ec11e8e11199a04f43628e0499a3042c15d8c3719a133866ec810a99bb01841134cd19a1608ec68a4cb98b46156c17d86f0986f08c465c8c371a1d32e61188cd119ba347431f822b00b634541298cb899bb095468a4cd1846230de61b806127ea089a206c40d19d23372206c25704a6382215ec7dd0bbe367a15dc40d0b4a168c1dc840d01be334415e93fb0576362c1578d7e85770aec1558dc899a310342a5810b081a354c6688ce119d616942d18d891bf638343cb8d451c2936262d285a3047636246cb8d4586720eda675c10b1aa6371c6e193e91afe37441ab8797167a375c0d883431a6533466a982310b4a168c6688229044e0edc31f805b0672398c6748dc304b2331a674c25504ae3332670c2311b9237fc11d825304aa39946c5454b8b4a168c8d8440d99c20d542f085df081a0bd43c7810b0ab615741bb93fb19d2152c1a48ceb0ff63344736876704aa397c6a282b31519152e2f085df081a0bd42ae855b06ee0d54141810b0a96354a6b5cdab04b209346b54dab99ba093c65e4d9f8fd632422a5c78f021608c42d1855b0bbe152c0ff8ceb06861fec17b91c10ee533a667083550bc2177c20682f50aba156c1bb93fb1c22042c6748d9f1aa533a66fd8ce90566370a670c10b1aa633846fd8dc31ce636146cf8ce905660a9470893fb1b55367e6cf8dfa9ce733846e18dfb0216354c1558ce91b3f0d0c70a87971c1933a62f08d39035a367c5dacbb515f133860858e73047633846688d8899c3042c739825504a608ec6a9823119c20d0c67483e71cc9367e6cf8a329a8b17841c6819514c21d9c6a24d9f8bba178451f80e1145933a669693fd032a06b46cd82b3146533860858e7304aa094c11d8d5303fe08c46708d9706d23992670c5a30ab61bc47318d9723823a34670879719d1365e6cb87971b3d470631f8ce49cc7396c3cb8e629ce7042c6a98dc71cda0d0c6eb87971ba139b62ee85e11a6606540d68a3f145a03845194d53a7a6354c7398e6d1b85354e9e982311aae357c11d82531aa6470465e4e73846208cc12382491b0a47046664e6d846a093411893d31afe47046634e658452089c31f805b19b9388e02d82269bb337ec6e38cd1047636226d0c339077533ae0858e731b4233446ec8e6d0462094c12a8ceb00b608ac31f8e5b0f2a3992675cce10f2a)) (q (ReplayFast.packedGroup 6 0x1f6c96f4913805e244a9d3c7e5274d4d860c39360a93b1254343549b8e3214c2a4cc3390dd61cca50fc7e5143d525e9dc803d087e189c3b954958cb6112424154938fca2bca200c4012585524631487329ce7195c739548f803a00440bc548d8f061fd43db548b872a0de2a44c78b0f1a36148ae87410ee5521e3cd831f0f410bf617f82fc9e2b1dec3d04ee39dc604ac78a54858a3a146c1815483850a02d2649c7eb192532563f28c94a9031f943f58c96a8ff32543ef8c92a8fb1a04355547b87022432578c7e515e131d627f8c74a8f3361413652218fea4882a3bc57f23914a4e2b99292989f313c54b837f154d4bd628492f4a8eb07cc1a25473892e02d2976c51925d94bae9758344a8e3194c36c546f8a0e51b624984e0a5431bfc96252938b6e4a4a297c4bf098214bc950546b8b6e148aa34c69920f1480e2ee92028a6710dc29954678926276aa32d0ff0f2e448a960c4930a0a4b0234fc4010d3d478e305915d23c5151e2a393b698eb13cc63a5463889a1592a30c3d314f54a7e34a929f2389517e0238484a72f16e49cb545da5521752919c6552465516e34a8b629c0b1bcc702545982c6149aa2bc0d107b6394aa2ac3db27f1514e045942ea4f7173c285808b0a6210b4388848724f619922a3c54711c914e68e385390afa4652639c4ff09f631ca5f1cbe314d60e2454b4be387160e345f15451804e18640f7544f808a05eaa26c61903d5362e0238d8aa89703440a252378e6e48daa24c5cf01a24ca2a23c141029214240895445a73e1b72421c2f51085510e11e82c0a85f142ca1754418e4e4812a1fc44f05e5483e2768c8087bf06141ef920ea87b1bf4962543b807e05d2403c57b070a1ce44034c338a0e30caa1cc1cb16bd50de47493b68e6b111439a4e638b82398a38ac50b085a12f217bc71505ed50d602b801ea867194c51d52bd896e4af2994c4930a0e130295dc61303e124a651881f3145d210e1fc83cf265121069af80d6809710cc48e935f26e6012a2c7c841108622e4494858e89d313a495d4407a36e101aa18c42d0afa242c0408484a85f03440a4542d885a12ea9d5c44509de4eaaa15c5bb261f15cc987542984f60a5aa12d2ab09114a9e95385b2906f509441b8c62a84f1d2c1fe92c2a84b0c1441b86ff1951508e39287130c1547f62b691fca54f1e2495383b909371a1424d542185c62a32a0fc6531cc9242e20f890a989f0e2c1c28c4ea83b0a0414c541ba4761eda203c74b080e1f5a731c1651cc5506639187b889c71424271484789da03840dc884724dd505e46188cca82b052426b8140a82701049a352c98bee4b22a08d0c9064e3f927adcf5b1fb6424418a8f66a81f17f4304872c9f233d5c7cb86cb1f21503672584a51cd5502e98e8668a813180c115520b8ada482a638c0a50211313663883df1899042602b8108a557012495554079dae4e4aa02c045040d4ff623f8670a7f7022c13553f983e60d329fac0a502114fc6113822900ca192286cc6bb21b14fbe136866527c50bf617e874ca7d3415c1889048a7c709b4131863f22894f5e1d28294a7ab106420783ed0fed495e23a9256a7a707cc6e190e5874a0a4a86bd05d21ca1b1486b53d18f2e44aa2a7c54f0aa20dd2225c44b010612229e3c5f90c0a1cb2046c05701194eb60ca8f788f771eec1e150dfa0ba437c36090e48883189c0218440a743418c87586c121c54e5e24884eb0d364e569d487c4a71b112c24552b989d64e0207bc0f7028d03c607892b8a693086c13553478c52081a99cc5dd088e218a989c3ed25014c461f68410a60f1dec0be52f5888e36aa962c73925894ab602d8090a54f177c3c4916b07714a962fc9346a5271bfc2934d8f8a9e15446c7526f8d324cba2c7c7a10b12163a3cec6fd0d161e728ddc3f9237549866e78e590d82399a918c41f0a32159290fc0c7019a007a90ec44b00d136264008d88944b13f427d84ed14491d7e4b7801e80fb259400f407b80f6000403e47578eae14fc3af51f38e6e47c634a87c523e64cba8e0c983003d46c61ff9142a34f142493751a58e961d14181517b8b7e4c428b8c7e5275945868b0938ca23b1f749534c9b89e6326a88dc6212349441e12793d0a1430c348d34c098e76302284cc18703793ff619293d49fc7100c99c4fe18a524c4a044c57d011139962bd923087af0f5c7324da58b6e36926c5c6271b153a463229394893301640c841018932040206dc0a901b53a360c692a491d70fec90e41ed8ade4a4a0efc1df03d91bbe01788ea898b0b2426246ed8dda181430086ad0dde1f5a1e8c78307a247c2739d1e709fe239c48286de9b8f0bd40fd81f91b8d218e28b886289b313bc22284ca815f16cc05784d89cdb068c2f087830b9e16ca732c7f5137f1c6c3d94999933226fc18f83291fc126fe862910706463fb24ccd0e71ffa0c6c8834995937e265437d8998937f1bfc37e89be9cc71c048b885269cbf446c83a86bb223938567b18f7106123cca708c5b10f6d383634c8695132538261e6840e9c0b16e49cb4dff87d2103a6fdc7f5079a10626e6cdcd039e072c4a04def87b210624dac1d312e126b61d585b289ef26d427584f7135926d64da84ef1355377645c88e6934f269c3f189a89b9337243058ddd12d537a62bf85329bbb1fac6ee897503aa25626eec8fd0fca) (ReplayFast.packedGroup 6 0x6f42d791ca890f122c2438431121552de0b085c32a5951ee11a905a985316bc25d4a87950e30a299bc107248910160c6874308094b5e0ca81ab14611c1e38394b6a50b075c4ee52258a3a4cda3c2ca7b0f0a0f34912501fa03e3e8c18b9012a44b1f6420c8a7aa3a71baca6b4c2f8b3a1a1a3c2cc2f18521e143ee8c2a985f1e1461743ef87de3a12617c7eb0fca30ba89bc18328f535ae7568e9f04663a5a696c3eb082d0a1e14383bc8f6317348df87190ede3b1420e86230e821ec2616c3cd1ad52e7e01c92849673029489b49899a5a34e23c2d5632aca4b5c53d89890fb230b439f8b39173e0fdc8e987852449559e4438366a94700a4a515565a5ae30a4ab1c8fd14f555863ec8fe29a6734b469954fd8afe1dd2989d01b0496401296bd2d70e7e1f649898a7aa5af1e3c96b52e79db229ea819c73f29fa4b9c3e842b5a00e3c4c15a9032aabf0b4c3e04d2d839634b259cc1cb1671557611487c10c8e1f52949c1652525080e10187b2907320e40cd52d7985a4b5c613486181c620b44305257896e495a47ac03311e92e560a68b9499830534660555b8bbe1ffa382c521005e1c143775559894a148456944db867e136aaabc61f08524b5696a81deaaab1f6420b528d83a62a82746ce8d0b624a32aa9d2690ac9540ea818da4a433221c90c4d7d9b8236f41a98d7c9cbb1aec3658e5caaa337143cb8dd4aa9f4edc34d88e1117a461c93cd27909b155362e79500aa97058c91655498e7e4a02aa3d1ed08061e242b19509038122ee45d87a0a8b3170ca2c55458e7e4a1aaa1c72128ed023e01b808f2a83004c06b553f8cce54e2904d209238d54f62e685b2aa230ecc1dc81a5277d4c7698e866c8e3b1c3438e91b6a27b160489e54318b7213aca884715aa7616bc2cf850b1d7a1c540a894ad019250c4904553b8b5e167c2858431019e12f295bc5cf256d54e62c0848aaa6f135c1da52a78c524a9aa51c611294554d60d1878908060ee2476c129280104461d8918d022217ac47655338806484aa16c5cb2859139620581070fae16b42d884e50ac20712905c6ff241554c6170838d20ad54be1498a7a99271fb4649552d8dfe0e2c9054d33949a34cc57b552b861242e2a94d1850185285608f81191cf502f625280bc8b2f18642cb4a13942628544ee55279d0204a476f4a158df62852a92c3fb17b951ae31d931d22ca10fc2bf86708e9f19b433587430e9d16162c290f90d6a43eaa08c1a103794f469e8912ea80f1df4a0348cfa8d6233ca08552386523f1aa90c3131fe14246848830d06463f22848cfdb062e4242a8fc1c71521547630c93caaa3722f48c391c50a861efaa8cc74306e94ba61e492e893ef0f241e249dd93ee2772a8bc5f70c7e5456399877287bf0dec1ef4a278c721aac2fc866a93ef289c4fb5513816e541aa88c69b09224ea49e1550b8346542aa87cea30b623a32a86c9150c15542e1ff914eaa1302bc3eb550785320cf414b550580ce08aaa81d4a911c154063c183d30f6d53fe06580d3003d46be3c4874b077246bc1794ed39da623b2a7ec73f0fa953ee163863f101933a628c851b0b4e16a46745481a90232443ee8c8ea9f3188c21f54f7893e117c21354f5a31a236a64acc950fda1f8464854f3813a53c633d8276a9df18fca76c805045a01942b2466f88f619ba0e8c6c30dae1b3c89041a9835253b40e889f0a9db07240e58a1883532bfc0d489fea9d7004c006809082d705340b554e98c3a0cb401881eea9cf004c006822b04fa0812a72c61303dd2e561a98b94a6f708d40f75113a6f64ef42424b1f8b620712337c6230cdd0fd61fa911294e72ff453981d5163d538e1fb9388a6b3015c9ac51f189da47c2a70c2911999537e55f81d713a95376a6e8321062a4272a6ecf7306123d92a6dc14d02d153662248488a9af0cec89d54d58c421d8c39654d38d821b2c8984c95992a323294fc4ed253d47ce27691f2a9a30fa4a5954cf8d2a52a2a66c5b70b7216f45ba4c038fda300aa65c0ad05314e5634a939498071fac60154c78fd2531a986c573261950ae3f486fd0e7250aa07bc50901ed30ee9f882290c7e30eaa64d1bd040e189424454c78dfa50aaa62c26d04ca016c1174b95876220f45ca85ed05dd3b462b9865323ce3b443aa540580764ebe3128206a6db147428b817aa23f447c84286bf20f9447e36286c1223d4a9e1a1940491bb013c011811700ed228e30888dd084e228c42e50c98806068c851c7890bbe4a9a84dd36d275e062c0e2404b8afa012a6e3c3e71b8d165611d85949fe33fc47eb90a30636426a7f8d4c51fe20c2486454c5860e0c3c7f254c381f2481aa54c8bd230e52a2161c20d0585530601581b1017552fe12593caa97b026c05f54bb80a60aac10954b99f6e3f7c11f8fa29e5b3cb418c8fe4a96f192496754b58e760d92a59c3cb081d52c61ed89be923f141448f54af9f3a43b41909000a95b05440b954ab8a2e146c39954a989a2133c2a19278a94f1e243e754a5969e31540e58bac9227185c2528912a947118421354a186d219caa35cf671ee20ca479646858b9a1c648ea42898d0a0a22975d2eb0691310e3f58c42880f47442034c8b99121f7c64544358e3a15fc21a526f89da49ba958c56928d51d1e3a392b0a2f715ac8bd549f833e42623c3c3f90f0d115e2bc8456a5bf)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c34049739692312c0ea8a9292e325cc508897113a125ce4b9928d16a525ce9c1897183b207544f7496f847a08ec6b54965886610c42e845338b9614ca4b1c96312ca3eec11f8ff692cb08e4119907492c740ac804824b1f4d1abe4b189650d5e09541298ea492cb258c74f900504ae406a4b1c96312ca08f411f8ebe92cb258c756824520b5258e11d824304823aca4adc76712a3256c4a894b90476090c7de495b92b64c4c123824f2015256e7d18f9f04aa3ea24a8c233047251ea4a7d38513be13f456a4947a15a3e2c18590da92833b04747830b1d7124fe39d93a68fef3b9c774830d1dc91efe30c93cc8e0708cc09282e710ea214c42f91390bca52ea359c1ab0e0517f622a84528a4b358c68d44f787d603ec9a844e58d4e139222bc5690a4901f61e493d48037373400d89a5003625544b886b300fa256c4de8163002200740ba89510c0e180c1f594e3138a451c4ce81d3127e491c7c0899080fb006c4b889550d6601f44a885d7138613dc4de81630df647fc4688811134a15ec20e841f228e47744ce855102fe1ce41c2923f08ae066c326928b136113de00d89a500fa1acc3a8896480371acc4b583eb00fa1d448ee8551129e0fac9a884f7228e382400d8017021a01f44a686090ea217f43958011003a0c0ca4794d1041238544b1894689ef0fac9a880df23be068c4a0807d0ea24c7c4b284f71a5a01f43a886070c061fdc35692c289ef068c98f87bf12a2108428c8e6d29c6533470684f692cb47742a883eb129f256c4a6894e928301f43a883eb128225bc4a6896492df0fac8a381a3129a182400e8303132a1e0c1e683b692cb256c2be894e928301f44a0875112b615f44b6894f883a004400e8173281e14da4a0c7bf00fa25444a0894f03aa25ba4a7d1470b6e07544b28739070a13cc987494187d6107420f8941129e47749a8855103ae24e42858485027212fa4a7c94112a61efc03e857312a2253c95c88e322aa485c4a3896d879225761f5840e92b717344b64949a3da158c400928689ef01f42b9894909ee51724abc40303464a546c447c58f8a47324a4c95109ee4cbc268844513551efe03e87510fb21efc4d38945a50e1f162b191ec8f7f01f43f187e90fb255849aa89c68ebf0fa44a646b392863c844c0407d80fa1acc6e689808d671acc03e8955136a24fa359c07d12ae25443038603134a068c1f58ed923524c7c4aa89c5133a2644359869b07c24334207837d0792265a03ec95700fa25dc4ae87c50ebe068c4a884910c0e182430185fd0f7e26a46e483eb263e07044ad899301be15d49e092a926f91efe92389728ebf255c03e897712ba1f144a8875f09d616e424889450f7e1cec9ca47bf8f7e451c923898c928b0f743df84eb0b72491c9a8894501be15d42ea94cf11c11efe27585b90d361efc3bd897b272e553c1ee83e126a2037ca54950311c226bc95c85810aea48c44a4497b89d616e429f85430baa4aa48e247c592a225f48a39247133625cc4c789b90d360f8439d897f12f61f1449a88e90baa15d44a7497f8fb21f7c4cf9355136d25f6279895092f716d42c485bb12da3a8a4aec95700fa37344a8841d0022181c304801d0c0617f44be8dc912f63b64354898513821a544c1897f237e1fd44a1895d02ea058c7cd4de984aa093c74947bf8b7212449d4951b0f7e238429f85d49bb31604244497792ee3c624e0c5b909221dec8b8407d92ae25dc03e8f1892ef076479b49758e761a5493c49618cae48a203ecdcd00fa25740ea894292b3172c6f4475f8c1217f430386031b9101f64a884210c0e14643018e6d248e25cc359807d0ebe07544ac87df12b51d7e4ba87df12ed01f68a3924708421464736807d0ebe07544a4475f884214647369247228e01f43af8dd8929b0f24207475f8ebe07544a2475f8e761d7c1f0869b2a9e07544a5894d07d613cc285911080fb1d7c008801d0036005c4ba84f312ee01f44b0873b0ef60f84ab7894092e71cfc9b891cc92af25cc4e081d512ad3a8e4e189b72862271a600c7e1180113a69be92a909d1201e0c18806963f1024751818d163d3d8e16a810c9e6f075c4a04f2d9e923d041508f369c2b38547b1830d062e3cb2790c1d512b93c6649c81d512753c3e78c8f2106a63c3a4ddcff11366548c84849b39fe20c7c848497f883a004400e801b002e25fc8df91c08ebf1d7c4b885c90b8626ea4d7c41d135e46fc4d9475f8b7616f42db875e937710744e191bf13791d7e20e8011003a006c00b875f237e25d24b6c7830bc2068c976495192da26ec0ea89509fcb0f547294e159ec6385418583151fc95016130940488270fcc20952318e8617840c69230aaff16a42d185649c23033c0438148995b167c7084c85990a1a646224c97992e51fc6564c018fda300264bcc970fd23242abec7430e961ffaa4cc629293155ee33d93c4aaf312dc06b55779d5e55d60928e8291e30cfc9a341e183c218cc47855738c0a0c0a9dbc0fb239616bc0e052fb84c64bec13652fd8b9e480a8f8d3b7088a4bf2144cb3b150e29ec1449563164b0f849238b248513491c3c28783228e068c8ee83eb079a4d4459485570772037c07d80ed0e760a2459891f11cda2cbaab8c20b27f555be2ba817caadb1a54a8d556b89e61a54a81556987ba4d42ab2c3e1272d558e8a38b28a9af) (ReplayFast.packedGroup 6 0x368c53382531b513b066d48da71b4615542ab8d7b06ee3ab611d835317cd3a9614c8a7a9d4716ac2d48e689ad7001c6aa85170a3a513c6d6851d0a3616a42d583bb06060ee41f38d6b19de36a4697831d03622d3a6b5cda3000e35546db8d6b280a36be3658db49ad7001c6aa80411b52145c28e8cc302f234bc0cb831d152d346e28b85530a92122424584b72555305628b851d02e929ce31894ba914706b46d64891827e0a5a04ac45501291f6e1569442800f001c6d444638a2e118a199c521094a307a03cc7db28fe3232010c4611145001e0f380071af6008403c8da3048e23b4199885510a222444398a7305ce0a7c60a8d0d055e36bc14a8a7b14ce0fbc66181991a35305631f80dd101a0d3c12f838f0332330a539cda310123434099812f19863a7c6774809822a046c090812719de330c6d9803700b6097c43d43339b46091c01083328cb336e42aa85491b6a1dcc3a98a728bcb33bc69781ab27c101e60038d7b1b46091c03c85e5182a19622f2cda319de04bc123802127b2214443982e7053e215c40c8855112200b40038d7b198606642f2838f00e618fc1a7804d045d01e66d1824700f2202466181990266346c53583d514cd346e66180271b46091c0108db728a2215c68d8819009a01ca68dc24703ce07a442a8851112221cc1c782e7069e0a7c97d48099b46091c03c80071af6016c74f8d0d024a202428c851d14ce0f5490f8a0288c7115423084631b624af46d94cbd809e048403b4c1583ce097c14b8a668bcb36d46d181e704da0a5c65e40798bca34bc0ca8021000e35ec03c8cc31b46091c534880984be19666da86cb1b6d01e62f28d2f0042145c1268197153e01e46dc94e90a42215c6d888190cb2368c40481e7052e29da404c517008653e492b84551b6604d403d46599b7215542a48db50ee61d4c5514079804217946978197049a29a401880071af6079c6db945110ae22a440c807919de1964686804f023e01ca32ccdb700d616a42d385190a3a0184052801f008636c44d58db313861a1c28d85190a2e09b4a3c8d6a80f300840f380b7052e01e22f2c51702ed01e66db8cef0b4e16643c28dbb0f5652ac3138db10986129460a4021860a0c6c1908323061236b46978db91b4e00846da824f068233bc28e88091d4636c403c8cc2868300fc9b640799b6e00846da84611a35008628d8621235652ac6dd83d30f09001e003802106360c246d683951b4d008601085e510ae206403c8db1006a0d046778ea51d3e330c02886590266368a752c5e500f236c401a8d0d1b461c0e15587028cb308d4a004341800e1794427883d00f236c401a865910aa20d41a088970e113a8e28b851d00720cec0bd49098b5216ac1dd43419b5a24246dc83951b4e0d0469781950356536a1a0c03906824db2484cdad072a42846d3416d832a06ac290816c8cb3179403c8db1006a215c40c82350cb2330a21dc5a70a2e166421d489d8f2e2a1a03cc857103201e46778517113a330c9dc88ed9b6a36dc3658da2913b00b411a865980a223b221dc4c1087501e642c889d10ae206411a8517008619646d989091b6a4ee4a7c8cc308aa009c028819900f11966021851724ae12dc6da8441087618c46dc84550ea61962484c6c91b6d179611a8333804207aa003c007004318646db4007800e217442885550aae082c1bc83330a2e14749bd8021006205d469740078aaa155c1058379066636bc1ab82350a2e001c41e884f1212494c10a8db50bca4dec01a80271b624ee46614909846a145c000805126f65394661861f1b6a4ee46d84333860a0c24a428da6800f36bc1ab8235000e3a9410840079d4636b46d78357046a17b41998da705de001c75643338c6236d46d783570aaa155c1058379046a146c28e830306660cd46978db929d236dc42b88a912123ab61078ea58552368a484c51700a601446868cc327723a7c6d88cef094a2422751c5ab0b520efc1dc4e9f806e146428e80a528693a4e69e819719a53a3e69d8197199d331669881971989391e191952a9c2312947204e0d8bee17e43554c97894639123edc751192e1f8c3ed8c8e9b9b233c1ca8e149b1315ac8fd4d2d9a5a3c0488a84a3223134b6696912309423c1a696c49f094a3c0a467c8cf1a5a3ff479783231ef926ee4dd90911fe126eea9089ba9ad718843984d2d919e3ff418d831f1e6530de01381e9186e01e268dc4a513050ade33e82b70582468413c49ad875a26b2660c15302e931c655f8a939432074c5b346bd8d7a420436390868d7b1adc35e907e938f068c97049c58b7615cc990899a9387029409d84d700c23d8a34fc7890d3d165e0168596914700a445149bd814a532a4dcc7ed1da1260e01a8982936f008c723497b85ae25ea4dac50b1c2126c601a9556935f15bcaa549ab8c2e53da07bc08101ed26a636994d29323173c4c8442b8c3e10aa4d3c3191981267e09c8c70933b15bca2c48f58c3623d24cdc7db24ed265e37394d48d0b1fd4342449b8166126a21ac5cb08692656a3c93ee93270f34a30452f8b9a14ba4c8c3cd2919263e2bd92a2931b1f848f9479d8fce1e722b6c56d254110ae01a842a87df18fc12f83ef057d26162fb86010e821974a7e87328e8f1e2c3a349838c3e4d040ef498185aa4f6a4bfc619227125f615280a1057525ee3e6953692ef)) (q (ReplayFast.packedGroup 6 0x214c43885ed06a234ec1aa8d29067e353400383c71a7d0d56016824703d10d4643e8853013a078c182802b029a269c46f82f1069e0d4c1a885e90be607c4004804d07aa08c41aa8d871b3a0cfc6a843d598620f546848d511aca0b4406e45ed813a0e44360886710fa214c18285ed1a863884730802b029a0cfc1788d690bd2091c89c45ed934e17963608d4289b7146c28b86210f562f2a1eac3d504ba07cc0fc8d8709b636721eaca6706aa07f46c388f11b39082631285ab0b52082400383d504ba07cc2f288fb1cd117966e085170aaa155c2f28d31198a0cc42908d7d06ee2ab22f2cdc11b8a145c6988cc50a4206c452043d58412001c05b85990846169c261851707aa34c46e08dcf198a55621eac209000e544c3128205008a07846988393816e166421185a70986145c2908a83183e065c2528e0a83c302dc2cc84230b4e130c28b8cdf066632ea003c209084602dc31285a70a2e166426181e10726337c2528007040a307c02285211975001e66f84a5016e166421185a709860a64a8383d5000e32ea1c9c0b70b32108c2d384c30a2e0e4c14c950707aa179412985ed1a8e14840cb8a6e8bdb12945f645e5816e166421185a70986382c69b84a5000f14840034393816e166421185a70986145c1028a67008a094c69b83331c1507860008209005e0274312825d03e60e4c09581e11c16360c252957b08c7465c05f41e180021894104825d03e60e4c28b81e10a42065c54141e18002189412e81f3072608c430d86f3083616a428d85190b32078431c860b0cea118c6ca8d2b11f61ee444e8d8688c704ac04e83ef85424bfa1c9c0b70b32108c2d384c30c36145c66f8cbf094a19ecabd8c1f10da148433b8cbb0d1a23ec19ec797199d078612e8231000202740f0833d1a9632ec15b8d2a83c309741188001013a0e4c33e839110da0fbc65d8cbf066e07843718cc887df027409582df854e35ba15ec5ab0b5239a465d416d8a4200bc000809d0a2e06c41f788ab11ea115415e94c110422074419918d072205b470742bd9636045416f8091057a2d121f7c09d104a1aca1c9c5ab0b5239a46a54391854e2e4a104c2090eee32c2104c2611962108c05b85a70a2e166419e833107aa130c1c882091bb637ac69a8d811b7a1294290823b17f108262aa855707220ddc05b85990846169c26182610412148469b8d311a8e1294695823b06a62fa21c8c2610c4a15542ab863f1d0a0afc67482d306e9082605b85990846169c261851718f6098428b85550aae12842528dcf1ca2382c23f820906ee365411d835317d5082613081798c4a4782003c51718f5000628b80071aaa00040bc88ed196250149dc8291067e0cf41988db119de36dc6dc8da91a5e369c30d870482f336a44768cc3000e355400081791a5e065c6d182530b4e145c2cc820919de0e4412e8a6f07260cfc6dc85211b620f1e955919108ea13021c9ccef000e35542d38599237a36c42618db7094a29b20bcc5170a3a011419e8178872335ec02880231b4604ac1298001032e01cc40983910726369c1858b948727146c28e85550aae522c18143919b46094c00080071aaa0c141988b951b4d08260038d550c4a330c00085550aae010414894e1041223ec12e83311a5e35ec1bb8da7071f065c1a98a788003001c6aa8d6b1d4600040038d551ad636b42d585a91b6e1e5c6d0400180020fbc6b58da3000e35542d485991b6e36a453d81f303fe0e3c3dc87b706723b046d7911b0c7e33a21c7cda30a3214745fa82550476094c6da8d7b1986016c74f921f1a1a202450e42ef893a4aaa000cd2f000e35546b58001067236e41c782ef072236c429085a90a2e16643dc8ae48723001c6aa83ef1b46145c95584b71b6e1b446d9438f9b7236b43cb8db6800334bc00082ef832a36a2000c391046217946978da7029a36a46b58305072635ec1a9838f111622341d8883d10620bbca6d85ed000208521c9c3910bca0fbc0038d5504b609746618d1b1b6a118c51d43918bca34bc6d48d6b0f2a06545178a4707ae0e441c18a44872334bc6d385e51b5a35ac18283490f2a0f1c44a88331b520654a6d80331b4628bc12a85171482226c33b888f08321f646db86f3029a0e4441e82ef0bd217c437283930d1a16fc8fe47959b5a35ac1a48db71b46146c28b878f0f2a4bac6dd87671b5d0e466b583491b6e17946d483051b5a368c28d85171116224c1e3878f0f2a4bac6dd87510ece3b441c8465986a21eec46f45e5914634ba1f7cc151d4a368c6d485e50cb208ec6bd83ef081d196660a85170bca4ee46d88c1b19de35ac6d680071aaa16ac2d486591a5e06c458d85211b4336846dc4659800e35546d68cef182a306c6d485e51d4a35ac2aa8557066e369c20781af07de35ec1bb8e2e8bcb36a460d80071aaa35ac6d18db504aa17941a186588bcb368c6d48db504aa306c2f24ed184aa36d260dcc151b5a33bc6b580071aaa15542a481f304b609846d48db5183634bc0d88ed1067236e43b98753166d3b466bd8da90aaa155c6d3837706a62ca260dcdb51af636a40038d550aaa155c2a48343066e36e43b98da706ee1d4c1a98c1a982b35ac0038d551da207e460a8ee69da3330c14c8ed09dcf330c6d18da904a636b46778d6b000e355469781b11253065c4944ee58fb60ab411e918a9da3) (ReplayFast.packedGroup 6 0x1c15b8355109e21548c688971db6389c04e957b057625f415182a6800f02dc137829904520ce40f3800702da09bc28b85550a92002471881e31c3a148410487731c421d4c61241e38a2e464423a815f9c4e1b2c71040098f0a166404e826f03c616a428b85550a9206c4599815f00121ed473b8771150e1bec59b415f881e29ea004c51703622ccc4af802b016e16ac2d385190a3a25ec09780b5298227ac51888210282057c01d820100110ade05b826f1ac20a4c0d88d0a83cf08a40f382d104de02dc14c82b685a30cc46ae42b78f0a08a40f38d37000e05b418285171bf2357470b890703620ce46fe8b3312f60bc468992ab2322046c28589ea83cf001c0b681e7056e34dc3c2809d060a37e470b8907036237f44bd8d130236165c70542b7805a08a404e8305056d079e0f3826f016e0a5a15bc3351a6e186c70942a79c36361ca508d16800f08a40b68305000e0cc419a82d5056e0b7c1538e030da2382a153c09d06aa091c4278857231a208c40c82a70da20aec15183951c750a9e04e85171a8e394409880bf057a13e49dc82a719bd0ade15b8e590da2393a15bc5490aaa1dcc13780b7052e027428d851922c209541688a670c5a099432283950c1619d416f92bb109e463413c829f056d0b7e6b686d11acd0b56016802b1a510b462a485550ee609bc05b85ab0b4e146428e825514ce0994136839500b600f400f80b505aa0ade36a8e571c761d4c1518c1084ef09546ae4007800e350469d80b70b3209bc2d382991a8e130425181af165d001e00381b11c3e1b4471340078b3202dc2d384c104de0a6459780071c3e128c7134007816e166413782990b4e13045978229060a145c13b82b706724aac15e8e4f1cae001c72042bd8942325a15bc02b013a145c15b81310942128ca608d6d1c8a396441093b910a6337c12481e8856f145c7278e511ace165c252812b1c824ee466b4277860a241c05b859904de0a642d384c1165e08a413b82b71c16128c70142b78c9a08a40b6825514ce0994136805b056e38f42518e3a856f0da42f642778c9a2cbc28b8b330aa615542a4833925561dcc24182f1166e2cb43a984251c9508a6176826f1a6a08a46ef81b104ee379405b85a70b3237ac14c84c1190509de17683051a6a05b41148ddf120e378404e826f016e04bca60881d231a37ac14c897d0f0a34444bd8df4845300ac04e826f045235641ea830506aa376a114c5170aaa152419f8ddb1be208a46f182090a421dcc6f382550ea62fec0f98c24845300ac28b92ab2322127422a8229017e208440b82771992094c153c19700f509de28b93b908ee379c36a8de4845304c40958de508ee33220b6c2ed013a09dc0b68331045105b6176809d02da08a66f682d11a6905b613b8229013a09bc1828517067217940f981fd056e0a9c69b8e0f1b06384c01581b10722219c435885f10461f6c0618ccb093a05b49558e00854f08a413b82b7060a0a9c2f88d4a854f08a413b82b7067202741378517072221ac41186c1054e34ac6ce8d91005606c400382ef01850a9e1148277056e0a9c04e83910d82219c42f85e503fa07cc137830504761f6c16f93ff022a04c402685ef1a860af443d8d40856f0ce404e826f0a2e361c7168e311bf208ec2f382b71c42333c00393b91c39179613b8229013a17946c38e2d1bf208ec2f38a67056e38841308cce8bcb08a404e83050bca352c69b8d2b054e19f411d861d825e4bfa2f2c5e50be3366415085ee8bcb0a9c2f742f19c2614847004277813a09dc6948d7105a300ac178427784520c140168277109e0d5430e81e884ef02748c683911b320a84138422985da0274182822904ee34ec69a8d4b1a6e0cc41c88d2917be0d5213bc2ed0452179413785f104ee0cc41688e2084ef00ac04e830505e202747078d7106aa213c8c682770cf6399a2f8c02b0bca027418285e706621b0470785f11ae1179e3608e2c8bcb027413783051bda0e4443388531bb60d546ac82d10d82379a168c63f0c4a33a2114c2290c7e0b442f28d4a85a306c401583bf013a09bc18285ab0b520f0c2f78895112622641dd82f5053e0a9c1528853231a208c6918277298233742f3812b03e2338c12d8d70845316ac1df826f060a16a411483bb05ea17bc14f82a7054a08bc0308d2284530efc04e8d4b054e0e448c6887105da34d413785ab0b520ee417a82d107d208bc1148061046230c468342d185da34d417a826f0b5616a41dc80b714f654bc0f98229045a34dc168805b1a0e32ec1298c3085db09bc2d585a905d20bb41df83ba8c3b08cc6c1461b8c3a0f540f845f186aa0f561ea88568bdb1914169822e8bd3096c74242ef85de36321a8c23b06a60846319821085e30d441c842ed85da34dc04e802b0bd20534015809d060a0bc42f8827706a30f5443542ed813a0c141a885ed103a0bb401586b285db0c1404e83510bda213c1aa8d3b1a520cfc176887f10d217cea788d4685db35343718305013a17b443890a105da2eac695834f1a7a19ccaaf8d0704620a9461845eda31a20f413b8271261217c415082ed05e20d3c0a68d070ce634aa1a8c351013a0c146a58e2d029a17b46b88355109e463441e82770be20bc22f6c02b013a0cfc73889a70bd322041eac8230d650d4604e826f016e0c142d385170b320a9c1c88867231a))) (q (q (ReplayFast.packedGroup 6 0xc5c82445f1a9be075463845ef8806271a2f3c2cf00ae135c09e85e28bcb185c01784268bc702b408645d394d62f9c1c28bf2858301cc42d82c08b2f184c12891388b2b13ec521451994661a6451f44dba8722eea262c70b0de112ae2e784c087230e4461f44258afe10fa20dcc43187d0f565d181cb167d0f1e2e59202878715fc2b243938b9649221c8c7ed18810e3e2c0848486d309744c043558b22164c45d84aa86a34ef4766434b9fc214a42b4856f15d10cfe14a878486634d9c0bb42f185e22972197c6fd07160cba177c33114bd0bb617782ec866b002c9414333838e0cc60e581c913bd0bc60e58ae085df071c0e58aa085db29440ea8bb085bf074c50042d581a21302168cfe706163f620f0c1e11d410af60c393668577059c0b08abc856f003493942b183962f0a142c7f3082d09de0e78b04839b07344fc422d82ca2d92114c1cf161108560e78b0a8423071c5e842098396298a102c1d713c507ee1858f7e83c3078481141e9808a4eba0f0c2511f4905ae0bb92cc829b0af47088e50800f001c004c3cf001101362aa855706e9001e0b58007000201341d28344809b0c140a6816b05aa07840f48855112e01343848e1a809b0c140a6816b05aa07840f48855112e01340fd82b11a963b6c71641fb860a05340b582d503c207a44288873181507c609580c483cf0ab410841e182d601340f3416b82d601340f0926083c7351c73585211c8907860b5804d1cb905ae0a6804d000e000405b83050b4e16640fd84c303c20a2c1ce833f196205ac533825d03c61aec6a541e38aaa155c1bb81e319aa378c700838f1b19078e28b84a5183e29fc29082f1032e339a0b5c0b703f6145c6a38cdf1c8a37ac7358e0b005614840cb816b14de20bc12e8b951b29078605b81fb029a01340f081e304120af40d882051c8a085413081f0842b337c4948e0a840b129435d8e4883c701340f181e084030ab41a841f18a2e2c6c25284251ca211fc58b41e3816e16642d381fb098605340d78b1903e62cba0f0ce270d7638b20a6c14d0476013470786bb1c1505360a68d95009a1aec6cc414d846201340038001060a145c0f1802b029a0784a7d81e7048e092466593b91c16178c35d88571a463924411809b0236129405f41e79ae21aec6b641e1829a078413b8d6883c3091c1258e06829b078c1188007000202dc2d385170b32079c0a681e10bd2016c10282c5045a09f4a7391830c52130c0f88e271c620ccc70e41f18aaa155c1ce837483c305340038001046207c41008ccf19ce0a2c8c181e119a908060a681f1000e00040f1823104a637e414591831c260e4c70041f1867e333c1298df8829b001c00081e703c608c402680b7060a169c2cc81b1029a07c419c862929ce08146718cdf1992332c12a8cdb0cb253ec0fd8cd3196e130c66a82c5056612945a041f183620efc2d4851b0a3216643dc82010c16539c1028ce319be339c0f8879704fe20345a482b3196d081628c851d0076174a100c5990b520efc3dc81b1016e169c28b862b03fe130c5998a87165e503429087971c8907963cb8e60829b08c41298257040206c401580b70672376c70381e5029a53ec0fd8d13040a3802100c2011c25081604d804f10ca106c49142018b3216a41df87b9016e169c28b8e0703f6130c7008e0b05e21e5c2528ca283f7169c28b8599078d079e31f81e704a6095c70341e78c7e079c66d8255199507c628b91831666148466a41e78462001c00085f70076081428c851d00b60a0400f41e383c618fc6a182551a6d078e18280070002078c0f38cbb04a634da0f3c5190a3a00ec2f4805b050a007a0f1c2310a2e0b54694824b0492350c65d94fb2772341c69f809b0236187c0f888571046082405f416d85923a12026c04d077e078c05b829d03cd057e11f8a72809b057c02683cf1bf1057e0268007000205b46fc8d83073a057a0b6c1e3009a001c000820b1bf20e743c2816d0696136c70b41e3809a001c000868303c6381c3658e0a83c7146c28c86390c4a182a026c1e3000e0004026828b0011057e2aa8557040101360f1800700021a0c28d8519009a191430581fb0c5247a4748404d83c6001c00086830a361464026860b03f607fc31282b714cd013631c804d05763642026c639056e18bc0f1800700020c1428c804d1afe299c10a815f03620f0c53d88951b8e217c59482a729760d4c68c83a51a210856683811b29760aac8c5404d856e001c00083050a3214740f981fd050209ec00f804d042a015c11481ab05bd08a62ab8555162228bc1548e93074a0ddc58983531a6a065c664421585be057c76d81b1112a2264588885f10460aa410a8229069e0e9416842df9a861b2c6a342d196262c441a982ab1a210aee3658d94856f08ec12a8d908453386c69e88a71a31078e05b81e304520a72153c2a90b2908a61e781e28413351c2528d3e83c7001c00086830aaa155c0f3839d0696078c100c4c5072e0dd20f3c00700021a0c1a2834d05ea13140f1c16d0a361464972416d84ca25445334009879229ea003c3050452079c0038331001209bc05b829725ad002604e8d2906aa213c8c68d4705760a8c1ca8d3c800f08a413780b7000e002419c8d4d1a7616a42cc8d470f720a6444e400983ce02741828d2906aa213c8c685f2800f079c114816d060a) (ReplayFast.packedGroup 6 0x241c3eb4b87879e54d25c1c40322992e069438b7b88062dd62b181c296b3100c0d183bc96a300dca7580d6969312c425c85b2968b0a54a098298968315bc52f46cd8d9a419a302c6010c092cce353801b236d2c5e2cf81bc96231cfc3ec92868c0b18143564ae781f651ba572c00b03ea021497d4ae181f630ca56cc6570db925862788960815f174405744d98d321362556c4fb0db52a7e3538400951f03ec903498d81e601a2483c77d100124062019350900f1b6c47f8901117a45648be84ce8baf175c39c83850ca613c48f58445121e201c45e936a9177033c58b88ab819e321a453d53b05e520de1e7947487930f241f6840e8e174dd414a4287a2ba0a1c305458f8b1e06ca1fac8e911250dce170908485e3002caa040cf85e22e041fa88fd170e1f9417883f511fa2e1c5208b8106e61c2c06743f585e22e045c283f50fbe1fa454f8b86819f2d6439d83eb0346033c38381d926a2277498f80fb168a55945bd43f585e22e145208b810aea033c383937d11c2461c1b981a30e162d6441b8b831db22e1c4e08c0916f60fd45a2483796b20fac06787070aea2ccc9be470ba28e0dce45d82f185e20dcc5708b4911fa2d021b9c1d5120e0facaaa82f186e61c2c5888ae1019e1c1c1789147151e2ab2178c2f10e1707541b9870b019e1c1c99588fd19560fac0d19355263e1fd49a8914709ee312465380df18da32941f0898c8e17229c483452984363ac21b9c0cf0ba222ac1b98ae115ca4a141f581a30bc21c1c9a881bf09ee155c56c89c115ce1e2405787c486e70dcc0ea8ca886e72d440bb870b1156033c383883703aa0fac2e38c5d18da31240b083c106fa1a2c1b98ca70a523b647ba83e1195520de41b88aa951f1cec5ba8a8f2aca2b640eb84f713b92dd60d1931f25092d461e4895d115520de0d1931f26551c2e8a388aa819f12740678ae117022d448a383eb18da2eac0bb8c5d02c214a441b8ed90e1632ac65483c11eea0f845c94837893a033c4518b748a530f2c61143738a521ce441b8372975725b45a84b9587c243325c9c1d31892491c4ee4b51893a033c5a84b7599522e0462e83c1194e2e0457081770e5e20dc62e81611ef92d46570890717012d263f58ae496831f945734b3391ca2364a1e894d16a12c663f28c0881df032424b81a701de520a3d5c3d30f55254e31286290ee509de1f38e08819f033c13b9147117509de0679147114d033e067827712a62c62589c73f0fad2c16064922e92a7254c13b4ae38ac2070a564c4b70539254e1e481cf03aa25745824277957a0f24520895d114d033e13b8b13019e254c5a88b8516ca16ec5ac8575117607640d183eb13ba070427b80df16f613cc2ea88e111ca447446c8b87287a2a7e76c8b8292a70754067c17704ee1c1c5898a41157a2a7c4a98ae5155a2b245738ed90e5e2b8c37e837f1ee2229c0eb81ab13ba3be4067937e95931cec2de8953114e075c0d183eb13ba48f498f84f7151e26d456c954f15912c6e2ab81c284ef09dc5b28277162f075455e427784ee228e1e6895c8e170f341f587830b9e1fd438591d484ef228c45382769147228c5204b138fb22c4c58b8b1b128a322a58dcb13162e2c6c3ec8fe315ce07545c34b1b8fbe2e140ea8ae4962f2c5c55e8b1983aa2d9258bcb130fb24d52385c70b161d2c4e3f288990a4a3b643f68a60962323f4573470796ea1c1c6504ad388061e240d185610abe154ca8481c28e0f0754569436fa86e24d21b6c36d06de1c1a3cdc77b0e7606141f1917f125e24c48ac88870f361e84a4393428b1b4a5c2c6929892c315e4038896095e72e445ec81c715e52a0e1d183a1093616ca539d2d508550aee02093ae845b0aec1168a3894df3b543d94a6da722404a52ecbe706fa29aa517c01b0bba4bb232cc659213a3f6419190bc83f728bc18381fa945f429418e8f648cb319647f3831721d9271e66e8e230281269e0e38b1c93171e0c1dd495f8b36167c05a4929883e108426e801a924f0be44c5492383aa073c57a45bf8b7e3622483c1c7179923ee0e38aa091eb23ec47a8f4a91f74fa447ac8f5063a0c2c82548f59e9a0c1c7a448f18396292a476c2ab2005237e28b953c9177290458281cf170122ae4538bcd038e2b82453c1d51147072c52e489d9a66351244cd33b039622620bdc015001605ea44dc1c715d922660e78a48912f00fc0208e14912b475c3b848938fca4df2447cbaf039631620cac88f03260654754488f9d0e06647a1488d8fea105a445c5730ba922064408f43207a0c6481b488191023d1c185903891030c941868f4085a353741688f3490ff1d0c1bc487d8cce09b2434c00d2715217e1868d5890b752b42d9483da95e20f419183251e6920f67b9832d1fcd20c609a81211dc520be2fb892690271ce44dc466b8c4a19aa352c6a50e921002404c74b031a0de4746898103851eee3f5949287670ecc99383b88f571e0c3cac5cf0f711dde72a8c050fce301a3a9c75317fa1f94601938918091d4e600938918061f9c5ff421f85ea087c1b847098a1612fa382c705049a094c7de4705a0b609247ef46e582ce149a1aac4fd0d160d520fcc00b03f24bea371c4fb24351ace045919c8ceb1df43f787b68cb30c2418690008c3705dc66083468be717cc30d905306123f0a30dc323061a3ed22f9d0611f6e)) (q (ReplayFast.packedGroup 6 0xb8c5d1463798d230fc1068bf080ab18dc02a821296ff135c95f4b7797e20b8461f4b438332432a479c58111e52a4ea2d8b6c951f2cfc17189f09083210434a86971685284664d8c9d09f2327a1a8c131024e04d41a84a01a8662912447cb090ca62c02420cb4b0d322dfa41fc41916cd0d561aa8c8e8f43171478a43519e4e0d4477f469b94661a5c52442ef85de2a1a2f6cb8b0d162dda1aac68b18f90bbe3458c2085bf0b7c17740b98b921a2c05c835485bf071c16f458f838e2f4a294cd5317bd10161f092ae87e31e0c1f5933f23ba2c3c2a8871126cd0f7e2838493287e480a1e6c70126022bba16eca5125e2298a15ecfed0612427a13ec153270d05ae15e81c702d62a120d9c27d05ba2ea416c416b957e333c55f83cb07be0af40ce81b502d63194628818507c607245088dff083230d43fa8c0918c624bc49a85c90ef6456442487a103721a2c06f8c5b111e141ca25416b857a2afc1ef8aed079606740b58aaf15d606141f1873b0b9247e43cd8333125e24c449a883f22b2221c424895503720f3406f81b3016e4cf40a28a9101c22b6c345850715a90f7e5428abf057a06745768333199e2ba45508aaf07be534454843df86fe0f8c0c2873718120f4c498893514e2236442491eb03722b2c06f80e126ae142456d43d38e76302444483de879b0c641928360878b145c420436d82ce45ea15ec2bd07e20db41e28bb1182e319466b83d918a20f3467190cb0f620e1463043cd98a21fd4630838507b20faca85934f217d0f1615e83f106da0f345ce83d9078a0f645db837d21962f4c1ec87f5179e2edc1be816103a63d9c5008335081e15ec5db873b07d22e9ca988c090d2e2e6449890c711b217b4a0f875d179219349fd43cda28e0af41f8836d0b1e058460c837d0f060f341f581a3076e3d9c0bb91d324090db662a8a7b07e20af45e08a9306da301c1be8c6907a62a3c64043d386fa31a46488c8719a632341c38bf1080a30fc0bb81610d36101461f83d307f614a2603c36d02ee05841e98f6686db178428b85cd180e0e1c1c5837d17e23234634857f0a6a46fc38c8743031a4da46098377274a0dd41b6944922dd301e2e683d321961ffc38c86b095272a4c15e4a0f8d2e1a5461e43f1980e0fc45078bb0972b45746534a0f92ba0f2c60b43f1857a301c5078a8717a232bc5ca83f129652e560b08c6f06fa0f2c1f581a31ece42fc94d83e104f6312a507c2bd180e283c5ca8b9c921b24c4443890c972b2f4c6678b948a533dd47a68f7b05460aa47a285291e752e563bd85c902c22edc1be83cb21963d9c82b833529a2103c5d386971812431c49785ed22b2405c3d082ab0da23c744bd90c0941f30ac64581d3141e451c60c837d07d6491c27b8c0f076a1a5c5ca4c2b991630aa671c0cf02ee058c7bf4cd38e6e52da645c3cb12b9301e15e8a7b191e2f046488c0718fa31c4669877b0b92491c61f83e1255e24bc8ac868b0f41301e62a8c8f19221dec6458c87180e10b40e987091431301e6488c55191e1dec6458c870b96145c63b81d31432334c64881a3248e301c640858d89e2163266ec14f26cd16362bc873b0d2a11142c64cdb8fea37ba161c2e1058505ae55f8aa1150a1fd41ec868502d5335e1f883d9081d334e8a38c68857b0af452f8a85157e163e1ec895c857b2a1415e94d1157d0d5627e83550b1d25562e48ece857b0af44aa8ccf87960f124aad14717810af655f83cb12aa2bb45578aeb1542297c548873b0b921dec2f083eb03460f849328e1b125e456476787a10de61bf43808ae9019e15fc34b868b21e22b541da8e0d0b960af4612416b82d6033a654c37f1951332e3458ab89993063c99c4cc583e6099a30dc7ff07a10f6e0f983db0c352fee3898bfa99871cdc97c91f72465316e61a80e118b532fe2378668996f25142924bfb85f62fea655c423135d186e30d94549953170c0b3920a994f4c0c1dc4ad3808655e2404c5df15a5102620488088e13034438449c58fd227125acc78916b1165e01385968bcb12942f244c58e7a13124d7c5c3135d26ae01489aa8c27184ca5f4b65819e2d92652c04324ad328e3009516994317dca354c9787fa46ba4bac7e512e913a62b884e8991715bc731416582ca54b2485c90b09152106055884085ef1e2c17b4c838346551a299c1710a651e1e10b8787123a4dcc1314c7b80c6070a143c3db2881088607d84e2843f1d1c1fc91bb043e0884179828698db022c496428785ea0fe41434c5d8d0e52742cd9177238d3166599840098930ffc0838ae309bd310e2bf87212411310628b84350b9630ce8ae950c922b1d048eb915d12293096901878d22ba475ca314c23886614da60fc5cd0d61306e2e687192569305626f801a955b1a2c5564c118afe1c649134c0b8a165252603c5e101f6141c570946d0c8651f2602c0d101da125c14091529807006c9ae4c0185ea46cc1b8854f009a0a0c3248ce497ff37049f8900497fb034495b4bfb87b636fa5fcc5cf23852fae0e589ca97d312fc260842f24a92f7e2b286492a09040e06580d324d2040a5e6c1a307fe4c125e5c82d01c52f0e8a385248873173c21c84ba97774a1c5c1874922c52ebe8a5830297574d6c1314b758e9610246eb44e5881613940838b7497271d2c20487d496f718e49b79198920f2dec8e647d58faa) (ReplayFast.packedGroup 6 0x3fb481282371d912f268138fef046e3b2a2f1c0610bc5091611c8fc906163cba11cc30906423d72094cbe3070e2b0208cc11902523a0a0f0c1e1179208e41228e9897933fac763823720450f0e28b83c297531a0c31c862513de1ab25a2c44722252d0e5a18b451db255142924203940a080a363c6c720d1090e834824320ad080e10187b2968b00b420c8b670fca2db25a1c02d08322d9c3f68b6880231ecc38d863905764ebc3c88011140929ce38d934684070cfc5a28202940b1a0c53749ef8d4e006c166903293db1c3476249e98fce323a36bc6cf0dae43ea4dbc625233125fe36786d3220124ee2f0955291db0a3497748d7a4d2071244ac8951e220a847864895854a23b2432c2650c8a5312230c4611979216601d8ce090a71adc83647e9894a2d82062cbf117ea1fa45f940c18082012426140038182000c062483f804601da413c00719ed20360ec8b668f230a643c24779824204ac770468d82563bf233ecb6716d61f7c5b6467984763aea337c253202d18d67188e1d0a4234ea309c1332ae917ae09b90fa8ad70ab49ff443d88aa10f2234c29d0f09107636786c322090d7e40b940082db19ec76940c3813a030a04fc63904be05b204cc25f29f500b68379109194e00b404f80990c4a32c4130835f053207c431c83510d0612fc20e93b90cde182c386857f1129024602b809086bf027c0168cb104c200ec837809901a23384814835f085708ec865435fa0de027c01681f106a243fc65882610132034409b89e886a311fc49241f1a0de0d4488440a38c8a1a0c164822f1d561aaa016d10920de312c884906f1fe6028c77f829d005a40a41af8ca6805b00b4837809f046625fc4278857231a208cabd81f086bf027c7f9906f04be0d766108a6683e3219435d867d2085028e884906f013e026424e84b721ee329c02acff3006a4424837864d01ca40a4119897f130629cc427856b07621aec885805520860a84051405589ce01ac7198e370bce3c9c155805329760154107863508d222b4469835f06ba334c87940e580b6097c64d409f813e3b348378099093a44240728eff004604ac062881d1046463443b842b208607c4625442b8cf6203465341f18d76442c653812b0c722dfc79381f1205208f416bc2ab05cd07c631c862522ce09748a8866c81cb44248378c4b2212027c766906f01ca329c83791090d76442c3128ccd25c608c412e902903e2410c33d82a1026617ac215813b05ae28122f5c41114f507c697792e914f503968378ca7013e0a34821867b013203448378ecd0d76442c0728c0f013e41bc4f4825d20520a844f681f105ae10ae9ef8f2683e310444f840e5980e3b32051d4f5109d027e766906f1fe609240138099093a44244bf88571046027c0f88efe813f41bc8848c4b20de44247f98ecd004e09244bf86bb22162144439884f231a027c0518f27024225f482192ef053e0b9a051cff320de3b341248a671386098a04fc099093a41bc8848ff30c32009c124897f0d76442c42b88a9096e43dca5191030c72109c22a842b10320a54068868316fe3c9c090804f00e627e449d8099093a216433b86bb221618e428f84e71c6638dc2db8da50a22238447184c722aa0394051809f11ae1de433c92110d1a07b43c889ef221a46d493840e5909e209c0e780e4817b185c05e427388ea465204cd10920de312c04c8eff221217ac7668273279243dc2528c1284e709cc2f58ecd027a3c9c04c8eff221241bc7f9829d005a2cbc43284a5104243dc42993a30c26440a2f5c4e704e6045404c8eff221241bc2f589b708aa30ac41f49b781323bfc88489b7175117ae77f8023022a44248378ff3053a0924a8e8857104617ac05d8f27013a410c6bf83518d76442a139d06f01323bfc884827321fe0d4425189f284e709cc766906f01323bfc8848b43053a4f2487b8c350a252d0e1398ecd01323bfc8848b2f1792144a139c0991dfe4424837812b04e627cc4f590ff094a2f3c41fd0f708ea329a04ccc9d20de44247668b4301b6010482180991896045433d813b1e4e303c9ef4099907e035c04c80a51e4e0484027897d054a27cc435882d01ce131c275850f21fd2d0e766906f22123fcc01382490f7e215c40c8cd718a2045409d8f27009e2d0c0394cd79d9a44248378ff304921efc42b88191152009c06c82950152035c02190f7135643fc35d910b266a144c79384551979334e1d290a4995f4e7c9be4c9da21241bc625906f2212327423f8ca78d96440a64ec13f0a25326e01b813f10f5319624f898298c3442462dd1030d9641ba628d06f2212312e36890fe986b11545e486171856128461e811b21fe02747938c3520851286017813109424b740624c3d805e54a42134c3588fe179c88186b52215203604e93c504f240a414f82a50c7e09744068f26985700bc25285e5230a0312048c13d0121308612390ca924b18e41308924936f43fc011812b107e12940628821103a205c41386bb2216143426384d71e4e013c04d80e52196094c0e789b6982710645b04c0f84a6432a603c13320dd2f7e8cb80ba979f02dc884829d094a2ea25e4c4a3094a43fc23b90f684e7128c139467da216179c79345eb8136045c05d4273825a27ca138c3b1231a4c2413882731e4e00142f5867d0426442c4c090289753465487b49ff93fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9741b4862518262f2400885092902006c81980552abd028e01f82430c8a19bc1f6805b08d20cfc05180e5044a301c3c986831d6e459c00b806700ca034407b84d301b21cfca3c8a6f2a920f0c28d85d1135903664f493e30f65016e01f805b0f2211a406c824307da097460340d9807e016c3c882250485016e06c803f045609c4121803f067e028c8b3841d00b6019c17884930f12137c90893110972047c4f44271807e090c06c8225067e08ae12e83ec844b19141648eb081b300fc121822504e21f04209803f04861914138822b05e2260406c83ec84e3089401f84150485089601f8243130219141c887c10456002c1af833f044a09c21c8c243007e0b2419f83ed0cde304c31282bb17920e44008847d29021dc43878b32882b0b4c20a444184ba11fc01d92ac883b3aac339441b8c7e39d4033874e86bf19146038eb085af4f3c3ba4271a90229cc64a424f849e4312112cb1f0351036670683b522a2468a02acb1f0a4900fe20c803f2212316c01f90292212015411882710cba199c83786bb0da2442c87f80d91dfe29ec14e829904c22dfc7668f270ef2008c15582e710e6207ca5e849d179d036601f910920de1b4487f86bb2216015413886670cc61974118822504c23b3406c82b51e4e04ec97940d981b2036c34188ed0a0e27bc35442b5a0de4424821867b046909c601f902922120154118906f04e23bfc53d829d05320984766812b0d76442c31c82b510ea1b4417390ff05562dfc79342b5807e41bc81482711dfe01541188a7b053a09847668023025601441af90ca84e300fc83790292212015411886bb0da2442c87f8639194a43dc30b822504c23b348b6802908aa09c4793813b16fe4cd4821849d0542109c454887712f109c601482ab024232f4120c81910ee0b9a112c03f194a43dc31c906f20523fcc01a8a7b052a2dfc3818f26807f00fc1204119822245d206cc0a9051a460201fc41900aa00fc23480d9007e09c423487911686015412183ed0cde1a0c31c866307222dfc6e4851b0c1227b45379481044a40cc5d484d3135a174428381190fd619e2138c46900aa03645a189e9192a1df43db859b08d21ecc314879104860fb433786830c722dfc3348dc90dce1f441669163234e09c408cc119143109c63f681d7143500fe02a803f04e2090c1f6866f04c219743318667027e144419f85130bba134c34184b91b92146c3048a05290226b48194271807e015416b824307da19bc31c8663072204ec138841d01a2141c971801b137e52048e887d117520ad420d840b0a49107602a83ed0cce198c12186390cde143406d82b5083a37243048a6f29021a9c20d441d8d3a1a8461a42d7807e015412183ed0cde199c28985110972135c08fc11f05ad0e463b1873f19390b5e50c87eb143e19d450e411f823e55da01fc03f05ae04fc33742d780aa09ac01f89e9192a1df43db85cd0b9e1ecc220805504623b5c98c914505ae32b43be87b70b9e036c2e687b31456262a16bc33f04861a0c6e486e70fa20b348b1850905ad00fe4f48c950efa1edc2e78055007e4ccc054833f01b309841f6403f87da01544f48c950efa1edc2e785cd01b21ecc76b9319228a115401f8041051a07cc06b8731014a1b9c15a87d118420e4201fc055168627a464a877d0f6e173c2e688bb0f661104118833f0152035c01f845f0a1e179420e86cf266a1a9c79282ab072117967dc8eaf1e9a01440b38163186d117e02a823105af1b5c16b442b83aa275216bd06b1f723abc833906508be3192138c26300a9047e309811f1e2508de3be9210840718e426b916280ef3364638405584063184101902920de442403b8ecd00aa1b4435d90ff06a2442a02ac0771d9a4424837842b14ce0a7436890ff08fe04fc6528b5121ee127402a4077a0de10ac88480770da243fc35d910b1792115423a90f7046e3bfc095883f1036179211bc6d121fe10ac35d910b179211d487b80290c2e1154533828d20860a8433d82351e4e135c09d850f093a109c13888a0846b04849ef4077a21241bc2158a671fe60a5403b87bf08aa213c42b8851076222a443987db221618e48d1862321ee26ac87f8b7f1e4e048416b407780a241bc8848ff3052a009c3df884f10ae0ec440c87db00ee32f488581351e4e18e45bf90fe84070fb411b8235040508de11b83ed27fa19be36b866e856b225415a46c780764d1a11bc23707db25fc363906a846f08d411b8203848618e420c8c0f130e1ecc38d8202846f08d46098753048618e49c989b704860cfc16683ed046d090e20e885320d508d611a8241a00e1b3c8124235846a090c11f823b218508d611a823b0d9e431211ac241046a41ac337835110a519be366906a848309043374c9d8f665202337d0070cde3a8233cc1d71439090633c8eaf0482415a33cc23d0cf108d611a8fb904763f6a614c59f185108d611a823320ad20fe028883e82330464770811f1cf929ce53987b2992746f439392aa98a315fc2c0919091ef167447b4c4b8b3a4a42622c1bd0a4930d662287e5187d30ae31c91629843102c0d44bf797e21f945fb4c13992a501c4f4474f80ca1d3a607cbf10fd62fd2603ceab1d212f2631291a28f771eec57587dd15d9289e7478df88eef4e7428842378eee289c11b49e9992627a464646b7927639fa11bcbc90d6e) (ReplayFast.packedGroup 6 0x37c1e68ab907e613a44038ab705c2021c219934d0cce29aa1e6c68f157613cc28b85cb086e1a042d986ad091e22842678ab7117a23848f34391815e006c29d85bd045a2af42b4953315861c0459586a0815f006c29986cc8037075429d83f7050a538c00d87eb0fda2bba00dd14709a214cc29d83f7050a4d14a7187890bc216f41c881a30f8a47b427b924726a21a3c2a885570ac2006c37280df26fe02bc1e684690866021c9a684850c72080c356957316b111a6234852706fe1ce4a63861b159d149e56684e915ad11a656f8add158e1bf440943cd95662ac45558aa9078211a21c8d14709a214cc29d83f7050a4d14a7187890bc2149c0d187c523da491c84d85510aae0e4406781770e5e1a4c0b383cd1ee21be47c183571e7d0e462e5868107224d9a3c8c4f309fe2b1a37cc4f315551a4e067869322ae3692372c4fb09e62b42268c5330a760fdc1428aa30ae6538c55285bd0fd6451c54a87c509ee491c9a8868f153a2a2c06f84f30baa238447288bd11b249bc2689233153611145348a9928a629da366c1d5152d1a4e2de80cf06960f34372453b83aa14ec4bf853b130a2b142998a970b7a2a3434b86cd12f22a9c604892f126624d40d19159118623a435091e70ace15cc55b8ac10df22b0c2e6949b0e322ae49b3869321311be61e08ecf06be1bcc9d846cd978614ee451853a8cf338149b3461b89fe194c986453b8c360fac992914709ee491c0ea83b50f7629e453a8a8907c214ea30dc1d519161f642de914707d613dc9238a79076a29d45438a890d2e2a0439d83e1138213ccaa7911114fe142c53e453383aa14cc4b687910a6625b458889848a6707544b6842b12da14cc56085731296068c4b780090b7a19e43c188eb2a162a9c30d84030bde54d484d82f905021a8447288d9246629ac0f98baa8c3725b4299867911d625bca85861b12f119e64b68533129225b45618ac512da14cc56085730b7a25fc5e18a8d154e0f84933893511d21a82299c96d0cf214cc2154679aa4a25bc4b68c1b2a66542c4bc45e585c22414407453392da2b0c2de897f151a19e42bf87212a4a2a9c4a586cd158a100c3e29351247a1a3c07d81710a662aec2f28ab909d22ada366c72112961cec3bd83e1274e2adc9d889c10d9919e64b68abd0ad225fc54695251296068c00485e10b7a25e435084030f1254d43e291ed11c24d4491e868f0aae22f406f80fb015e2aec8b186792782134424784450b662adc4b288a08deb0024729469381be03ec9988aba8d23266c96f86930d221be437a88ee8d9b2aec07b86cc8d43479c35049858fca2b124bcc5bd151a2a9c5628abd16321cec34b83e10ad225e21f6c3ed163125fe923842a92f324d499188e909fe1a824b7c96d14f52456379815d06992356276956c80ab097402a4129846204a21e6c51f0799047e08f9360915f1f94ab54369870a0da203bc11500ed080e167820284730c6c11c48ad801205aa454c00927f122862c08c0a8bc70b1c2f1485984b6216239ec73d13d9225600494408eff00248d9454b8012152a1a4c00906910d36004834c868f00241a3434580120d12262c77f09890f3e1e78c008bbb1774612487d8aaa24522fcc5f918b921e63a08ca290a7178464146e38fd61b8a41fc9852591041e105896e81ff041c00d80fe905b1e3496d482789e64e14a3384e709e631244ed481f87c2330a40dc1f3011621f2407c7eb15590b0e90682c28f7f15cc66147a18fb200423cec5690aea29023c9c7e5178d1e463f68ac08d434df435047799492073c58641f9810a07e23b8c77103aa07644fe477194921d8e0eb89e48eb72edc3a9c1c7155d1a8655c86a1156d1d3e0e58a648e1f0e3490a45958b2a28f2373cbb3041a2e8a36bc0df05851b368e592f50b36310a33cc4ff09e619e455b46a183ae17544ea84f30cf3479455d467585c20e0491c421599e607640ea89e6841308541048a46842b075410a466f83aa073c2ea84ff160110ae03b842b13e119a60e58bc48c2714542e088d48c13076459a45e58afa308a293c0fb15c62b82289c739195111f62fb875a88d31e74407932e88773bc421d908a88bf481c5d7435f8fba0d7a21dc4a520e5108645d8b84883f22b445788bd22aa132c2c38526867f170419f41b38366007a20ecc4f18ad106e514838118d5105634c85d68827104c50a9526882704cc092812f1cf110465078c8487e7332c56143eda27e3c521e1d2f519910e4696486ac86d31ce4920435f8d161e821aec0f902810cfe2e287068263049c0988e78825b04b476f42d79452174a109d18b04250ad60b7887884e30c84860424382724d62115c4030a49028e2ef89ac80ef028c03b41f19932284208fc41f0842305206ec47b007a19b421d93bb1941036601d82d6814707646384075904e371201fd32d15d100b63f68af080231064016803f002219141648eb1083a2e042924011802207c202dc2c906bd00b6008802d221238e471a803f2086016c83786d10d961aec87f910322160d4412e8bc900aa0da4766845508ea0a7c793804f21ee02844be81210052219c4358817105a01d40e380e280b70044884803f1fe641bc14a86d10d961aec53d90ff2206442c1ae823104be104476682d3056a3c9c06e83f32a6d0156312841b198d004620c805b007e090c1f6866f0146)) (q (ReplayFast.packedGroup 6 0x1cdc2b9930d0b1248da316c7f11bdd10be38f81ff085e198431643f587ea24d24adc6970b72255627d9322929f037c16143ed8d160fb24a5c2551db925263328dd2807f00fca5949458b4a2e2a43cc26510f2531249cc6010cba1d04a8a492996aa01f463149278d9241a2491ce771c9a14846a743b7863a3e72041c08327190816102915d05e6007c1db8301172924660908a12921b333c5ad48fb869a054c1a3481f85c22ffa057c581015d152e2a586928e9f1d3c57643838706083460483e1103e486449848f1803623c2477d4d1167a1a5c8d687c32ad22bf220bc417081d22b645683e107c62e9a456cc4d17a50b0e1f0869705851efe3df87ba8eff106480388ad254e1dfc807445788ae4c72456c95b068d105e20b83bf0fb222b2475c3bf1159223657c8afd103e2c32444cbd100fa2c2a437cbd300fa2c323afd3d7068d00b65388ae9005a1d7a423c7f11131209e39c87ed0c351eee3dd8b1c902715d42bd8b888fbb2d2c1068b5c845308a452247bf97161f745c647bb971a2e2c5ad8b470ace290a3bfc7972019126e5a98b0709362e323b8c1cf09f62c0a3b1ca35146e28cc51683d314911d7e576881f155d138626f84e1089a3ac23acd34b14691d360438141029214246874729946628ec170869b086507365db881f174d00fe1f581cc805b00b401f470b91f62ec237cc697168d1b963f08c088daf29441e08a628d6f47d49404205834e0812356cb790d162e42102c01904091a8651b8a33148a0f843df46938f4205aa2b4c89b17a511660c283e323b247e21e1c3c3161a28b457c856916150f0e22c88990786073c51943c3878619e60e78a368c0f28b4301caf90ad32bf42b3d13707c2222495743c3830a24348fc417182d60f0c0b8816a8a972bac1e08aa08a670f941f18b3c8a4f116458544f788e22f9224dcb4707a62d6a238c3c102d511660e78a4687bf388c61d43cf841a0d8a10ac4f30a0627d20e6c1cd04290b7e16f93ed15e90f0e5d883c117a10cce1e082ec839b33ac19981cd148505c60b882ec85bf4fac49189a6842b085416f8b0686e32abc0e58a36868b0d145c787e517110d163f687e117190bde9858a5f176e2e9c5e9818307c2302449888d9110e4d0c8a041c9838e06745748aaf15da2b545488ab525f206140e488471262277c56d88d90eb21d5c8f585670c9a2b2c045924c82e30f042d2401785ea0dc40b88017281105c63bf828305020bd417b83c3068a0d1c0b8816f0e521d321e1c77f0502152c0fe81ff031e0f3a044c509088e02241e143c9885a14c4450850b0e1a2fa216ec3df14c9075e37d92de80fb075c03e42778f864abc34b8ba080fb01f4616807d003609dc3de8ed9079109de03e801b03961fac3f28bd880fb072c16e807d019e09dc00d81d50a4e298213bc2dd04ee01f40bb80cf00361cbc0ea8a5114c624641e58a4c85bb37ec76c807d019e15a400d81d505ba226203ec07d09350f260e587ed0fd614cc47e8bd680fb01f40e5801b03aa0f24532407d8fca072c03e40f78012249a03ec0cf0a7601f44fb84f70ad203da1efca531812293a07bc0090036075453084591bfe006c0ea8a5312861e0c2de8a4f0d2e0f846619323149613cc27d84ff03f211c452c8a5725ea03dc2e7801f0a3a0f7a03ec53b0f1e01f229dc49b03963b6400d853b0fd61f941eb8bd88a7700246ff853b13ee033c2b4801b0b7a075476c8a6514c6294c527873b24421a5c1f085cf264613ec52c453b93ee033c2b48ed90036075444c8a530ef614ec3af8a4e8a771cec0ea801b0b7a1a5c1f08c0926464e9c49984f309f6295c437847114b249ac8a886d7149514ce3f68bd48a4f29442898a5289ef006c5da43738caa0dca268d2c123b62284355449b803607545f54471803607540e58a5a88d3180c30386ab12510b0e1618c0888af1d9423844378e160a72219d1e709fe195ca2243f381f6535a1e6c2650ece26ea1e3c1af1e110ece35a9078815f1d04928401b803610ac0ea80ae840b0a041d940af815e0fac00d87eb0fda0814a71828515dd08163f28762815f14cc0578205228e0fac14294e30036075c4f189d113c2274c413837f285508160eb82048723145c1e34205a28e0fac29980af050a538c00d85e10b7a278c4e8893913c2274c39c86fd0a260dfc4dc80cf298e275c28b91ed26a2477c273894f0afa10b42b0942d0b96125c25f935f0d6d02be00d877103ae451c102845907d6068c0578783003614cc2f085bd13a227844e985730a26033c46f8391229e27321c8c9cf07c21a5c991894f09e6519a102c3eb111a02be057801b040902be0eb80af003627943bd8457019e451c1e0933f0036274c4f283eb034614cc1c889cf139a0f2c13d83b287231cec3bd85bd07c230241f693a7125e1a2c4eb915913b24ddc4aa40af803614cc4b8401b8a76006c3ec894480370754299914700360e4420e80af0a762b0455385130e722af420183cd01f6070c5c0914b0aa2158457088011572173433c43cd80362aec0d180af228e2a9c1c88ac10a262af439c8533083a14ec3c485e10b7a186c2798ab7298e4c3c2be8ac30de6173446f93690a62126c5ac439183aa14ec1c880fb12010e4629d873f0036252c1c891cd0d1e100c0d18abb09e602bc6088ac307821e242f085bd12fe47b49a8923d151a) (ReplayFast.packedGroup 6 0x49945198a3d12661a6c2f2416f807e103c1f3815b27aa10643f987d901a205bc7f287ba82df00fc068801d081e0f9c0ad810b010a0f749ea84190fe61f64293816f0afe1c8429893d30b764f9c2348729039e180a0b7c03f02ea07e401f8175136a0b7a00ec40f07ce056c04283dd27aa10643f980150a3a053c17c816f02ba1efc00e817c82bb042c0f98dc30ed21d9c9b18264803b00fc9ea841902b602140b7840f07ce082417c814f034a147400e810b07ba1fcc3ec82df285e02bc217915f050625fa0adc40f07d2021401f815b02e60334022829c82b74f5420c87f30fb2056c0ae854b066608420aec15b081e0f9c9ea84190fe61f64268815d02b600fc20783e727aa0f7420c87f328a60dc20aec15b010a0cd401f840f07ce064415b817727aa089c0ae820927aa10643f987d903960fb427b415d834a00742bf851701a2172c21a85dd022605140a0850b2735056e0428153034a007401f840f07ce0cd415b815d07ba4f5420c87f30fb2056c5c68a4317161eec5a98b5b078606041be89311076221ca5a820b079a07dc0b8926b16e215e40cd806b060e09ac8ae915f0ece1d94378930282e32e3437c8b47160e0ed40898b7d01c23c3a0adc085066a00fc20783e727aa0adc1ee84190fe61f64293815b067e4f9c0688979033903f607e8c02810b4f54042857f007e103c1ee84190fe61f641f483e704ee06e40b895430e4214dc1a691c7232a07cc2cd83a908b308442c7875b038e159a1d4ca5f07522bb20dccb8d14862e2c5838b5b168e1efc37c83c3030224c44998935110e230c42481b916a61c8445441b997160df422c94b505d223d415581b90b1616443cd85ed0da203442e584cf26522df213bc085081e0f9c1f493d50afe145c1ee84190fe61f6413b84ad09a2042c390834d03e614669f88209039613dc0ea8a5905ba293c47889330d2e179227bcba50e9e2ee433a8b9a89a308240e5889907db07542de8a59149e1b5c1f68a52895b3af41b8c2090b7a072c1b883d38ef6075452b893f14a50dc60ea874e84ef103c1f383e927aa02142bf83dd08321fcc3ec85270b7609dc19f810b0e420d241a682e903e64f9c24684690a8214fc2ba9265146628dc498820d2acd0cfe29385bb0ef21dec19f8b03145a2bf427d857526290cfe2dd83d284ef1f6475e819d8b7622643bd819d0aea073c337919b04ed067651b893f14750216067803f081e0f749ea84190fe61f641f483e7010a174419f837102fa1efc268874d033a226c3bd81c715aa12b456544d18b4a22220cec7bf019e1d342ed819d11361dec1e1892f0c26123c0e383a98586037c8d3852282fb1fcc3ec803f022a14ec3ce94cd041213440be4371807e103c20c81f3106e14641a682f9074e0ea40638767145e4d6c6e9417da7ce05f41b844d18216160440d848da7ce11a40bec6070ef619e40e7873b0b2a05f2234cb5d169629243ee8381103d0f0e3bd92af0f861a5c61c43718d5a13da19fc03f27aa021420c840f07ce0fa41ee87f30fb20f0c1b88469091a251419f833316a62e345ad85ed0f35123603e94cd04120f4e0e78a3d0d1615321e1c3e707d2164c3f987d907a6134403e815a86e31604045866704d621e4246942482b71fcc3ec876307860e1c1c08b4c810b00fc20783e707d20f749ea84190fe61f64068815b010a14641b885938b2622221b8c2df0b821d32161ca7106e20b0c548474d90de297c5db8567974e159c5cc45c18f7e071c53883711522157c4a78aec8abf2a4401f80d1028a141c44d82c30a472b6c0708a9085bf033c2e0803f022a14ec9f38729039e033c2e0886f0ef60b7a28cc1f321ca20da27bcb4b16e62c8c1708e72810b056c01f80d1081e0f9c1f483dd27aa10643f987d908d202140a0814901be141c28c859288d3033c444886f0b821dec23482df80fa2bf449f8b00810b00fc16f808527aa056c20783e707d210643f987d909ee164c01f813d01be034428c84930a461374706843f097d153651a8a490f3628da291c54d0abe525c25f4519819e4c6c28a852300fa073c28c8a3f14921e44a8144f782b600fc068814509ce141c27b85938412251227bd3d508321fcc20783e9019e4c6c1f3851507ba1f6427b852386662df45c68a4316e21be45ad84450ef64a6227bc0cf00fa3694470918711321dec95788ee85bf056c16f43d3a7ce01f427b42df881e4f5420c83e907ce0b7c06787f30fb222242e083d308d30ccc58343d38fe61f6403e93e50e520f0c1c38afa85bf103c1f383e927aa10643f987d908d224a4579820905be25cc1e98c6e88d3033c2e0846909a31efc199c33302d511a603e93e5039e1ca20adc03f01a2103c1f383e9019e0f749ea84190fe61f642c0874d28a650bc285808108d2051417980df09a2261407892c105f2056c347834902fe1bcc3b3891f084621142c9888910de17043bd87c3125e45549588b410a452116422884b22aa4ac45c589af15d5164e0dc8593033a1efc44c92b111921f0a425c5c1108a212c8aa89372562148c29f856f24ca2bb24c2d41d022525fe8eb858108ae02bc66844d181a2020414c89bd0506044c26891bd053925e60459446929300fc045894892e313fca38496d8cba4d22183c65d04d508e67ad8239063a0c1c79547f18fb237ba387c5cd283515ee2bd870e8e3f))) (q (q (ReplayFast.packedGroup 6 0xc347b7432f9f9e3fe41868fdc85ef289417b84f309ea288a17bca251442140c64f42ed8072517a16fc993131509162358452847308e41224295852a00b216ec7ab00590b0e34085f8853716749a9429984ee4bda149c6cd18a90a26753901d049a3eaa143ccaf101d09de10f8276850b542c016427792d6269210fc01d005907de14c802c83af0a6c01641cd85ea0d1c1fc821f0a9e254a01fc8e511b2238c8ac88e1230e075a016c1f7039a00fc53d802d1139073697381cc84531bcc35941cd83ee34e40e681f7173a07dc8a38c18839b07dc61381cd150e00fc11481f704ee305c39c8b9d14f60fdc1e0878526a21f145428d7f02c2263c5ac891105d2220c1974277950e1e142388c16839b07dc114803f14f61e146138c17173a144ca7181cd11d617341f8422992de22720fbc03f0036227201fca7b13122bdcab1803f167607dc4c48af7164a09da01fc98915ee28c413b83dd27122a1c59a803f16522534593828506fa2cdc114942a84ef29ec1438ed914f62cd401f8b2916761cec5188575039e09dc57b4287966a2cdc5188a7b007e2ca439c8573070a073c57b822904ee538c1fb8a87129a531c5934277845207dc3c28b3b04220a22114c1f709e613ec27f8b31165e479459642118b764c1a0fcd27d090d07de4f58609146107360678a7a82eb05d40c041c98b9a50620dcc0c9092e12aa0cdd11f211a44b436a912483230de41ca8376830b061483a907f0d7242020c2c1850d921afc8434185876641da0c0ce5f0d8a1b4489441758d821b5489041658d861b3c894410b803605aa03ecb3f16da0f9457f403fa28e007444e402d87d6105a00ec01d19b600743f88ccf003a0f644ae8a6102ca00b400e8783050d00b60c0801d06960f644ae88fd00fa53442b4802d29a200741ec803f081e37bc0b2895d0f06042c5fd81f315ca0f6c3d48725052a0a0c1d583a5145e20dc4ca894902ea4e6424c85830a3a4d8ca058264805b0614a8f81c7005906160e68b9882cb00743f88ccf003a0f644ae8a61030201f400e83d911fa1a4c4ae8165117606145d88a5f03360e2c17b4185830201f400e88fd07b225740b288bb0d260bb403e801d11fa0f644ae8181007e066c3a9930b030a0dfc45681c715da2a443728383126229c446c888723d60d84565831328a607220b2d30b0e16170c2898165155d06060c0801d03221fd4a58419180fa243403e819129a22d1a0c8c07d003a23f45c683d912ba2c1c1f18a4317120e144098737068a00fc1c186e5163a24c446c88870eba47ac0c84181803a1fc400e8cdb199e01f400e8b531712290c1c588fd171a1cdc1ec895d160e00fc5ad83e30302033c0cd8b4709361b9458e893111b2221c8f58e6503230da45b8864d2ae1060639b86ff02ca162493a407d803a0f644ae81b900fa1a145308ccf29a207e40dc807d003a1c9c3d5818111fa1a140fb81910ae60f644ae81cb03aa0b741fa8a5883f300740c081b907b2257417641f78fb20f4463341b9803a0f644ae81b903ee24ac3fa822883ef06443f281b9003a0f644ae81f70d0a08a20fbd4d1003a033c2db879d03020f644ae81910eb206e40fb8afd16122be439d899107c21a5c4aa8b0283ef073c1eb8a448373333c00e81f703220f644ae88fd030200fc50587270f5653440dc85b90dc228f20fbcccf003a033c2db819107b2257447e8181007e282ca6881b98fc615cc39b81b915fa28b44468af927ca0f8434b94570ee24c8a0dcc7e30ea2073c29981b90d42515c9f24181803a37bc3ec818083371e0c18283d907d209eca888c1e8303060403e801d0d0a066c3de85bd003600fc53081d50396333ca6887370ae6250c52982dd149e0dfc49a83830c3623a45258a5726fa49ec52c419d834e0a044c5419b803a37bc00e81810036211a0c0c01d19b6333c00e8181148a073c4518b08830300741ec895d0336064400e83d9033a34940fb838b039e223c0c08b0083ef28dc5008a3b06fe06020cec19b032206742b98737003a0f6401f840f29a2514c1ee81b9039e2be44ad8b02837315cc39b87bd147a165434d85b9264506760cd819127ca15cc3de94d10d42073c446419b8fe200720c8c01d07b2257400e862d1131060627f871e82fb03442e583c8803b0f2c00e41718aea4eca00ec95d003905be1708ad882bb10b42858c6c82b70f7c4a84085885a228200ec40f07d2056c042803f081e10649ea83e7003a07e40f9817d273205d466081910a3a057200ec17102de007401f840f07ce056c04283dd27aa10643f987d908b22b545578a5f15d62bb41618a9114e21a2c39d92af030a037c34b820d05c224c44998887120a0d9c36d82e909ce1dfc711814682e310640b7801d081e0f9c0ad93d50fe61f6403e857f0e4205c40f9875e82e301f428b810b0a3105be00e803f081e0f9c0ad810b010a4f5420c87f30fb203440b7817103f207cc14983a5068e1da43b387211ba60994a62817509321474324417188b22abc52f8aed058629c406f855e82df00fc068801d081e0f9c0ad83dd27aa10643f9807d0e4214c49e9803f138e08242de81cb07a613da00ec40f07ce056c1ee93d508321fcc0b7801d02e21efa00ec03f003a103c1f3815b010a4f540fc81f302ea05f6390875e82e31f643f985270b76042c0be93e70afe11a4246853f0aea) (ReplayFast.packedGroup 6 0x4b22ead42113a9160e27c8c7684a31c142c182511f6d0cb61968f311ff20c947ee432d865a3e2c1918f6a865b0c8419690da8b6b13f41e1458d92c604f46cb458384ae1c1227ed24501f2138610f83cc892f16a4a4283bc889f13ec27e8a18889b006c334441f843e0f1c9078c7c880b1c3429843c789f613cc63c43b3978213cc5df430787664b0a16ac5f71271061600481850343087c62a4185843e00240d0818500362d3a0d0c1b5001252920c2c21f00122eb208bc21f17c1016e11287cd00b503de4188ee3022e3bba057c03f080602bc0fa83f481df28e45a7837d16ad02be0689247007e181c07784bf0a0e181407b828b015e2eea07bc5070c0a100c2f6834c81df100c3c481a3009246f429b80f70bda03cc14c40c9a11241ec3649082815f00fc3e687c707ea07f4587403f815e00fc28380fb09262b842278561089a312427086ab034219fc58b84bc807f02bc1da80f9007e006c10f8c8105aa32443bd80c9290223ac0d183ff01de530c0e1882d0a6e2afc63485510d52012401d858d0c72536463b40af843e02bc01f801b19220614064948111d6442c06883c6830b1a3c34a8ae7190100fe01f868f15ce491c420403fa48e087c5b682d5015e087c0649481007e2d9c59f8307030a0ed45b184f3080a44942b8850b16bd061628380fb28da03440c244058b761dec27985d525a22382183c561031a2b8451c8b5716c615d41f0873b09e6084201fd48116ce172c2da877b0f3a28e459f84c5060e2384471803f230e45545b484050f8607b45ab83dd17ba2d3a183c5b50b36479c0b88b5f09e6472c5b142d5843e03240dcc4cf16d5061699483b48303185c49e40c98b8202be10f80c90ffa02bc024818500822fe42e787d903020efc004810b097e130c273848f098a2d9c5b18b5f15264eac6d24181815e03243fe8049030a01045fc818100360f442628abf192231dc640931b02c6111434a81f517e2258420f86f30c0506063fe80af019201240c2804117f21f640c084c516ce2db45b18b5f1b4a22bc47080df117a461c4ba920716ad06060c08b7d09e22dc20c0c4ff09e62dba064c0af00921772057c7fd01921ffc28585cf0bc217742f282d5037218ac2d3849508b212b405791650d5205d2064c1810bc2173c3ff80d10192130c25f8c4b0b4e125424b845913261ee49a3876907ca192418384ab027a527a064c5cf00121c6c3dc88b10536312c09d80c90a4711640de44c596ca006c6434185a37e1ffa0c0d1910ffa06040c281b8830346443ff87fd0302061462887190b96034426288f7112a46f2262c01503e64d9a0c2c517095e39b20c0d1910ffa1ffc38c947718a2172c28b862b0bc2148c00f8207033e054c262866b0b0505d60c281750d960602335c5ff092a0fe20d0c0c9034251ca267c01b191d12f62f09225003e133c02484bc8cd3072c5de4665991e006c334419d8e820fa43dc402d833a00b216ac2d5005918b6572802c8a97152c016417d82fa00b2102c205005915062a0802c886f10dc016461b959200b200bc0170059184e37a802c836706cc016460b998a00b2304d4290059181e602802c8207040c016460397fa00b22fccbcd005917b65c3802c8bcb512401645dd8e1200b22edc89100591706aa6802c8b6f540401645a5a67a00b22cad4570059164ea17802c8b23210c0164419883200b2206c40d005907d60fa802c83fb07f40164291852200b2146c28d00590a3e147802c81a7034c016428b851600b213fc27f00590a0e141802c8197032c01641f383e600b214bc297005907fe0ff802c84f709ec01640c7818e00b2066c0cd0059163e655892c81a30344016458b8fb25204aa289e88b13504400f4583881e15e625687728ad318fc335433f867e3ebc7d9830d1f61159e3d09108866b0cd49cd455f8d060e1a1bcc74304ef063c1bc41cd84ee07322a7c2770e1d153613b941a8a9709dc981417d84ee05f2102c2770409150613b94fe820b09dc082453f84ee1ada203c277080d022613b8088836709dc0d9453b84ee24ea29bc27711ad14ce13b8c328a4f09dc3c3410384ee040a291c2771885146613b887c89ef09dc62044d184ee229a267c277160912b613b91d6895709dc9ad40f184ee03c224dc2770e39123613b871488d309dca11445984ee49a2229c2770d3d10d613b8c96885f09dca44442b84ee478a17ec27705f9106613b921e831f09dc0c7441784ee1e8a207c2771b090fe613b927e85e709dc17943f784ee4d921fac27724790fc613b915a87db09dc33243eb84ee4b4a1f4c27724750f9e13b91b487cb09dc76a43e384ee47d21edc27723a10f6613b915c870f09dc305401f84ee007a1bdc19921890d561bd838918d50a7614e802c85df29741bd8387154d0076177801d06a90a06140802c87af115433643d384ee15742ab805f05e645a400f43d198ea31dc2788c80879b10ac638415b8462056a1e5cbe317e50f267e29063061241521e1c21f0a490ece8a6873f10010eaea4087fd0cb10c5e1d48d5d1c260c5c6ed43a98752217c6ba43a986120c8c6f843719c3235e41848df6869b4d148a3830316b10d2e1a58ef9062e3bca1a5c30906463bd21a2cdcb0f3e34c219fc33f207a0c2481c433f86460c5c81b433386660cfc84b831921cd0cfe1998325061642e2199cf971ec2)) (q (ReplayFast.packedGroup 6 0x1c2d585a90b4e166405a80db19ea33b41978253032e087c0f98a6a816b16a42d5806900660ce400483ba811b0a944be8121009e2f2c4354033816a375403481f3043e35340198ce71c26094c0cb8a6a806702d4725808d01b600046ea8e6b0c2e353401984551d3e349c4be8867114a109c24f8e5708fe1b2c73040b580d202d41a2821f001237142d485170b321ee46e78797191102d60468069001212f42d48599016a387410f81f30f7239143cb80bd041228741728bf4816b023403480090b56145c2ab81810c6a02d40d7813b037a033c29241af8a3a154c2a481af090902d628b89dd00d2145c10f81f30169060604680db000201040348009097a16a42cc821f03e602f43dc81e30a421e5c104833f1d3e341c4be886d0cee060424f86cb1a8211fc6a1433f8a3a32ec50e81211a0e0cfc695823d17e908260f185ab0a3a154c2ab8549035e121409d801d037a082206dc4bd01b502f604680690a2e147410f81f3017a06bc05a89dc835f020420c40bd843e16ac28b85530aae152424280b513ba04ec62240b585ca2fba03ac00900e902360348009097a16a428b85990f72087c05e81af08961534644808d0b52166400487b90a2e02d4644454d8a2e10843cb86350e0d112e67f8e270362351a05ec069097a00242d485990f72145c05e8707170a108467f80071b9d108621084a51c961e5c70e442199ee1e5c68140bd80d202f404680b500d102f668180b5800e0d12046cced0a4233e2034c069017a00ec2a98549280a120c046828b09c216ac2d3851d010204f405a801e835f353468181b11c61023605e94050b56087c2a98549090600ec2ab81af0a4a06f409e808c835f01a40fb85ab043e152405e9405007614742ab844b0532311205ec21f00d2115428d81af077e0a2c000852500ee264c1a6858b0ffa042c05e41af8a92154c24486250a36145c2cc854d0a4e01a428b84210abe2d3c54b8c5302c606bc676454da9561cc43b3865b0a99157e2af8d4d063a384a2afc31f065634da210c5170c6a289c2ad43ed8b5616a428d851d07720eec1fd830286830b8459f40bd9a0a3934737809d017901a61a0821f008212f42d485a70a36154c2a4857909121214a64862507da0974333828d05221a1c210813b018e01a2210d3790a2e146c398855f0b5216643dc85d30842145c7358d1f1232337a210c5170d9e39dc4918e350f2e10822e9c51b0ff21f3459983f1151e27fc0e385d48af3154c2a49405090604fc1e6455f8b5216643dc85171a6237146e79551068a37541958c5e897b087c079c5ab0b52169c2ab8599079a149428588cb037a03cc25e455b819e2af2293c04526d9146627d850313e513de7e38d5b013d13c610781a889d717fc2fb84f084b309646f4421589d6085427a8b7c89e315fc2bc44eb842a27e2034c5570aa61474034448d80363152149c21f05262d3a238c4eb249508de3f78236839b1d0c0e642878fd60a1a1a6c4030699106e3f6897084231f7c10841d183a2180a1c1c7e1070510160c5898c87bf13c439a402d932600b21eac6eb070d0f2e6c7852686af156c28c42d785ae0d5c2e941f9801a003c0fc43a981a604b21abc41b15810b36182847080d301a400f41e59e8640ec81e41319b2a36743cb8d86823b16a42d382cd03ca388207bc0570531035607b80d502620474740412d83ea0a7207bc0f702590d2e00d8b14867f0294030801e826304c441880d485632da464680d705610cbe6598cb50b650b3672d8e590b6504c64188130851f18e42af4085810a101424684f684df0dfc11acc6900362d5a107ca19003627c2094c30502520f2a06bcc8d00362da204fc0d71fae26cc70a83051fa6185404f834b051e17cc19f86d10d761b2c1978fd51fa232947e6820f1d2a00a411a887510e222948c6897d1e1604ec99a84d7093a1dda11ace950d763f543678fd90cf6094c099823505ce3c2c151897b1f95083e2ed847f173d027e05b809f052d037631180dc813f17cc06b8fd30d9e1b4435d86cb1fb20cbc7ea8fd1041e08ec1298fa1013e3a52107c68304063c2c137821f07520b341648fcb1f42014c1ab8d93041d0ea634182031e1609bc61f8b3f00360f52137c29f055e202c7e540d786460c24723861901ae0d2c13790390be6091c36786d10d761b2c9e590bd215a42ec1ef88510d06080c4398f1b18620a7c157880b214d09be137829681af391c184832301ae26cc70a821f0be6225c14783050d9e1aec1d590bd21761e243e694ad0779035e19183091366391c2f9828f067e091c308889707521b3c36886cb217a42b41ef87a70f5a329405590ab01ae00d498b81150bb604ec42b8eb91e3620640cc8e3e8c2326cc10f80d103520a3c4c98b59075517962f28323061237ca2f2cd77061a356a1a5c34b0bc9180e30186c50da244c2301d1230d7644922f6c5ed0c064174827830b1ea5180e301860706163d5435a8f508c0f416c35a905e8c07414435a904c8bdb17b435d86cb1f1e42c418590e08bdb437c2f6830b1f1a1b047ca45eda15e1b0485b449b8e7e126c200409388aa024a2f2ceeb061a3bb2294c3e3294d1286031853a88bb091c75943df86120c8c859412788ba1844250406792a20f7c0c685288027004c033853a82470feca8c411d824e047473d40f7824603da096cee3026a) (ReplayFast.packedGroup 6 0x18e4067849711e603fc2738b5900120a5c00c84190a824d445a282f680330064180914b18b20e1c02f914881ff068c004849716b2177c0c2829701fa054c0ab846f065903f60c284190a824d4499a8b390659033e2a5839d239d017e07d91630c0a0d32015cbc109f62ef2003c05f0056087c00387ff136e03ca003c7670012017c8de93af008a463c270800b00560a441459405043e0614292835d1cea001c1ca80ce800f061407e822d1e963ce40038e8a81fb06540f2855a81ab2da41c58a3880bf017c10f806393261ff202fc1f504ba00ac148828b0012501410f8107037a18e43e487cd061e1d9c3b5866700be018c06a830101fa135c0a0841309e103f6302851101fa0b6206ad4850bbe0fac181801502ae4b3a031c25d16ea149202fc5df00c6017c17f8b75080e0de411c83eb12be0524087405f82ae15842ab80090606017c29d81010c0a03fc16c405f8ac2035402f801f035236ac07e860480c700240c894850aca018c06ac14301aa13c20dec02b043e03ce4c981bc8057087c4c98801043e00240158045275e264c65c810705161d9c3b587650cce10bc37887fd081e0b0c2cf80f30f9a0ef2161c009085e4db4a5682c302ed09ce9a2852483ff2da41bf8b5683c7199c8c84197805e185c25288f8825709742b4402b8516087c4c9802b0ece1fec5ac852480570a441458009280a06140f183331102027433d94f110ce21ac436918d114a205c41186770056065c7458f711e96008c0958a0d017e3da424e84a304e63daa0cbc18506660a2c440867b0522078c04e8009280a07fc0cb830d141a3a247af8253025646f412e8f2d25fd065e4a08023025602fc24e84a3094a251c1398f848057061414588810522078c04e833300125014489802b05de07fc192830b1d7242ac129812b032e46f4039825d00a24052177c1850522078c01583330516220433d809d00125014177894120c2434409580bf093a128c139894685df02740049405030a0c6482490931d6a46f4095823104ba0fbc53641e383c61fda083c21f1786041a15fca09052d09fe5ab8b69104e2d7a083c21f030a188431280090bf609fc89d85f30bee0bbc3b587650cc6198418a8107057e0c8a18bc0bd1ae50afe18b85f30466407c15f891b29dd041e0c285f3062a0c5c0048d5f29da407c1918335020d0c8e5f88b15017a311a18ac3170412179404f94ed06123ab47d6427f84fe0c3e10f82ef93262002167c21f100109fe2fd86250c4209fc00481851c2a521418182cf0c461dac3b2918f030a38541ce8297001252144c9800f0032087c06885250ffa1744404853a859f18940c286211c2a055c10f89930ffa20042ef83070ed61d94330856518f606a2147d3dd0c6e08340e586e6841b2d5c1068b3e84ff37340c242398e8e06441c3855712ed04b6066812c805b00b40b5420986460c3427b41ff83fe0c94185905283ff3d5c1868f4883c7078c77a830b1df1078e19283191de506f61ca8306836302b40528296816302c48b541af85960b3c3ea4181914a1bba0b3c1670fca00b45b6416796ce00b60d79481192a060438d8c550e32321c0b385150de632442ec8d4917822afc0bb856f133a231c4688885102206c43c185f9187e451c634873b03060df489b929d07c2234c1b094b517ee0f34035844305d2082c202802d24b6007c20c812c8363264ca4041af9a92006c3c941ad93261ed20c0d4810fb205364c987b28263312c9084129957613b455c411d830a321c0f68abe81e7166c61740db86aa2fcc1bf8be6819f0bbc094818d10fd02f61a58bf08043440401090f4816b08e47ad406980d202d469a83271ab102d6188830f1a5101d6341829480d3377c6b083151a75016e4e4805b1396072c4ef405b93be006c4e4404d80ae007a019c21f09e10006000821f0a2e03cc9554007854208f45f040018b5616a425e80690012001c1a18337043e016c01980011b96554463f84a5016a33c2000c4bd00d200240038343066e016c019800103fe16ac28d859900ea02f412a825304760474098863f070e033c2f4804d04fe33a2067c33d19cd013631f82bf0bd20b4c02640bd80ea016c019806903e6087c00383370686002425e85ab0b522fb421080b5851a0eea03ac4bd00d200240038343066e07cc02d80330002087c03a828d121101d663f8bf504aa094c03a8cf91c86335423f814c80eb127c2528cfb19fa11fc6594001843e37e47008e130f2e01d4000828d19ea129463f405b8b5201a40038009068616643dc4033806600046e78069000e382c1a18e6b0aaa155c19b80b506ee01340f9821f0a2e016c73380bd1a2a09542b48e58817b00cc0008dcf00d2001c7058337016a01342aa855706ee0b140f9821f068615243b9865b29f617a468f8cdf0566094c5f0403380d2001c19b8032816b01a40038337001216ac2d483bb00d207fc0f9821f000e0cdc0228dcf1c1637ac05a8ead1b2902d628d851d0aa615242068cc71c461222019c5a90b5600244904007800e01a400484bd043e3714019800101b634c46e58dcf19e206c43f4403380d20024019833900eb16ac2d48920800f01a40198339001216ac2d483bb016a01a400380330c52036c67a807519da33fc034851b0aa615240f980bd09060a3c35d8d00817b087c23f8cfd04aa06b458a40b580d2)))) (q (q (q (ReplayFast.packedGroup 6 0x61c778404d806e02940264091a68a4fca017c02f016e01e60318296805f024408a80bf01b6027401d8009019e46f49a380b7280a001c061908b2256446436a802f224602ec09e88231e5221dc15282e704aa01e2061c09d000e19ec061817d094a0542061c007030a423c83981970e02048a048c0bf01b6027401d8009019e081c30691bd268e501400381850186422c89591332232040401781270176448c410881d114a024422a842901d61bfc4fd4091a55a02448188f29047e0442061c0bf01b6027400480cf237a00ec9a380b7000e061433d812f211e10ec839802f032e056c061412f825e00ca0a8c0070006208441288a50cee05b40be40bf843e02fc1e64101825e422a05fc0db0076002406782070c1a46f49a380b7043e50140038115017e10ec696817d027a12940d581011f3102fe04e821f000e05440be802f017e208441288a50cee109c0b6912b0cae0c5a0b6c007030a19ec3658a0d225d054605b8063000e054206dc009280a018c00380da82b720843808180819f0024a028063000e033c06dd045208e1b2c81a40cf84b6001c0679011001250148428631013a08c410f908b00be183c0b686c91e2e41f409e84d7266a144424e845508ee41cc2f88c3c819f08c40049405000e087c06782a101b61b2c36a9123025e0b9c43881111e5204f427840db85420274003912b0cf61872067c25b00125014003902f0d9640c203cc063000e0024831829721d2501436590e280c7264c003818505160e740de82d10012087c03c8397023a1cbc1e1852b074206fc8a38563037a002410f8079072e04743978517259209ec1ce828b000e061403180cf07920dc4a62815b01b653b45f082a9204106f610f8397023a27a20b2c6bd0da6059202fc05f225a44ac35d9084824700bc37791850175031615781b7174501e61cb811d0516048c00380c51d56264c03c411d800e552401640c5823a087c00380890246264c13d83970746031403c88650fa5031610f8007132609ec1cb80c500f255744a84123800e06141ce8658823b087c003802d072e552202fc9a921161ad4365908c805b0f34292802d00362db400381bd0f622dac3bd85bb0cfa03cc2ba85e1077e04745b085cb010a017c5af86f322e6479a08ec35f118a224a02fc525005a006c0038009037a1ec45b581a316da03cc2ba857f238e4da49b3805f23622cfc0918b570e760f841398211293e0e6c08e402d877e00240168b66837b059c0de8009077e14940858177000e2f0c0778f72837b08b40c241bb86822c520d4c27f16cd0656876832b1ee5064689e85a7234d033e00380cf0309061e78386cb1e0905f688c86cb222d05468458ef120e640d4017809d29e612942314143892a0302075c0070edd03a63ec9548816702cc4d6400581d20014075410f8e221c8c1c340bd817a1b4449340bda1f21b2c83340b9a0d64404360910480c301849fa40678d921b548354007843e14944c987fd1202019c4c987fd10021cfc00380b9031a061c05e91cd079a19cc00480f901da03ec302834d051616340878b14823b047407d8142823b08541c88518817b02e40dd855100ce001c5b384e709f613cc28184f101f60fd41e881f918f102e64c991ed0ff9019e4c987fd23da1f644c987fd080603cc00d80071002054463b935101be1cfc8e6868f030a058426785c9077e063433980bd00ce31f400e80b909f2286407c80fb187e32042868807205a0aa488740bd81be047446383cd117a03e407d8c3f07be3202033c9930ffa100c003880126a21cfc8e6818d0ce6061c2ab855100121e242e5936707a64dcc24d891d04d2019c05e415188064d442c083cd23da03b42ab856108b2021c244859312ca214a0a1c3d102fa0f1a087c4ab04cd041e75f91071d2d040e27d85828203002407fc525295a0adc291407581fe07cc03a40ff881603e49a84075801201d4a9285ef10ca0bec20740f39472006c55f40cf9fea42a2047c0bd0c6e006c10640899326018e003821f019e01e40c280630cb20e740478007030a196400482be80c7001c0c2821f019e01e4004862123720dc4047872f0a5a147c4cb93c725921ba4a558c0d25961f2c22a823101e6022403183cb08390226003818506e2023c10f80090d5603f445b81a901120f240e8850b197e2a0c0a78a07052d03f610f841c81e73f9c4d890d2819f023c10f8007001206142ef87891d563b5c06789e90cb21884606872f278e265c965872d08a614b4295853f0a524a1c30283992672111c215849909a61212067c00902a60e548d287d0811f087c0038185011e20f4058c99313d1027e10f8c94811f18840038009011e027c8dc408f800e023c04fc7af0b6d023e0c2800705a2087c4f4407f83c646f2031c0ab01620a5a003c993000d00660a89386800f0b3c4c98063013e055c00c86670eca1d9c003821f0ffa0e7404782970352106403f806504c5023e1ce8157001206340c58303019e2a7c14b92fb0832150404740cf81e60e541cf86ed0c12040c0f880fc813f018c10f839522861492031c0190ece001c10f81071326061432e83ab019e2d641e14019843e0064031405f830e0cc200cc7650ece001c10f81850bbe006407991cd284e1004663828f203e082404f83091f5900663b2876b0ece001c08387cd078610248d181a30012) (ReplayFast.packedGroup 6 0x8e01580270046098c003803500524414835813f005f1b1487d4023800e00ac11880231e4a00a48828027204a132442e919f005e09d48204035800e009c812802b04620102013c00700463c9401a8ec9004e41ac01491050566431410f8199151900d6003802b0052097c05c402b800e00a405c800720d600ac8128079000e00d4764906b0052441436290fb027e010614e802f03ed00d600380231e4a009c8358029220a0acc11e81168057001c01380231e4a41ac01491050566389c715863f1d0a01547648fed0492045a013c0070052441483580231e4a00ac7f68295053a1b1405c90fb027e087c7648249006a009c81282c521de06dc5cb94c325b20fc2013c00700563fb414e8029220a41ac36290fb027e3b24013811500cd00d6003802b1fda00a405c829d220a41ac36290fb194a43d430f813f1d9209240118f25009e045413180071fda009c10b90c5033201cc40a885103de266415e832123a63de2015c007004641ac014802b204a0b6c03c802f800e008c792906b0052441415984c9076221c41468c311df900ae015802f000e3bf40118f2520d600a488282b3022a1b1405c90fb04ba05e422a847f1d92090446e402f800e00a4882906b04621b1405c90fb02f211fc0448ec88057001c01480b9000e0104014910520d6389c715812b04ba189431f866d018e1604017876529de063c362846f21f500a60038e271c5600ac812803500520154095825d05922f240fb8041057600bc00385811c4e38ac3b38765039a53ba014c0072202001c01a802b204a41ac02881f7005204fc36a90fa8053001c01a802b204a01440fb804100463c9482080a120d60a9408a8e251c523b240a3804f04ae00a404e82d321de0fc40db80e3105220ac40b884d0da6087c5df8b97042e43145d9819906b20d6c03d81db03ba119422d85bd0a8d0276003906b006a00ac812805120823b240118147005207dc0208f25076a159c10f87cd21de0fc40624029800e095c0118f25009e02841528115098e142428380e7232a20a487a881700521182028c6450592459c47685e9282900d6003802b204a0a5414e821f01520b24066822520d6008c79280bf018a0144877402b800e41ac0118f25005602747f6829d01a21c0c01380351d924e8c87a409d800e008c792906b0556045404e8ec9028208f4146811920810276003802b0c4a008c7138e2b280a24941308351010212044db8145005e10643b3845702ae053c1a440978c420f52015c00700564402028c7cd0acd00ae003906b000e008c792815f076221c411f82ab2805008e003811520d600ac09e813b1d9207dc017802316fe080c4bd84d722ce18bc88090ef204a095c02882a90425008e003802b027a3b2409d8efd004607dc14e906b022a389c71591050172025c812806786f6019a04bc2c700a9019e11e8051055a0b02015c007043e43ec0588007005643ec017821f00ce4404311906b0d8a441431c8e271c5611ec23c8149013a036c25987ff10021f241fc809709a10276003802b21f600bc10f8067220211ec0a4906b0d8a441405d87ff0f8e200400380672202188c021938f0f72001c09c8ec9043e200c7bc8193013a0f0a05dc007043e41ac9d186671d9243140cc825314d500ae00380bb21f6019c880906b0d8a4414017821f1c4e036c3ff880123261f1c6b1802b01f603e41fa812d16f500ae1d9802b18524bf206dc00720d6199c4c090c5204a08ec19140bb800e43ec10f80b187a203ec1e1409d81f604a2046c0070113094c862407984764312031d49f078500be0038566805b001c14e402583ee001e0038025043e059a012c21f000e009411580e8804b02c4003400984a2041a003c0790522036c1e181b5043e138408a802f00c6001c004802d023a0224a87841d20c643a4761903f1df6433c33d8025011a02741518f2304f203e44358c3f1046006c05d4089843e00b408e807905220f0c2708115005e018c003818500120efc08580d521d23b0c044903e805b0f0c1fd80790522036c10f84e1022a00bc0318007001200b420e90e91d8640fc77d81ab01d500b61e1821f080600b203cc3c3043e001c0808079043e061407f80db0786087c088818480f3036c1e1821f030a01e4088c16101e501e6088821f030a035403c41118786087c003810081b70f0c10f800701b60406aa2802c81b7040400380db043e138408a802f00c6061406a90e91d8640fc03c8291011303ac77d40798786138400381b500c640fc874802f1d8602347918079011204ec8b0410181b6087c0c280ff81aa001c83140eb813a008c5ef94f2811b028404640db8786087c0318007030a00241df810b0f12543c06d80d704de3dcc07583dd0fa21d1489d8b5881d7061410f83c3000e00241df810b2a1e036c06b826f0806433a06dc3c3000e00241df95450215033e10f8d628187087c15840bf88b2498a01bcb810ce62e0a017c21f079a087c01780bf006e002409c80fe817f001c0c280bf05a2030c7f38f730062001c8749063017e3f9c031903f043e0e54867811d0546022446d90e310ce092c92c40c3817e001c0c280c31ffe0c847cc40c3800e061405f82d1043e030c7e28395023a02243658ffa8187001c0c283211eb202fc168821f072a047404486cb1f2502fe148802f805e001c0048079280a)) (q (ReplayFast.packedGroup 6 0x1bcc0a64161843e1992082c4ef23e1012e176804a820725440ad40d7843e08d203ac21f046a0e14079402b843e00ac03a820f02f2087ca9980d701e603a4174840300aa04d432981610d1e05b435380fb020a059490381c3029608d40bf81030e720e14a0f8d57121e245c442890506c20aa436e416d843e01540b0868f026a035c07980530bae05b20b0c21f026a035c07981a30f122e4c4838161046a03ec0b2841500a7087c0298b6282f3087c0dc407580ea05be10f80f280eb074c10f880c805713840158074815f07f40164075843e03a4201878900aa03cc0578b13248e059448080df01f6320437683df1182227c4b08bf100ea02b2057c21f0f1e255c3c7804f843e013c4008b8101f62eea015c16f043e100c3c783070d1e04d42dd801b00aa13fc8f388e1117a02bc9038b8100562002057c21f01be03ec60e8b628057087c02a813508061e3c18380af0b76479c4719155003600ac27e81ba8057087c51c8075169e07b45b2857f01d201d4a42873f009e09ec140862d0346128401540af8d1e15c4143814b01a202bc016416f843e083c0ec80f282db451c11a4169843e06ea0b3c69909de05bc21988ff0b0e22f426c4105843e100c0d1878925fa124c48085550a3a146c3ea810507d6135c21c4055843e059c02a84da82cf087c63b4165843e30fc00d8b3e80ab087c02a416188164a543eb415f88a2088c325415b843e0c8a03bc21f00ed05460ca831f076d052e10f8b61003631f20a3c21f18e504d610f813502cd04ee2268b60826f458c14b4135843e1f6465b413382ee02d205ec76f0eea1d041f34007800e02f2098c00707d901a60038068825f001c098412d800e0ea2095c007046d04a60038cac824f001c9084125800e0672091c007256d04860038794823b001c0e44119800e153a08bc0070409044600384368217001c30d4011800e0042084c0072145041e00388b08203001c47a40ff800e07ea075c007137503a600385ee81cf001c21a40e5800e4322071c0070d61036e003852e818b001c2d240bb800e519205ac007016902e60038dd08163001c6cd40ad800e2c3a052c007240102860038e20813b001c3dc409b800e1eda04cc00721f90246003906c811b001c7bb4089800e0ee203dc00720d101e600390c280e7001c8334061800e0eea02fc16500bd016e06b865300ab31dc00d8b5e80a7006c64040518b02196c590404f800e54d2026c007119d01065b4838d147100ee003803b1fba0c747f4403b800e0c9c1384039891a2d3a01ac47b27724e8caa186708063063c1ba402b880614da013c21f0ff1008610f80210069008e04d8053055621840af4021800e41ac01c8007004e441401d802309ae4cd4288849d08aa00847f68295053a00ac10185e7096e07840184021800e00ec8358027220a00842f38ec9051a1a32010c0070076008c01391050ace4cd40fb84b713864094052906b12f643bc82082a309ae127402080211d9202440264041800e00ec013910520d60d440998ec88077001c2f5906a807304947924031930643d2017c4550a2100ae003864513862dfc0eb4027800e009c87d86c520d5009e013821f000e3b2483581330069009e10f8007004e41ac0158261006100ae003802b00ae00bc0fb868f193602e2015c007005e009c83580230056409422080318d824402015c0071e4a41ac820802b0c6652ec42e919f04e900be0038027051a3bf4835868f00623c9408d802f04c202e2018c007004e00ec347802300ae02e4130887a805f00ac0118a028057001c8358027004600ac76490c504762164812402b800e02348354027800e3fb40158031005e009c7648057053a001c1188c9b049e4402013c007004d00be003829d052a41ac018802b0046389c715821f008200bc8128061007201347648133041d00e62f184d500c24d141d289ad24b612e459c402f800e00bc01c8ec8805f001c14e906b00623fb43ed8bdb005d00e60038041005641ac14e803921de06c414a80310046389c715824309aa26b425c93328073001c1ee80391d9201349a2899e8083001c14e8295006200ac7f6868f058e0b2c81290ef0082217442881df21ea329405c4041800e41ac31982a7218900e60998ee48063001c7f690c50062091c8354031800e00ac0208ec9218a014402b8fed004600e47bc803100ce013c02a81ef0c3e43d423d928e80ab001c0208ec90056026481280ad1fda3de4018805121f6008c4278855076220d4426836b21de0b2c9d6810900aa013414e4055800e06d47bc814b02d2006c0ee813720d5013e00385848073001c862805b2202013c4278295000e010476480390056014402b8099053240940a58153213e0d4c83581e710ba01548c482ea809f001c02d910100823b2401590c500a20ec40338099204a0a4c0038039218a00ac027833b213e08048354067800e0a52027c00700ae23ec027405b800e1afc87d4055800e07ac7f64051800e015c7f682bd06423de401c8153009f0a6402681d68083001c8358007043e43ec09a8035804613c2015c0071e4a41ac0158ec90242008c1bd805a805f001c2cb81df2202329487a402b800e41ac0178007005a0a54054906b1e4a3fb4011802b204a014c119856b10ba21440ef8ad321e900ae003802d0d1e039405c402988aa362a013c24d2189) (ReplayFast.packedGroup 6 0x7241a3818305d20d9c0e9820b006608cc131406b8296015400d8135007205ac1e081610f060db445591bf0a6a04748b740518296015400d919500a246fc0f9820106da00e2028c13502c20b340f981a0807f0f0c007806502f21cec1f08135181224bc02584e1007e0344016404ba2aa22d40bc801b09c2022c0e4804b02960574285858f0401012e93581cd0116199c09a849d0b8e13b494f84910886376421184a9094e02dc00e803d0059003e270829f00ca0f0c025802b003617840e48183001e304402881df03e20e04042801b039a1a6409a814b083e007436d88ff01d2221445e82e9238a150c1e7405187860a7c015808b0cce068c2018789213609aa007c3c30036072414f80650096073434c802b1156003c273850b02960144045866700d6376422191c5117e4554114899c80d7170c21192ab135e233445c84a9016e00b2028c3c3003607244558163039a1a6401585810bc20a7c02887c1044e4fc49cc8d4a80a30a7c1e1801b011e54cc00e85d11b2a0392007c3c30036072445581630b8601940c1829f0096073434c802b001e02340ef808f0702027c0358cc700a101ae2c09539090601ac2118192813f023c00d81c91156058c402805180a23ce2046c3c30056022ca9f80878ac247b2028ccc101d1003e00d81c91156058c02581cd00561604006800f010e023422180510cce24b424384230296107c4d7941723890146005802b00a208bc007801b039222ac0b181df011e0e0479c943b008a04dc144408d80160144117801b039a1604a9f82ed071e023c79e843103b1012e01585810e7e006c07d8509088e472c93584e30322166c0ef808f0f82047c02581c905da22ac1c081631e71022637986fb02c2173c1154065830a035c0e58194800f001c010403d807a01248ca8065011a324c12e865f25561c4431583870e4e1c641fb8119013e0a349c7846d014e15f400081eb0aca02ac16f82b9011102ae2d782f3034a1a1c178921d0f9203c407a83b4814f18ac1fb800103d602ac024821e813f4aac046919500ca324c315865f0e22152c012408d809218ac9c7809d029a4654032862b0efa0fa432d81a881071b4435c905e80cb4aac8ca857d009218ac9c7803d0222019408c8083035a168c3be808d03e6030c0ad809f0caa438c1119084811b4aac8ca857d000246f413582410c91020e8ca862b2556019408c8049271e15f4088803d19261c9c135821b0c8e191407e91ef013e4e82032c62b255601249c791950afa0444000803d024a324c39387a504d60194590810f011a45842be848b0ab202ac485808322f203f410b81750d02067c1e2811326ad0236012868302e9019601e8125192609ac3d292ab0e4e18ac024938f232a15f4088800108d608dc032813901fa086404681eb0ac902362ae818f031202ac04640658c8a043c0f586830d02218c01280a702aa019400f42378e4e15f408881a90f921d2c07e8139a1be181c35d86cb21c1049602492ab232a18ac9c7857d022202743be81a882231c640928772811b009414c809880c7177c3a48564807700ec0318f3106360232031c03b1ed500f601e8111047e031c09c823724be02040314237807a08da11fc23f0059044611f803d0221090e66e91c68483337429c423fa32a4aac315803d047e13840458081040e0ad420c423fa32a4aac01e862b27920094270808b040e0ad407b8144847b169c00084ba83b313cc27681d8828f01540a384f903b108ee0f68276832715bc41c922c82fb05f40c9423988162c4a004c26d02b6002412c870508ba3a6a031c063083108de08382358a460f0a119c02d01a24ef403380a9019a0852081c265020508c60d58010845b122402a418782de061a01fc02b007d08ae3be809c8447094c4a54141962606aa04cc141082600ca048c73f035501ce03986d10d720242039c0730d76026210fc4590785085605f83c28427527c2c4421183a213cc0df41fd888e01520ebc1fd03b2140c0eb41b985060a0417e416182c206e2020c21f0081016e10f805a841f087ca404039843e00e2106c21f04e5023e10f808e8413087c10640d5843e03520ffc21f03fd06be10f81ae840b087c5a74203843e0b5a100c21f098907f610f844e81df087c077407d843e01f20fdc21f187d07e610f8a9283ef087c20841f1843e2dda0f7c21f232507b610f957c83d7087caad41e7843e34720f2c21f1a91078e10f8d2083c3087c65c41df843e2fc20eec21f1345076e10f89a083b3087c63e41d7843e285a0e8c21f16c5073610f8c808393087c55f41bf843e2d9a0dec21f16ad06ee10f8a388373087c5b541b7843e25a20d8c21f12cd06ae10f87fc8353087c3ff419d843e2cfa0ccc21f15fd065e10f8bc0832b087c5d94193843e2f1a0c3c21f14a9061610f8c68817702ec893418183460f0a0bfc5810849000628b8001232105961b793c281e7087c0798385069e1d4400d81a911c2461c0bf817909fa30240b2417f843e03cc1c287390ae6239446c875d0c9a450447183cd0af6056c045817f00a60fcc2a8924c82ff087c1e6815b0efa1bcc8aa88b501e615cc00d817f16ca4a4c0c08b4f0a4206142ca8b60830b13cc25480b70c2506060ad808b22aa48b4211934d23d905fe2e6809c82fb087c9fb4179843e2db400d8c908277087c09d8c7c82db))) (q (q (ReplayFast.packedGroup 6 0x2c09587670bda0894357400b822a01cc0ad813105ba0814034828d237a04bc06183890caa173c9a380c10926050c006800b0d8e4a9c314802f03520f8c07d8081011a01e2034c02d05ba02d404585c103d61e9401785cf01a612c4034885a8117045404b807302b6081416e8131005e170409582e50ece02e40458657016102e613d80b8816b045405a4069822a08149b6806880e701cc2e040b5840a00bc05a407382660b74039802f0b9e00b409684b1022a07ac3d28205016a4db442d4133822a0b7438c8073040a00bc09940b983ee0ed405c4073822a081416e8131005e173c146862900e607d403b808101ea04dc09c8719011e130c963812f0b4212543b4876707ca09ac8b3821d0c9217b40a7801e8273045427382dd0de60814098828d00ee020407a8137022a030c3298577026a173c06a8757121e245c45e88b3023e111423384230986123c06f84cc826f045403b8135010207d416e862902620a34102802f280a03c409b80c301aa194c09c807921c607bc1068172826f0b742e78719011e130c96385af046903ee04c81af01f504062fe856480f701ec07581e9020101ee03d908306264132098c077025101e67b69095062201e2094c0d1004902be01c957e805f00bc03b80808143055c0c793be80e7173c2d38001098500be16e85cf005e16bc0948159277e069c1d783a700ce03049a382f3043208ea017c783005e12bc03981e311bd01ce16e8627011e0124085402f824e0b7437584e70b9e00bc28b87190e460e440f588df0a66123c057402f82ee0b742e780730e2e00bc2d394850986034c0538131078500be16e92fd005e03440508024824b09ec1da40a187861bac1d280ac812f03440164073822a081409382dd03d6030c952847d1456194c04b80731a8602841938d68815f045410280d501861bcc09a81a90ca61d5c48788bd023e1a94057411f822a0742057c115088a132c34c819c80e72d24016402180e60082055c0ab015d046e1428160822b04540f28186822b07540e981c7032e003c07281c7032e491400741138102043a06ec21916e9003e0fd800f037d00d606e8034815302a43cc410989260422088c0d1097d043e0688032821b033410940df81be0262084c1fd09bd00be08a802e81fb045428740fb822a043204ac115012900ce0a4803281f305140194081810200ca03ac0750065019603280328097012c01940d181a200ca07ac507006503c609e803281db04fc01940e581f200ca066c0fb0065031e0768032816f031c01940ab819a00ca053c3a50371029617081668047046c011409f8b7211c204ec599047900de7558036811f115421f408d88aa19c202ac48300a9022e2828054811311d402a4085885a0152040c50b00a901d6284805480d711ac02a40658116015202dc65b00a9014e330805480a311ec02a404f88e60152025c08100a900fe2be80548073112402a402b8b02015200bc591002d003e00783c2803b199c02a400fa28e003a00dc17902f9003e03283c30036003c061803f0056007401c86f3011214c4455403980360724061802b026a45044889155133a22ac75e853123a603a200ec3c3007200741e1803f0056003c032829f0096013c20193b6809f1a3c48188d911fe22f40a580c3003604d40e6841f0c0a4cbc8e280df0a7a48cc0ad816f0056022c48188d9026a399432681a3080603a43c4909b0c16117a025c01d11fe22f41e1814b007e00ac00d8221039a107c34c932f01be241a00ec3c3007e00ac00e868f0d32014c1108039078500761e1801d007300cc0e9816e803b0f0c01f800f007205bc20f801d121e22f41e1814b003607348e28545265e037c442803f00ca003c0618739070a012c1b2836307ba0ba458d80a503460422025c3c3007e00ac09a829f0416023c155808b0dba19341354039805603ec27193b703de2e0200ec3c3007e00ac032800f01861ce409a801d03ae107c07d91a709c616bc0b78e650af619340ad808b170249340f7926c803b0f0c01f800f0186006c09a806500720074028814c803b04d414f801d0db60b8c0278032807300fc00782cf0efa030c025865502b619341e1802b00ca006c09a829f0072016c36d82e30066022c30581c922821bcc08384032135016e1e1801b007e1df444a88ab001e030c32a815b03e60c14328864f0c9a052c01581dd03b604d403286890d9607248a086f30dee02742fa859b109e5134270808b0c16472c03391671f8100e6167877d0186006c09a80390a2622ac2e6809d00a31bcc8a0816e80970f0c00780c3026a0194732816e807f019400780c30e720f0c00d813502f206a46048697126224cc46c8905007e012c02a814700b615dca38875502da0072025c3c3026a01940bc8c091262221c46c800f01860e0c0ad83e101861ce400d8135039201d40c18369228239941b0820b0c9a012c01c831302d5012e270808b0c1500fe09a8065078605e4604893111b224bc8aa800f0186006c01f81c922821bcc2988201135e138421185dc807f04d403283c302f2302449888d9001e030c39c805500ea47aa007c3c3003604d4032800f02f230244988887007e077c89b816e807f04d403283c3001e05e46048931110e24bc8aa83e10e76012c01f8051029601540bc801b00d60214100917b122a16fa042c73b0e42) (ReplayFast.packedGroup 6 0x1e00980490c5605fc00191bd0e7e00043b9928900fe172c03b936901a2473c00340138066000c00b82ce8003000c00b81610526139c013807d0002030c031942b00c100060008003237a008c024862b02fe00740198767078617843b0807704d6004c01784590a7619240868244805f02dc0638098803b0f0c024862b02fe00cc0018017237a00042f081ab0f121cfc3b99289003a12d4257885b009218ac21e91c9011d009e024862b0006005c01982cf02fe008c8de80010786063401385e1005e159421e806a8063039c14080a707fa00c2013c7430e96009a017c18d0bc201dc04080f5059e06ac0f6817f12da037408040238066000c00b80490002008c9e484b7096a12bc01283c300ee03c40d580a307e1008e3158003237a096c1308135002e0584024802f00ee019421e80d1078606d48a3807d1dee406486a90590046018c78f93b5019a238408f88bd0d823072017c003237a01dc0178064806704d400191bd009218ac0008077007a0344019826100ca023c01f804b21ba438c36a906280970a4c03e808b02fe48d201fc5cb01e200941e181e3017e02cc1f84033800601dc01e80d1026a005c0b08033010203d4012827b00c6047c01085bb0d32037c082403d800601dc00b8161009218ac211843d007a0584031924f027500f609a84e700ea011c031813b023e15d49d9868b1bba027a01cc73d0a9500be27f8062800f001c2608495070d005e017803c8007000c955862b009210f401f800103e6056c1e18077008e079c00b80d7070200e404e93f10106401201cc3ff236203949a2818b0365005e1fd8016806b4a9c19c925a800701dc00181e7000200d425a84af030216ca01ac10f01a2012401a8039004a03dc17c804181d20f0a01cc1e70006034407c8049000212d40789223042900d600181e70092000402085cb244600d40788214806b07cc06881e7006a000402480030082172c01c80f52406124c02e82f280830344024862b011e4ee40408039021203341e14039804a04940ba4003800600e40208051022501063c18789007206ac09a8003010218ac1ec81f303361904089804b01b204d40ad80c306e616d40104039800602143c587830f1207cc3158135035600e40278c5104621cac02c40398f061e240d580410c560f640018039010a1e2c2d681f3082e016c26e9243026a058405d850309ea0732027c7830f1206ac09a81f300ae056c06182e52455010600180850c560f643c187890f1a07cc0278089026a08c40d5804100ae01660ad8161018619549e840578b6216741ab8774808302f4417400380ae07cc3158049011e0f643c18789000618ec046872103563b12001c1f30f061e24107815b0cae01641ec81ab03e6056c24e83051dba42d4037806d00e203447828003104220cc0398f93254e438c275804080b31e0c3c48339066e0bd4a3b820303560234871405783e616c4315804902b600043c483d90cae079c04a827b075a020c049805900ae0714650807920e102560f980950251010608a8040813b0454104408b822a0352041c11502d101f608a80ee80f3045403e4073822a536a001c1150005018e08a81be80c304540de404d822a2d92023c115037500ee08a81b6805304540d84021822a067200cc115033100360a082ce800f045401781610c0217dc0068733259215fc3a080190cba52ac0ba812d0d1e190c00384bf004a0e4c042828104f6074429d819d0332038409a81bf0b760412003c115005e034400c800d259219740ba86430c8a001c102916102060c74039850100423e247c386cb1e9d008600c802f001a4b2432e81750c8601cc1468029053630a45048060801b0454010829b185212fc006820501a6001c026828d00c2458418f831d00763e42010c047001b18e431e925d0c0200642ff840f005e00840068115040a058406181ff063e1f9ca1381f9004e44d2023c175022a081401781610bee011c00c81f50106190403c8643013a0b3c0d5807300c6023c2e5824280f31db409a80790185020e0b08c51018604d416780798dfa02ec89786c92265013608a802f02c20814033802d000e034413d806900f20322023c115040a013408a8205008e03ac01dc15302e5006601d85f701a2034c103815b05ca019c00c86390c8a254203cc79706523efa00cc115003205d402d863d0a02497413d819d28d2074200cc115005e058410292c901861bf400c907a80e700bc0158055010a0b5201dc03b097d01a608a82e3033900ee8de802c805f01dc005400da1ae020c0064019822a140c0df400da1b24162005c00b01a2003400c8115040a00b4a0280d522c10066005810e801b002c00680190a6a0b7438b802f00ee0194089402f80ee0444096808e8033173c01780e2801b0454102800b0256173c006801901b612fc924886902f646f4023801f00ce054c05c40198b9e038c08a800d01a64db401d82050256173c38c87a5282609f400c8067240602e201dc14d005f1c640bb400d822a081400581350a6a0034093814d0f0223dc14d871728260f9406580d302fe12b416880a1011e02ba006c115040a002c2e7800d097e49248de821100750036005800d282646f414d8120801b0454102800b0256019c026876702ea0894081400b822a00bc09882dd040a01cc0ad8069051a4a9c36391bd025e)) (q (ReplayFast.packedGroup 5 0x1f3400a804d0ada0a4c234814c802b047408c40098026000c00d873f00221a8c34e868f001a0f0c272806309f604d402385752702239c48280152426058437182870c9a020c43281f5038615440c5800907ce254c08b40158006100c00d4011801a0f0c0018907003500361e180770199002e1e18003010e006a001c0470006004c09a806309f615d49c088e1230e002c0108011266e235408f400b80c62c6400640098ee602443b7400580c6033c061801900121e3c1678077007600a401085c509f6222c47288d911c6456447091870ae603945c092070036002c4e086911e4620a40024009818613ec3c782cf0b8a1a2c44588e7120a005c00a80190d1e0a7c5c18008802b00540ad86d9138a106c326801b00ca006401b826a802f13ec2e2888b11ce241414f80691b3e0064004868f1705005617086550dbd000600080fc8027000409d40118ef6046a007d147003100368a380608007000c031400b808e0e14030400180ee004400980f50102003400585cf01a20004625809b09864b1c09184950e4a1c6c38984690352003c01681f30039003e3a48b33015600b40af801f03e6005a006c01502c2004c09a80f5010200341da81f70356423408f800f0b76006c01081050ef60abc0b2400d812e004c07a8081001a00760ad8135023e018c0528020801b07cc008801301ea1e240688025001a18141e18403015900363c4805f001a0e9402040118022005606880c480230054009800101a2312c09a80f5010200b40128c2b002207cc041808d004e1d9c0908349074a0032008c01301ea03440128c2b005a189400a80011896193409a808100160a4c00e89590022020c1eb86012922008c013d2b3004d008e00683a500f500460168293004a30ac312865d002206ac0068767074a473c2a54011826a4acc008815103ee526407f90ea803b05841498625026a030c167802f01190056009800101a2312c09a80f5010200740b080970c4a01140128c2b00460a4c9d7801501860b3c017ce9d0dfa3b5c41f81f72269005602293af0a4e004c07a80810cba00bc3b5876503c205cc00a814f020100be02293af0cba189401c81768047004c07a80d10002312c00e8097004a30ac3128135010207cc04183d70c76008c3e7802783ee4232011c1ab239a0f0a00ec01300020344091800b068600b200bc0350785004e0688013097d001e0108699023d000e0e780188003000c000810b000d000e0008013194a000a009c0010059002601086970035001e0168067008602a2001c0ed001100060008003002e06ac0194001809218ac00980010066000c8de873f000e1d9c018807d22c1) (q (ReplayFast.packedGroup 3 0x4d403184fb001600240068161000600040b880468007004c00680090006006c09a8161000a1cfc08f806309d21a3c20080068003004c345811f00c6238c45a809f0846239c4828003003604d4002802b00220154116800101e22402008c0130006006c326805b00a61b8c1ed868f0472001a006c01300c204d403183c3001a030c27d85b901e6222a006c0032a66006a004c01300c204d4001801b00221a7435180090186018c2b9800502c213ec2dc888b11ca236400b8015001a0f0c08381c0802f1bcc23492c5052500560098063026a13ec2dc80090186222c47288d90006006c00281610efa018400886a30d3a) (ReplayFast.packedGroup 0 0x1019e003a000c0130786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29530 : (runProg 6 (evenMask 217) (s29530,get4 s29530 0) p29530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h56 h76 h78 h81 h88 h92 h93 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3316 u112 112) u120 120),Z7488,(R u1 Z3 1)⟩,⟨(R Z930 u81 81),(R Z4779 u112 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1613 93),(R Z5411 u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2512 113),(R Z6542 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3560,(R Z7679 u88 88),Z174⟩,⟨(R u93 Z1076 93),(R (R Z4959 u22 22) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1883,(R (R Z5769 u32 32) u112 112),Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z6736 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3827,(R Z7787 u118 118),Z341⟩,⟨(R u93 Z1299 93),(R Z5064 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2068 56),Z6090,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,Z7021,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z519 43),(R Z4236 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,(R (R Z5178 u78 78) u112 112),Z1421,Z1421⟩,⟨(R u107 Z2276 107),Z6358,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3139 109),Z7269,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z7530 u92 92),Z35⟩,⟨Z980,Z4876,Z980,Z980⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5483 u22 22) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6582,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,Z7702,(R u1 Z206 1)⟩,⟨Z1149,(R (R Z4986 u76 76) u112 112),Z1149,Z1149⟩,⟨Z1956,(R Z5823 u112 112),Z1956,Z1956⟩,⟨Z2829,Z6797,Z2829,Z2829⟩⟩,⟨⟨Z359,Z3874,(R Z7837 u118 118),Z359⟩,⟨Z1321,(R Z5086 u78 78),Z1321,Z1321⟩,⟨Z2175,(R Z6156 u118 118),Z2175,Z2175⟩,⟨Z2988,(R Z7134 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4569 u32 32) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1500 93),Z5223,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2319 109),Z6400,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3182,Z7400,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R Z7601 u118 118),(R u65 Z67 65)⟩,⟨Z997,(R (R Z4915 u76 76) u78 78),Z997,Z997⟩,⟨Z1782,(R Z5548 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3683,(R Z7735 u92 92),(R Z271 u22 22)⟩,⟨Z1168,(R (R Z5018 u32 32) u76 76),Z1168,Z1168⟩,⟨(R Z1993 u118 118),Z5976,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u56 Z2847 56),(R Z6846 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4052 u76 76) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1352,(R Z5107 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2214 43),Z6210,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3033 107),Z7216,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4700 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1538,(R (R Z5272 u32 32) u112 112),Z1538,Z1538⟩,⟨(R u45 Z2335 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3234,(R Z7431 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R (R Z7650 u88 88) u92 92),(R u65 Z126 65)⟩,⟨Z1031,(R Z4934 u76 76),Z1031,Z1031⟩,⟨Z1853,(R Z5644 u112 112),Z1853,Z1853⟩,⟨Z2668,Z6682,Z2668,Z2668⟩⟩,⟨⟨Z320,Z3758,(R Z7760 u92 92),Z320⟩,⟨(R u56 Z1208 56),(R (R Z5042 u76 76) u112 112),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2046,(R Z6016 u118 118),Z2046,Z2046⟩,⟨Z2893,Z6892,Z2893,Z2893⟩⟩,⟨⟨Z471,(R Z4136 u78 78),Z471,Z471⟩,⟨Z1383,(R (R Z5149 u32 32) u78 78),Z1383,Z1383⟩,⟨(R u107 Z2239 107),Z6314,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3079,(R Z7244 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1590,(R Z5330 u32 32),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6502,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3269 56),(R (R Z7449 u92 92) u118 118),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,(R Z7506 u88 88),(R u1 Z18 1)⟩,⟨(R Z934 u81 81),(R Z4801 u22 22),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1617,(R Z5418 u22 22),Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R Z6552 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3579,(R (R Z7683 u88 88) u118 118),Z183⟩,⟨(R Z1091 u81 81),(R (R Z4965 u22 22) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1887,(R Z5777 u32 32),Z1887,Z1887⟩,⟨(R u56 Z2737 56),Z6753,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z347,Z3845,(R Z7793 u118 118),Z347⟩,⟨Z1309,(R Z5070 u78 78),Z1309,Z1309⟩,⟨Z2082,Z6110,Z2082,Z2082⟩,⟨Z2972,Z7035,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z554 107),(R Z4364 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1428,(R (R Z5184 u78 78) u112 112),Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z6368,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7279 u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7538,(R u1 Z39 1)⟩,⟨(R Z984 u81 81),Z4891,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,(R (R Z5501 u22 22) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6587 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7711,(R u65 Z226 65)⟩,⟨Z1153,(R Z4994 u76 76),Z1153,Z1153⟩,⟨Z1965,(R Z5855 u112 112),Z1965,Z1965⟩,⟨(R Z2834 u120 120),(R Z6808 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z364 16),Z3879,(R Z7843 u118 118),(R u16 Z364 16)⟩,⟨Z1325,(R (R Z5090 u22 22) u78 78),Z1325,Z1325⟩,⟨Z2179,Z6174,Z2179,Z2179⟩,⟨Z2992,(R Z7169 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z674 16),(R Z4588 u32 32),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1505 93),Z5233,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2323 109),(R Z6410 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,Z7406,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R (R Z7633 u88 88) u92 92),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z4920 u76 76) u78 78),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5572 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z6642,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z3708,(R Z7739 u92 92),Z277⟩,⟨Z1187,(R Z5023 u76 76),Z1187,Z1187⟩,⟨Z2012,Z5986,Z2012,Z2012⟩,⟨(R u56 Z2852 56),(R Z6852 u118 118),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4076 u76 76),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1356 u92 92),(R Z5113 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6220 u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),(R Z7227 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4733 u76 76) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1546 93),(R Z5280 u112 112),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2339 45),(R Z6464 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3242,Z7435,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,Z3522,(R Z7655 u88 88),Z139⟩,⟨(R Z1039 u92 92),(R Z4939 u76 76),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1862,(R (R Z5667 u32 32) u112 112),Z1862,Z1862⟩,⟨(R Z2675 u120 120),(R Z6692 u118 118),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z324,Z3762,(R (R Z7765 u92 92) u118 118),Z324⟩,⟨Z1254,(R (R Z5048 u76 76) u112 112),Z1254,Z1254⟩,⟨Z2050,Z6024,Z2050,Z2050⟩,⟨(R u113 Z2924 113),Z6915,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z480,(R (R Z4151 u32 32) u78 78),Z480,Z480⟩,⟨Z1397,(R (R Z5154 u32 32) u78 78),Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z6330,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3090,(R Z7250 u92 92),Z3090,Z3090⟩⟩,⟨⟨(R Z904 u22 22),(R Z4752 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1600 93),Z5355,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2492 49),Z6516,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3276,Z7455,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R Z7511 u88 88),(R u65 Z23 65)⟩,⟨Z958,(R Z4833 u112 112),Z958,Z958⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5428 u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2525 49),(R Z6560 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3585,(R Z7688 u92 92),Z190⟩,⟨Z1138,(R (R Z4974 u76 76) u112 112),Z1138,Z1138⟩,⟨(R u45 Z1892 45),(R (R Z5782 u32 32) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2789 56),Z6779,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z351,Z3859,Z7805,Z351⟩,⟨Z1313,(R Z5074 u78 78),Z1313,Z1313⟩,⟨(R (R Z2100 u112 112) u120 120),Z6126,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2978,Z7098,Z2978,Z2978⟩⟩,⟨⟨(R Z559 u76 76),(R Z4404 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1435 u32 32),(R Z5192 u78 78),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2310 45),Z6382,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3163,Z7285,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R Z7563 u118 118),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z4906 u22 22) u76 76) u78 78),Z989,Z989⟩,⟨Z1770,Z5509,Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z6594,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,Z7724,(R u65 Z237 65)⟩,⟨Z1157,(R Z4999 u76 76),Z1157,Z1157⟩,⟨Z1973,(R Z5906 u88 88),Z1973,Z1973⟩,⟨(R Z2838 u120 120),(R Z6823 u88 88),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z369,Z3883,(R Z7850 u118 118),Z369⟩,⟨Z1338,(R (R Z5095 u22 22) u78 78),Z1338,Z1338⟩,⟨Z2202,(R Z6186 u88 88),Z2202,Z2202⟩,⟨Z2996,Z7196,Z2996,Z2996⟩⟩,⟨⟨Z688,(R Z4604 u112 112),Z688,Z688⟩,⟨(R u93 Z1510 93),(R Z5242 u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2327 109),Z6422,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3205 u118 118),(R Z7413 u92 92),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R Z7640 u88 88),(R u1 Z91 1)⟩,⟨Z1005,(R Z4924 u76 76),Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R Z5593 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2639 56),(R Z6658 u118 118),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z289,Z3715,(R Z7752 u92 92),Z289⟩,⟨Z1191,(R Z5029 u76 76),Z1191,Z1191⟩,⟨Z2021,Z5996,Z2021,Z2021⟩,⟨(R u56 Z2856 56),Z6863,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4096 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5121 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2230 107),Z6294,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3052,(R Z7233 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z786 16),(R Z4738 u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1552 93),(R Z5305 u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6480 u88 88) u118 118),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3260,Z7439,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3545,(R Z7662 u88 88),Z161⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R Z4947 u76 76) u112 112),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1873,(R Z5701 u112 112),Z1873,Z1873⟩,⟨(R Z2679 u120 120),Z6702,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z330,Z3774,Z7773,Z330⟩,⟨(R Z1279 u29 29),(R Z5055 u76 76),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u56 Z2055 56),(R Z6054 u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R Z6981 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z505,(R (R Z4172 u78 78) u112 112),Z505,Z505⟩,⟨(R Z1407 u92 92),(R (R Z5160 u78 78) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),Z6338,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3101 u92 92),(R Z7255 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4758 u32 32) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1604,(R (R Z5377 u32 32) u112 112),Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6526,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3294,Z7459,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7525 u92 92),(R u65 Z28 65)⟩,⟨Z970,(R (R Z4863 u32 32) u112 112),Z970,Z970⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z5449 u22 22) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R Z6568 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3603,(R Z7694 u92 92),Z194⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z4982 u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R u109 Z1931 109),Z5789,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2797 56),Z6784,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z355 16),Z3863,(R Z7829 u118 118),(R u16 Z355 16)⟩,⟨Z1317,(R Z5080 u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6138,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2984,Z7125,Z2984,Z2984⟩⟩,⟨⟨(R u16 Z582 16),Z4464,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),(R Z5203 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6390,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3178,(R Z7289 u118 118),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,Z7586,(R u65 Z63 65)⟩,⟨Z993,(R (R (R Z4911 u32 32) u76 76) u78 78),Z993,Z993⟩,⟨Z1776,(R Z5527 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2602 113),Z6600,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3675,(R Z7728 u118 118),Z262⟩,⟨Z1164,(R (R Z5013 u32 32) u76 76),Z1164,Z1164⟩,⟨Z1984,Z5960,Z1984,Z1984⟩,⟨(R u56 Z2843 56),Z6837,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z380,(R Z3976 u76 76),Z380,Z380⟩,⟨Z1342,(R (R Z5100 u22 22) u78 78),Z1342,Z1342⟩,⟨Z2206,(R Z6196 u92 92),Z2206,Z2206⟩,⟨(R u43 Z3009 43),(R Z7205 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,Z4648,Z750,Z750⟩,⟨(R u93 Z1516 93),Z5257,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2331 45),Z6442,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u118 118),(R Z7425 u88 88),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R (R Z7646 u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z1009,(R Z4929 u76 76),Z1009,Z1009⟩,⟨Z1841,(R Z5627 u112 112),Z1841,Z1841⟩,⟨Z2652,(R Z6674 u118 118),Z2652,Z2652⟩⟩,⟨⟨(R Z297 u78 78),Z3733,(R Z7756 u92 92),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),(R Z5036 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R u56 Z2861 56),Z6872,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4116 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5132 u78 78),Z1366,Z1366⟩,⟨(R u107 Z2235 107),Z6306,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3075,(R Z7237 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z795 16),(R Z4743 u76 76),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1560,Z5312,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6492 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3264,Z7443,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z165,Z3553,(R Z7675 u88 88),Z165⟩,⟨(R Z1068 u29 29),(R (R Z4954 u22 22) u76 76),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1877,(R Z5761 u32 32),Z1877,Z1877⟩,⟨(R u49 Z2686 49),Z6713,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z334,Z3816,Z7782,Z334⟩,⟨(R u93 Z1286 93),(R Z5059 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2061 56),Z6074,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2957,(R Z6999 u92 92),Z2957,Z2957⟩⟩,⟨⟨(R Z509 u76 76),Z4200,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1411 u92 92),(R Z5171 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),Z6348,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R Z7261 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z923,(R (R Z4763 u78 78) u112 112),Z923,Z923⟩,⟨(R u93 Z1609 93),Z5391,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2507 113),(R Z6534 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3312 u120 120),Z7477,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z7492,(R u1 Z4 1)⟩,⟨(R Z931 u81 81),(R Z4789 u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1614 93),Z5415,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2513 113),(R Z6546 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z177,Z3564,(R Z7680 u88 88),Z177⟩,⟨(R u93 Z1077 93),(R (R Z4960 u22 22) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1884,(R Z5772 u32 32),Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z6739,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3828,Z7790,Z343⟩,⟨(R Z1304 u81 81),(R Z5065 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2069 56),Z6094,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2968,Z7026,Z2968,Z2968⟩⟩,⟨⟨(R u43 Z522 43),Z4248,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1422,(R Z5180 u78 78),Z1422,Z1422⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6362 u92 92),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7270,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z7534,(R u1 Z36 1)⟩,⟨Z981,(R Z4878 u112 112),Z981,Z981⟩,⟨Z1731,(R (R Z5494 u22 22) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,Z7703,(R u1 Z207 1)⟩,⟨Z1150,(R Z4988 u76 76),Z1150,Z1150⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨Z2830,Z6800,Z2830,Z2830⟩⟩,⟨⟨Z360,Z3875,(R Z7839 u118 118),Z360⟩,⟨Z1322,(R Z5087 u78 78),Z1322,Z1322⟩,⟨Z2176,Z6158,Z2176,Z2176⟩,⟨Z2989,(R Z7136 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4571 u32 32) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1501 93),(R Z5225 u32 32),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2320 109),(R Z6402 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3184,(R Z7401 u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7604,(R u65 Z68 65)⟩,⟨Z998,(R (R (R Z4916 u76 76) u78 78) u112 112),Z998,Z998⟩,⟨Z1784,(R Z5549 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z6634,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3684,(R Z7736 u92 92),(R Z272 u22 22)⟩,⟨Z1173,(R (R Z5019 u32 32) u76 76),Z1173,Z1173⟩,⟨(R Z1994 u118 118),Z5978,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u56 Z2849 56),(R Z6847 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4056 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R Z5108 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2222 43),Z6214,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3035 107),(R Z7217 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4704 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R Z5274 u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2336 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3235,(R Z7432 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R (R Z7651 u88 88) u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4935 u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1856,(R Z5645 u112 112),Z1856,Z1856⟩,⟨Z2669,Z6684,Z2669,Z2669⟩⟩,⟨⟨Z321,Z3759,(R Z7762 u92 92),Z321⟩,⟨(R u56 Z1211 56),(R Z5044 u76 76),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨(R u49 Z2902 49),Z6895,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R Z4140 u78 78),Z472,Z472⟩,⟨Z1384,(R (R Z5150 u32 32) u78 78),Z1384,Z1384⟩,⟨(R u107 Z2240 107),Z6316,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3080,Z7246,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,(R Z5342 u32 32),Z1591,Z1591⟩,⟨Z2456,Z6506,Z2456,Z2456⟩,⟨Z3270,(R Z7450 u92 92),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R Z7507 u88 88),(R u65 Z19 65)⟩,⟨Z936,(R (R Z4803 u22 22) u32 32),Z936,Z936⟩,⟨Z1618,(R Z5419 u22 22),Z1618,Z1618⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z6554 u92 92) u118 118),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z186,Z3581,(R (R Z7684 u88 88) u118 118),Z186⟩,⟨Z1126,(R Z4966 u76 76),Z1126,Z1126⟩,⟨Z1888,(R Z5778 u32 32),Z1888,Z1888⟩,⟨(R u56 Z2748 56),(R Z6754 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z348,Z3847,Z7795,Z348⟩,⟨Z1310,(R Z5071 u78 78),Z1310,Z1310⟩,⟨Z2088,Z6116,Z2088,Z2088⟩,⟨Z2973,Z7071,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z556 107),Z4372,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1429,(R (R Z5185 u78 78) u112 112),Z1429,Z1429⟩,⟨(R u45 Z2301 45),Z6372,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7281,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3386,Z7552,(R u1 Z40 1)⟩,⟨(R Z985 u81 81),Z4901,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,(R (R Z5502 u22 22) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z6588 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,Z7716,(R u65 Z227 65)⟩,⟨Z1154,(R Z4995 u76 76),Z1154,Z1154⟩,⟨Z1967,(R Z5856 u112 112),Z1967,Z1967⟩,⟨(R Z2835 u120 120),Z6812,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z365,Z3880,(R Z7845 u118 118),Z365⟩,⟨Z1326,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1326,Z1326⟩,⟨Z2197,Z6178,Z2197,Z2197⟩,⟨Z2993,Z7191,Z2993,Z2993⟩⟩,⟨⟨(R u16 Z682 16),Z4592,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1506 93),Z5234,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),(R Z6412 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3197,Z7408,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z87,Z3467,(R Z7634 u88 88),Z87⟩,⟨Z1002,(R Z4921 u76 76),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z5579 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6646,Z2626,Z2626⟩⟩,⟨⟨Z283,Z3710,(R Z7740 u92 92),Z283⟩,⟨Z1188,(R (R Z5024 u76 76) u112 112),Z1188,Z1188⟩,⟨Z2017,(R Z5990 u92 92),Z2017,Z2017⟩,⟨(R u56 Z2853 56),Z6853,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z406,(R (R Z4084 u32 32) u76 76),Z406,Z406⟩,⟨(R Z1357 u92 92),(R Z5114 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2227 107),Z6222,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),(R (R Z7228 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4734 u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1547 93),(R Z5293 u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2360 109),(R Z6466 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3244,Z7436,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R (R Z7656 u88 88) u118 118),Z141⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4942 u32 32) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1864,(R Z5669 u32 32),Z1864,Z1864⟩,⟨(R Z2676 u120 120),(R Z6694 u118 118),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z325,Z3763,(R Z7767 u92 92),Z325⟩,⟨(R Z1275 u29 29),(R (R Z5049 u76 76) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2051,Z6028,Z2051,Z2051⟩,⟨(R u113 Z2928 113),Z6935,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R (R Z4152 u32 32) u78 78),Z483,Z483⟩,⟨Z1399,(R (R Z5155 u32 32) u78 78),Z1399,Z1399⟩,⟨(R u43 Z2244 43),Z6332,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3095,(R Z7251 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4753 u22 22) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1601 93),Z5357,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2495 49),(R Z6518 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u56 Z3278 56),Z7456,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7512 u92 92),(R u65 Z24 65)⟩,⟨Z959,Z4835,Z959,Z959⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5433 u22 22) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),(R Z6562 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3598,(R Z7690 u92 92),(R Z191 u76 76)⟩,⟨(R Z1142 u88 88),(R Z4977 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1918 109),(R Z5786 u32 32),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2792 56),(R Z6781 u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z352,Z3860,Z7816,Z352⟩,⟨Z1314,(R Z5076 u78 78),Z1314,Z1314⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6130 u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2979,(R Z7109 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z576 16),Z4420,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1436 u32 32),Z5194,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 Z2311 45),Z6384,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3167,Z7286,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,(R Z7569 u88 88),(R u1 Z44 1)⟩,⟨Z990,(R (R Z4907 u76 76) u78 78),Z990,Z990⟩,⟨Z1772,(R Z5511 u32 32),Z1772,Z1772⟩,⟨(R u49 Z2588 49),Z6597,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,Z7725,(R u65 Z239 65)⟩,⟨Z1158,(R Z5000 u76 76),Z1158,Z1158⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨Z2839,(R Z6824 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z370 16),Z3884,(R Z7851 u118 118),(R u16 Z370 16)⟩,⟨Z1339,(R (R Z5096 u22 22) u78 78),Z1339,Z1339⟩,⟨Z2203,(R Z6188 u88 88),Z2203,Z2203⟩,⟨Z2997,Z7200,Z2997,Z2997⟩⟩,⟨⟨Z696,Z4616,Z696,Z696⟩,⟨(R u93 Z1513 93),(R Z5248 u32 32),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u118 118),Z7421,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R Z7641 u88 88),(R u1 Z100 1)⟩,⟨Z1006,(R Z4925 u76 76),Z1006,Z1006⟩,⟨Z1833,(R Z5611 u32 32),Z1833,Z1833⟩,⟨(R u56 Z2645 56),(R Z6660 u118 118),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z292,Z3716,(R Z7753 u92 92),Z292⟩,⟨Z1192,(R Z5030 u76 76),Z1192,Z1192⟩,⟨Z2025,Z5998,Z2025,Z2025⟩,⟨(R u56 Z2858 56),Z6869,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5122 u78 78) u112 112),Z1362,Z1362⟩,⟨(R u107 Z2232 107),Z6296,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3067,(R (R Z7234 u88 88) u118 118),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z788 16),(R Z4739 u76 76),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1554 93),(R Z5306 u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2382,(R Z6484 u88 88),Z2382,Z2382⟩,⟨Z3261,(R Z7440 u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z162,Z3546,(R Z7672 u88 88),Z162⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z4949 u76 76),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1874,(R Z5753 u32 32),Z1874,Z1874⟩,⟨(R Z2680 u120 120),Z6704,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z331,Z3800,Z7775,Z331⟩,⟨(R Z1280 u29 29),(R Z5056 u76 76),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u56 Z2057 56),(R Z6056 u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2946,(R Z6982 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4180 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1408 u92 92),(R Z5164 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),Z6340,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3102 u92 92),(R Z7256 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z920,(R Z4760 u78 78),Z920,Z920⟩,⟨Z1605,(R Z5379 u32 32),Z1605,Z1605⟩,⟨(R u49 Z2502 49),Z6528,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3297,Z7460,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7526 u92 92),(R u65 Z30 65)⟩,⟨Z971,(R Z4865 u32 32),Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5451 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6570,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3604,(R Z7695 u92 92),(R u1 Z195 1)⟩,⟨(R Z1146 u118 118),(R Z4983 u76 76),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1939,(R Z5791 u112 112),Z1939,Z1939⟩,⟨Z2807,Z6788,Z2807,Z2807⟩⟩,⟨⟨Z356,Z3864,(R Z7833 u118 118),Z356⟩,⟨Z1318,(R Z5082 u78 78),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6140,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2985,Z7126,Z2985,Z2985⟩⟩,⟨⟨Z589,Z4484,Z589,Z589⟩,⟨(R u93 Z1496 93),Z5207,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3179,Z7291,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R Z7590 u92 92),(R u65 Z64 65)⟩,⟨Z994,(R (R Z4912 u76 76) u78 78),Z994,Z994⟩,⟨Z1779,Z5530,Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z6606,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3677,Z7730,(R Z268 u22 22)⟩,⟨Z1165,(R (R Z5014 u32 32) u76 76),Z1165,Z1165⟩,⟨(R Z1990 u118 118),Z5962,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u56 Z2844 56),(R Z6839 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z383,(R Z3980 u78 78),Z383,Z383⟩,⟨Z1343,(R (R Z5101 u22 22) u78 78),Z1343,Z1343⟩,⟨(R u43 Z2211 43),Z6198,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3018 43),Z7206,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z767,(R Z4656 u112 112),Z767,Z767⟩,⟨(R u93 Z1517 93),(R Z5268 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2332 45),Z6446,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3210 u118 118),(R Z7428 u88 88),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R (R Z7647 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z1018,(R Z4930 u76 76),Z1018,Z1018⟩,⟨Z1847,(R Z5633 u112 112),Z1847,Z1847⟩,⟨Z2662,(R Z6676 u118 118),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u78 78),Z3735,(R Z7757 u92 92),(R Z298 u78 78)⟩,⟨(R Z1197 u88 88),(R (R Z5037 u76 76) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨(R u56 Z2864 56),Z6873,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z455,(R Z4120 u76 76),Z455,Z455⟩,⟨Z1367,(R (R Z5133 u78 78) u112 112),Z1367,Z1367⟩,⟨(R u107 Z2236 107),Z6308,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3076,(R Z7238 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R Z4744 u76 76),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1563,(R Z5321 u22 22),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6494 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3265,(R Z7444 u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z166,Z3555,(R Z7676 u88 88),Z166⟩,⟨(R u93 Z1070 93),(R (R (R Z4956 u22 22) u32 32) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1879,(R Z5762 u32 32),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z6719 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,Z3817,(R Z7783 u118 118),Z335⟩,⟨(R u93 Z1287 93),(R Z5060 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2063 56),Z6078,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2958,(R Z7000 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z510 u78 78),(R Z4216 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1415,(R Z5172 u78 78),Z1415,Z1415⟩,⟨(R u43 Z2252 43),Z6350,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3108 45),Z7262,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z924,(R Z4765 u78 78),Z924,Z924⟩,⟨(R u93 Z1610 93),Z5405,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2508 113),(R Z6536 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3313 u112 112),Z7482,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3320,(R (R Z7502 u88 88) u92 92),(R u1 Z8 1)⟩,⟨(R Z932 u81 81),(R Z4799 u22 22),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1615,Z5416,Z1615,Z1615⟩,⟨(R u113 Z2515 113),(R Z6548 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3572,(R Z7681 u88 88),Z179⟩,⟨(R u93 Z1082 93),(R (R (R Z4961 u22 22) u76 76) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1885,(R Z5773 u32 32),Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z6742,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3829,(R Z7791 u118 118),Z344⟩,⟨Z1307,(R Z5067 u78 78),Z1307,Z1307⟩,⟨Z2076,Z6098,Z2076,Z2076⟩,⟨Z2970,Z7030,Z2970,Z2970⟩⟩,⟨⟨(R u43 Z531 43),Z4252,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1423,(R Z5181 u78 78),Z1423,Z1423⟩,⟨(R u45 Z2297 45),(R Z6364 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3143 109),Z7276,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R Z7535 u118 118),(R u1 Z37 1)⟩,⟨Z982,(R Z4884 u112 112),Z982,Z982⟩,⟨Z1742,(R Z5496 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z6585 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7704,(R u65 Z221 65)⟩,⟨Z1151,(R Z4989 u76 76),Z1151,Z1151⟩,⟨Z1962,(R Z5838 u112 112),Z1962,Z1962⟩,⟨Z2831,Z6801,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z361 16),Z3876,Z7841,(R u16 Z361 16)⟩,⟨Z1323,(R (R Z5088 u22 22) u78 78),Z1323,Z1323⟩,⟨Z2177,Z6160,Z2177,Z2177⟩,⟨Z2990,(R Z7141 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4572 u32 32) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1503 93),Z5228,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2321 109),(R Z6404 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3185,Z7402,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,Z7626,(R u65 Z69 65)⟩,⟨Z999,(R (R Z4918 u76 76) u78 78),Z999,Z999⟩,⟨(R u43 Z1789 43),(R Z5550 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z6638 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3686,(R (R Z7737 u92 92) u118 118),(R Z273 u22 22)⟩,⟨Z1185,(R (R Z5020 u32 32) u76 76),Z1185,Z1185⟩,⟨(R Z1995 u118 118),(R Z5982 u88 88),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u56 Z2850 56),Z6850,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4068 u76 76),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1354 u92 92),(R Z5109 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2223 43),Z6216,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z7218,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,(R Z4708 u112 112),Z776,Z776⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z5275 u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2337 45),(R Z6458 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3236,(R Z7433 u88 88),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R Z7653 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4936 u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1857,(R Z5646 u112 112),Z1857,Z1857⟩,⟨Z2670,Z6688,Z2670,Z2670⟩⟩,⟨⟨Z322,Z3760,(R (R Z7763 u92 92) u118 118),Z322⟩,⟨(R u56 Z1220 56),(R Z5045 u76 76),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2048,Z6020,Z2048,Z2048⟩,⟨(R u49 Z2908 49),Z6906,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z475,(R Z4144 u78 78),Z475,Z475⟩,⟨Z1385,(R (R Z5151 u32 32) u78 78),Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z6318,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3083,Z7247,Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1592,(R Z5347 u112 112),Z1592,Z1592⟩,⟨(R u49 Z2490 49),Z6510,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3272 56),(R Z7451 u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z7508 u88 88) u118 118),(R u65 Z20 65)⟩,⟨Z941,(R Z4805 u22 22),Z941,Z941⟩,⟨Z1623,(R (R Z5421 u22 22) u32 32),Z1623,Z1623⟩,⟨Z2522,(R (R Z6556 u92 92) u118 118),Z2522,Z2522⟩⟩,⟨⟨(R Z188 u76 76),Z3582,(R Z7686 u88 88),(R Z188 u76 76)⟩,⟨Z1127,(R (R Z4969 u32 32) u76 76),Z1127,Z1127⟩,⟨Z1889,(R (R Z5780 u32 32) u112 112),Z1889,Z1889⟩,⟨(R Z2759 u22 22),Z6758,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z349,Z3854,Z7796,Z349⟩,⟨Z1311,(R Z5072 u78 78),Z1311,Z1311⟩,⟨(R (R Z2096 u112 112) u120 120),Z6118,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,Z7086,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z557 107),Z4376,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,(R (R Z5186 u78 78) u112 112),Z1433,Z1433⟩,⟨(R u45 Z2306 45),Z6374,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7283 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R Z7553 u118 118),(R u1 Z41 1)⟩,⟨(R Z986 u81 81),(R (R Z4904 u76 76) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R Z5506 u22 22),Z1768,Z1768⟩,⟨(R Z2574 u118 118),Z6590,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,Z7721,(R u65 Z232 65)⟩,⟨Z1155,(R Z4996 u76 76),Z1155,Z1155⟩,⟨Z1969,(R Z5867 u112 112),Z1969,Z1969⟩,⟨(R Z2836 u120 120),(R (R Z6819 u88 88) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z366,Z3881,Z7847,Z366⟩,⟨Z1327,(R (R Z5093 u22 22) u78 78),Z1327,Z1327⟩,⟨Z2200,Z6180,Z2200,Z2200⟩,⟨Z2994,(R Z7192 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z683 16),Z4596,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1507 93),(R Z5237 u32 32),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3200,Z7409,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R Z7638 u88 88),Z88⟩,⟨Z1003,(R (R Z4922 u22 22) u76 76),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z5580 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z6650,Z2628,Z2628⟩⟩,⟨⟨Z285,Z3712,(R Z7745 u92 92),Z285⟩,⟨Z1189,(R Z5026 u76 76),Z1189,Z1189⟩,⟨Z2018,(R Z5992 u92 92),Z2018,Z2018⟩,⟨(R u56 Z2854 56),Z6855,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u92 92),(R Z5115 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2228 107),Z6226,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),(R Z7229 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4736 u22 22) u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1549 93),(R Z5298 u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2361 109),(R Z6476 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3246,Z7437,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z157,Z3525,(R Z7657 u88 88),Z157⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4944 u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1866,(R Z5693 u112 112),Z1866,Z1866⟩,⟨(R Z2677 u120 120),(R Z6696 u118 118),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,Z3765,(R Z7768 u92 92),Z328⟩,⟨(R Z1276 u29 29),(R (R Z5050 u76 76) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u56 Z2052 56),Z6034,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2934 113),Z6944,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,(R Z4164 u78 78),Z485,Z485⟩,⟨Z1403,(R (R Z5156 u32 32) u78 78),Z1403,Z1403⟩,⟨(R u43 Z2245 43),(R Z6334 u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3099,(R Z7252 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R Z906 u22 22),(R Z4754 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u93 Z1602 93),(R Z5374 u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2496 49),Z6522,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u56 Z3281 56),(R Z7457 u118 118),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7520,(R u65 Z25 65)⟩,⟨Z960,Z4836,Z960,Z960⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5435 u22 22),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6564 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3601,(R Z7692 u92 92),(R Z192 u76 76)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4979 u76 76),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R u109 Z1924 109),(R Z5787 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2795 56),Z6782,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z353,Z3861,Z7822,Z353⟩,⟨Z1315,(R (R Z5078 u32 32) u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6132 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,(R Z7112 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z577 16),Z4448,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),Z5196,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z6386 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3173,(R Z7287 u118 118),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R Z7577 u88 88),(R u1 Z45 1)⟩,⟨Z991,(R (R Z4908 u76 76) u78 78),Z991,Z991⟩,⟨Z1774,(R Z5516 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6598,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3672,Z7726,Z244⟩,⟨Z1160,(R Z5001 u76 76),Z1160,Z1160⟩,⟨Z1980,Z5956,Z1980,Z1980⟩,⟨(R u56 Z2841 56),(R Z6829 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z372,Z3885,Z7852,Z372⟩,⟨Z1340,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1340,Z1340⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨Z2998,Z7201,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨(R u93 Z1514 93),Z5251,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3207,(R Z7423 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R Z7642 u88 88),(R u1 Z104 1)⟩,⟨Z1007,(R (R Z4927 u32 32) u76 76),Z1007,Z1007⟩,⟨Z1837,(R (R Z5612 u32 32) u112 112),Z1837,Z1837⟩,⟨(R u56 Z2646 56),Z6664,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3719,(R Z7754 u92 92),(R Z294 u78 78)⟩,⟨Z1193,(R (R Z5031 u76 76) u112 112),Z1193,Z1193⟩,⟨Z2026,Z6002,Z2026,Z2026⟩,⟨(R u56 Z2859 56),(R Z6870 u118 118),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4104 u76 76) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1364,(R Z5125 u78 78),Z1364,Z1364⟩,⟨(R u107 Z2233 107),Z6298,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3073,(R Z7235 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4741 u32 32) u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1556,Z5310,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6486 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,Z7441,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z163,Z3547,(R Z7673 u88 88),Z163⟩,⟨(R Z1065 u22 22),(R (R Z4952 u22 22) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1875,(R Z5754 u32 32),Z1875,Z1875⟩,⟨Z2681,Z6708,Z2681,Z2681⟩⟩,⟨⟨Z332,Z3810,(R Z7778 u118 118),Z332⟩,⟨(R u93 Z1281 93),(R Z5057 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2059 56),(R Z6062 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2947,Z6990,Z2947,Z2947⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4184 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1409 u92 92),(R Z5166 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),Z6342,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3103 u92 92),Z7257,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z921,(R Z4761 u78 78),Z921,Z921⟩,⟨Z1606,(R Z5380 u32 32),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6530,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3303,Z7467,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R Z7528 u92 92),(R u65 Z32 65)⟩,⟨Z972,(R Z4866 u32 32),Z972,Z972⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z6574,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R Z7696 u92 92),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4984 u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1943,(R Z5797 u112 112),Z1943,Z1943⟩,⟨Z2827,(R Z6794 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z357,Z3866,Z7834,Z357⟩,⟨Z1319,(R (R Z5083 u78 78) u112 112),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6152,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,(R Z7128 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z622 45),(R Z4496 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1497 93),(R (R Z5217 u22 22) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3180,Z7292,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z7595 u92 92),(R u65 Z65 65)⟩,⟨Z995,(R (R Z4913 u76 76) u78 78),Z995,Z995⟩,⟨Z1780,(R Z5544 u32 32),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z6614 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z269,Z3680,Z7732,Z269⟩,⟨Z1166,(R (R Z5015 u32 32) u76 76),Z1166,Z1166⟩,⟨Z1991,Z5972,Z1991,Z1991⟩,⟨(R u56 Z2845 56),(R Z6842 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z386,Z3997,Z386,Z386⟩,⟨Z1350,(R Z5103 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2212 43),Z6202,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),Z7209,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4676 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1518 93),(R Z5269 u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2333 45),(R Z6450 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,(R Z7429 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R (R (R Z7648 u88 88) u92 92) u118 118),(R u65 Z118 65)⟩,⟨Z1019,(R Z4931 u76 76),Z1019,Z1019⟩,⟨Z1849,(R Z5638 u112 112),Z1849,Z1849⟩,⟨Z2663,Z6678,Z2663,Z2663⟩⟩,⟨⟨(R Z299 u78 78),Z3739,(R Z7758 u92 92),(R Z299 u78 78)⟩,⟨(R Z1198 u88 88),(R Z5039 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,Z6012,Z2043,Z2043⟩,⟨(R u56 Z2865 56),Z6877,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z459,(R Z4124 u78 78),Z459,Z459⟩,⟨Z1374,(R Z5137 u78 78),Z1374,Z1374⟩,⟨(R u107 Z2237 107),(R Z6310 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3077,Z7239,Z3077,Z3077⟩⟩,⟨⟨(R (R u16 Z802 16) u32 32),(R Z4745 u76 76),(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨Z1572,(R (R Z5322 u22 22) u112 112),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6496 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u56 Z3266 56),(R Z7447 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z167,Z3557,(R Z7677 u88 88),Z167⟩,⟨Z1071,(R (R Z4957 u22 22) u76 76),Z1071,Z1071⟩,⟨Z1880,(R (R Z5763 u32 32) u112 112),Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z6722,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z336,Z3823,Z7784,Z336⟩,⟨(R u93 Z1292 93),(R Z5061 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2065 56),Z6082,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2959,(R Z7005 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4224,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1416,(R (R Z5173 u78 78) u112 112),Z1416,Z1416⟩,⟨(R u107 Z2270 107),(R Z6354 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),Z7263,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z926,(R Z4767 u78 78),Z926,Z926⟩,⟨(R u93 Z1611 93),(R Z5409 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2509 113),(R Z6538 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7484 u118 118),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z7503 u88 88),(R u1 Z9 1)⟩,⟨(R Z933 u81 81),(R Z4800 u22 22),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1616,Z5417,Z1616,Z1616⟩,⟨(R u113 Z2516 113),(R Z6550 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z180,Z3575,(R (R Z7682 u88 88) u118 118),Z180⟩,⟨(R u93 Z1083 93),(R (R Z4964 u22 22) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1886,(R (R Z5774 u32 32) u112 112),Z1886,Z1886⟩,⟨(R Z2731 u118 118),Z6751,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z346,Z3830,(R Z7792 u118 118),Z346⟩,⟨Z1308,(R (R Z5068 u78 78) u112 112),Z1308,Z1308⟩,⟨Z2079,Z6102,Z2079,Z2079⟩,⟨Z2971,(R Z7033 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z551 107),(R Z4276 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1427,(R Z5182 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z6366,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),Z7278,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7536,(R u1 Z38 1)⟩,⟨(R Z983 u81 81),(R Z4889 u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R (R Z5500 u22 22) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6586 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,Z7710,(R u65 Z225 65)⟩,⟨Z1152,(R (R Z4992 u32 32) u76 76),Z1152,Z1152⟩,⟨Z1964,(R Z5854 u112 112),Z1964,Z1964⟩,⟨Z2833,Z6803,Z2833,Z2833⟩⟩,⟨⟨Z363,Z3878,Z7842,Z363⟩,⟨Z1324,(R (R Z5089 u22 22) u78 78),Z1324,Z1324⟩,⟨Z2178,Z6162,Z2178,Z2178⟩,⟨Z2991,Z7144,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4580 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1504 93),(R Z5230 u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2322 109),Z6406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3188,Z7405,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R Z7629 u118 118),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z4919 u76 76) u78 78),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z5567 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z6640 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z3707,(R Z7738 u92 92),Z276⟩,⟨Z1186,(R Z5022 u76 76),Z1186,Z1186⟩,⟨Z1996,(R Z5984 u88 88),Z1996,Z1996⟩,⟨(R u56 Z2851 56),Z6851,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4072 u76 76),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1355 u92 92),(R (R Z5110 u78 78) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6218 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),Z7225,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z778 16),Z4732,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5276 u32 32),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2338 45),(R Z6460 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3239,(R Z7434 u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R Z7654 u88 88),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R Z4937 u22 22) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,Z5651,Z1858,Z1858⟩,⟨Z2674,(R Z6690 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z323,Z3761,(R (R Z7764 u92 92) u118 118),Z323⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z5046 u76 76),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2049,Z6022,Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R Z6907 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R (R Z4149 u32 32) u78 78),Z478,Z478⟩,⟨Z1386,(R (R (R Z5152 u32 32) u78 78) u112 112),Z1386,Z1386⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨Z3089,(R Z7248 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z883,(R Z4751 u78 78),Z883,Z883⟩,⟨(R u93 Z1599 93),(R Z5353 u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2491 49),Z6514,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u56 Z3275 56),(R Z7452 u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R Z7510 u88 88),(R u65 Z21 65)⟩,⟨Z957,(R (R Z4808 u22 22) u112 112),Z957,Z957⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5426 u22 22) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6558 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3583,(R Z7687 u88 88),(R Z189 u76 76)⟩,⟨Z1129,(R Z4973 u76 76),Z1129,Z1129⟩,⟨Z1890,(R (R Z5781 u32 32) u112 112),Z1890,Z1890⟩,⟨Z2787,Z6762,Z2787,Z2787⟩⟩,⟨⟨Z350,Z3858,(R Z7804 u118 118),Z350⟩,⟨Z1312,(R (R Z5073 u22 22) u78 78),Z1312,Z1312⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6124 u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2976,Z7092,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z558 107),Z4392,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u32 32),(R Z5191 u78 78),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2309 45),Z6380,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,Z7284,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z7560,(R u1 Z42 1)⟩,⟨(R Z988 u81 81),(R (R Z4905 u76 76) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1769,(R Z5508 u22 22),Z1769,Z1769⟩,⟨Z2575,Z6592,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3653,(R Z7723 u118 118),(R u65 Z233 65)⟩,⟨Z1156,(R (R Z4997 u76 76) u112 112),Z1156,Z1156⟩,⟨Z1970,(R Z5868 u112 112),Z1970,Z1970⟩,⟨(R Z2837 u120 120),(R Z6820 u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z367 16),Z3882,Z7848,(R u16 Z367 16)⟩,⟨Z1330,(R (R Z5094 u22 22) u78 78),Z1330,Z1330⟩,⟨Z2201,Z6182,Z2201,Z2201⟩,⟨Z2995,Z7193,Z2995,Z2995⟩⟩,⟨⟨(R u16 Z685 16),Z4600,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1509 93),Z5239,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2326 109),Z6418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3203,Z7412,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R (R Z7639 u88 88) u118 118),(R u1 Z89 1)⟩,⟨Z1004,(R Z4923 u76 76),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5588 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2633 56),Z6654,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z286,Z3713,(R Z7747 u92 92),Z286⟩,⟨Z1190,(R Z5027 u76 76),Z1190,Z1190⟩,⟨Z2020,Z5994,Z2020,Z2020⟩,⟨(R u56 Z2855 56),Z6857,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5117 u32 32) u78 78),Z1360,Z1360⟩,⟨(R u107 Z2229 107),Z6230,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3047,(R Z7232 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z784 16),(R Z4737 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1550 93),(R Z5304 u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2363 109),(R (R Z6478 u88 88) u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3258,Z7438,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,Z3540,(R Z7659 u88 88),Z160⟩,⟨Z1042,(R Z4946 u76 76),Z1042,Z1042⟩,⟨Z1869,(R Z5700 u112 112),Z1869,Z1869⟩,⟨Z2678,(R Z6698 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z329,Z3769,(R Z7772 u118 118),Z329⟩,⟨Z1278,(R Z5054 u76 76),Z1278,Z1278⟩,⟨Z2054,Z6050,Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R Z6976 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z495,(R Z4168 u78 78),Z495,Z495⟩,⟨Z1404,(R Z5158 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R Z6336 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3100 u92 92),(R (R Z7253 u92 92) u118 118),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z907,(R Z4755 u78 78),Z907,Z907⟩,⟨Z1603,(R Z5376 u32 32),Z1603,Z1603⟩,⟨(R u49 Z2497 49),Z6524,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3291,Z7458,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7522 u92 92),(R u65 Z27 65)⟩,⟨Z967,(R Z4860 u32 32),Z967,Z967⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5438 u22 22) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2528 49),(R Z6566 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3602,(R (R Z7693 u92 92) u118 118),(R Z193 u76 76)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z4981 u32 32) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u109 Z1925 109),(R Z5788 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2796 56),(R Z6783 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z354,Z3862,Z7826,Z354⟩,⟨Z1316,(R Z5079 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6134,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2983,(R Z7117 u88 88),Z2983,Z2983⟩⟩,⟨⟨Z579,(R Z4452 u112 112),Z579,Z579⟩,⟨(R u93 Z1494 93),(R Z5198 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z6388 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3176,(R Z7288 u118 118),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R Z7578 u92 92),(R u65 Z62 65)⟩,⟨Z992,(R (R Z4909 u76 76) u78 78),Z992,Z992⟩,⟨Z1775,(R Z5522 u32 32),Z1775,Z1775⟩,⟨(R u49 Z2591 49),Z6599,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3674,(R Z7727 u118 118),Z247⟩,⟨Z1161,(R (R Z5012 u32 32) u76 76),Z1161,Z1161⟩,⟨Z1982,Z5958,Z1982,Z1982⟩,⟨(R u56 Z2842 56),Z6833,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z373 16),Z3886,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1341,(R (R Z5099 u22 22) u78 78),Z1341,Z1341⟩,⟨Z2205,(R Z6194 u92 92),Z2205,Z2205⟩,⟨(R u43 Z3005 43),Z7204,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z732 16),Z4644,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1515 93),(R Z5253 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2330 45),(R Z6434 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u118 118),(R (R Z7424 u88 88) u92 92),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R (R Z7643 u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z1008,(R Z4928 u76 76),Z1008,Z1008⟩,⟨Z1840,(R Z5614 u32 32),Z1840,Z1840⟩,⟨(R u56 Z2647 56),Z6666,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3722,(R (R Z7755 u92 92) u118 118),(R Z295 u78 78)⟩,⟨Z1194,(R Z5033 u76 76),Z1194,Z1194⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨(R u56 Z2860 56),Z6871,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1365,(R (R Z5128 u32 32) u78 78),Z1365,Z1365⟩,⟨(R u107 Z2234 107),(R Z6304 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3074,(R Z7236 u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z792 16),(R Z4742 u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1558,Z5311,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6488 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z164,Z3550,(R (R Z7674 u88 88) u118 118),Z164⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z4953 u22 22) u76 76),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1876,(R (R Z5756 u32 32) u112 112),Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z6710,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z3814,Z7781,Z333⟩,⟨Z1284,(R (R Z5058 u22 22) u78 78),Z1284,Z1284⟩,⟨Z2060,Z6066,Z2060,Z2060⟩,⟨Z2949,(R Z6995 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4188 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5167 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),Z6344,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3104 u92 92),Z7259,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z922,(R Z4762 u78 78),Z922,Z922⟩,⟨Z1608,(R Z5381 u32 32),Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z6532,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7474,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3373,(R Z7529 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R Z4867 u32 32),Z979,Z979⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5482 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3620,(R Z7701 u118 118),(R u1 Z205 1)⟩,⟨Z1148,(R Z4985 u76 76),Z1148,Z1148⟩,⟨Z1955,(R Z5818 u112 112),Z1955,Z1955⟩,⟨Z2828,(R Z6796 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z358 16),Z3868,Z7836,(R u16 Z358 16)⟩,⟨Z1320,(R Z5085 u78 78),Z1320,Z1320⟩,⟨Z2155,(R Z6154 u118 118),Z2155,Z2155⟩,⟨Z2987,(R Z7131 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u109 Z657 109),(R Z4560 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1498 93),(R Z5220 u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6396,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3181,(R Z7399 u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7596 u92 92),(R u65 Z66 65)⟩,⟨Z996,(R (R Z4914 u76 76) u78 78),Z996,Z996⟩,⟨Z1781,(R (R Z5546 u32 32) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3682,(R Z7733 u92 92),(R Z270 u22 22)⟩,⟨Z1167,(R (R (R Z5016 u32 32) u76 76) u112 112),Z1167,Z1167⟩,⟨(R Z1992 u118 118),Z5974,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u56 Z2846 56),(R Z6843 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,(R Z4032 u112 112),Z392,Z392⟩,⟨Z1351,(R (R Z5105 u32 32) u78 78),Z1351,Z1351⟩,⟨(R u43 Z2213 43),Z6206,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3031 107),Z7213,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z773 u80 80),Z4688,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,(R Z5270 u32 32),Z1519,Z1519⟩,⟨(R u45 Z2334 45),(R Z6452 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3232,(R (R Z7430 u88 88) u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R (R Z7649 u88 88) u92 92),(R u65 Z125 65)⟩,⟨Z1025,(R (R Z4932 u76 76) u112 112),Z1025,Z1025⟩,⟨Z1850,Z5641,Z1850,Z1850⟩,⟨Z2664,Z6680,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3756,(R (R Z7759 u92 92) u118 118),Z300⟩,⟨Z1207,(R Z5040 u76 76),Z1207,Z1207⟩,⟨Z2044,(R Z6014 u118 118),Z2044,Z2044⟩,⟨(R u56 Z2866 56),(R Z6889 u88 88),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z463,(R (R Z4131 u22 22) u78 78),Z463,Z463⟩,⟨Z1377,(R (R Z5148 u32 32) u78 78),Z1377,Z1377⟩,⟨(R u107 Z2238 107),(R Z6312 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3078,Z7241,Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4746 u76 76) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z5324 u22 22),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6498,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3267,(R Z7448 u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z173,Z3559,(R (R Z7678 u88 88) u118 118),Z173⟩,⟨Z1072,(R (R Z4958 u22 22) u76 76),Z1072,Z1072⟩,⟨Z1882,(R Z5766 u32 32),Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z6725,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z340,Z3826,Z7786,Z340⟩,⟨(R u93 Z1293 93),(R (R Z5063 u32 32) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2066 56),(R Z6086 u118 118),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2962,Z7008,Z2962,Z2962⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨Z1417,(R Z5177 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2271 107),(R Z6356 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3137 109),Z7264,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z927,(R Z4774 u32 32),Z927,Z927⟩,⟨(R u93 Z1612 93),(R Z5410 u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2511 113),(R Z6540 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z7485 u118 118),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29530 ok29530)
