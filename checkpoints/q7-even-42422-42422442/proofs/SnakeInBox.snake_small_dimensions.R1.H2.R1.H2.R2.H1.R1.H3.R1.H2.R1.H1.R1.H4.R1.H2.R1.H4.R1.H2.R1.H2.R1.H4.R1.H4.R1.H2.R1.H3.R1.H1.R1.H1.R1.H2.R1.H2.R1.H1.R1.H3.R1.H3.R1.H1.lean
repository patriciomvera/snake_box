import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 7379508356586416799760) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 9298077834343338311710) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1062963868517163088) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92919001325701) (lf 878288798419763216) (lf 92919001325701) (lf 92919001325701)) (node (lf 6863008549520194945170) (lf 109961363914776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 109963377180726) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 90170691190804) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851340) (lf 1144021518340046878) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105016045559979) (lf 1134993975837704220) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728663) (lf 7822347327737772490804) (lf 1728663) (lf 1728663)) (node (lf 16980599029) (lf 1062947379332612146) (lf 16980599029) (lf 16980599029))) (node (node (lf 972865490711134344) (lf 1144021520621748288) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304800) (lf 1144026463994478620) (lf 106115624304800) (lf 106115624304800)) (node (lf 193520556818512) (lf 8265069192104676802624) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 13959299128) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 8265006115321614434320) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12249124497688531337228) (lf 138549740404776) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16846250155) (lf 8560027915313891016712) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 6863008534118911098904) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912858316945) (lf 112163071557696) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549845) (lf 1062942977795899412) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233932) (lf 12886237248) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150619963546) (lf 13422362652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 7527136373262611120182) (lf 1777877) (lf 1777877)) (node (lf 14093884496544365527102) (lf 1071986464424575084) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627475) (lf 684626310076760080) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 9297915704756752678942) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 8265069198701746569292) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 130855843250256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 10200776728) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 7527109343968265453608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 10738565132) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 79174300680324) (lf 112155286593564) (lf 79174300680324) (lf 79174300680324)) (node (lf 65425170178103) (lf 7527136356769936703512) (lf 65425170178103) (lf 65425170178103)) (node (lf 1990867) (lf 116562057658446) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 107764756545556) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840614172431630340) (lf 878307492533633076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356211743) (lf 1144013269854748700) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 9298113876334496874550) (lf 1810635) (lf 1810635)) (node (lf 16980385985) (lf 103365099323428) (lf 16980385985) (lf 16980385985))) (node (node (lf 105014166282395) (lf 927820693310242832) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 7527082316872943042590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 122606285078542) (lf 15906709733) (lf 15906709733)) (node (lf 3244351) (lf 1062953972912341048) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315218469) (lf 7084261376612771282968) (lf 7315218469) (lf 7315218469)) (node (lf 131405666967695) (lf 9371900844932887904296) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 1062952875548573708) (lf 7449976913) (lf 7449976913))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558553) (lf 9298113859841822457880) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 9371765743541136310324) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 11409817642) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866527) (lf 900825483422728220) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 9298086856935755857978) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 855787294433984550) (lf 3326217) (lf 3326217))) (node (node (lf 106113677861009) (lf 6715371526736136437776) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455598217) (lf 7379535385880762466334) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1827004) (lf 16040927463) (lf 16040927463)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 7084369458605781860368) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772246155) (lf 9298113863140357341214) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 630578715964833800) (lf 7315742795) (lf 7315742795))) (node (node (lf 110512261177481) (lf 864780748316999696) (lf 110512261177481) (lf 110512261177481)) (node (lf 8929061901273685835922) (lf 123155503644696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329300533) (lf 12617777172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88520417992845) (lf 954870334661230632) (lf 88520417992845) (lf 88520417992845)) (node (lf 103916399648923) (lf 819747494782369820) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 9371900851529957670964) (lf 1630359) (lf 1630359)) (node (lf 16980549853) (lf 129753110380600) (lf 16980549853) (lf 16980549853))) (node (node (lf 118757994471560) (lf 1144024267454660680) (lf 118757994471560) (lf 118757994471560)) (node (lf 614467) (lf 1008922871206674460) (lf 614467) (lf 614467)) (node (lf 8302034753247350751392) (lf 9298113881832055013440) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 16375513144) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 7600959357463881646096) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 7084360464600666636328) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501035) (lf 12617580552) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476885643) (lf 1144003925751349272) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573477) (lf 8264961083723387158552) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 138551351017536) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 15570108436) (lf 16443416757) (lf 16443416757))) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472891) (lf 15033171996) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272217) (lf 9298023804341949300790) (lf 15101272217) (lf 15101272217)) (node (lf 17114816751) (lf 93469494558756) (lf 17114816751) (lf 17114816751))) (node (node (lf 156132597514260) (lf 6715299469142098378768) (lf 156132597514260) (lf 156132597514260)) (node (lf 8412634141899923931268) (lf 105563719991326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8265096221399022469198) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 130857722298476) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580068) (lf 864774695634042904) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 9371783751342576058408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 90169349013516) (lf 8523735143) (lf 8523735143))) (node (node (lf 112159649513604) (lf 116561319460892) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015642742935) (lf 9298023787849274884120) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623812) (lf 123159530176596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781943) (lf 936856480001851412) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579607) (lf 1144013269854748707) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705591) (lf 918834384642424860) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 7379562422871689527354) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 855787294299766820) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 86871082516496) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120437257) (lf 9297969747952281223198) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1826976) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 936856487249707076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32439284441139) (lf 7822131139562495524888) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 100067638165556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317522370664) (lf 87970459844622) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7600770206283894702214) (lf 878307491057238046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638497305) (lf 9372080980121890029592) (lf 31339638497305) (lf 31339638497305)) (node (lf 778263) (lf 9297996781644673400884) (lf 778263) (lf 778263)) (node (lf 16980598971) (lf 1310776) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 1008908582051905594) (lf 1253401) (lf 1253401)) (node (lf 9371810785588751548574) (lf 1008911876090232860) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 104465013653546) (lf 3490065) (lf 3490065))) (node (node (lf 1008894837821472912) (lf 100065222246416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 9297996769550045495326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 14161674320) (lf 16040911047) (lf 16040911047)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 9371765723749927010320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551710733) (lf 9372080983420424912926) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 936823494652624904) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379454313395251101828) (lf 1144021517400522768) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864371) (lf 6862999526919656341528) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 109963645616186) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724904574675183108148) (lf 134151156957204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114909770817679) (lf 12080144436) (lf 114909770817679) (lf 114909770817679)) (node (lf 138001528610995) (lf 927833887449874460) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 7084387493895012302902) (lf 6510288981) (lf 6510288981)) (node (lf 16980353213) (lf 127555966599272) (lf 16980353213) (lf 16980353213))) (node (node (lf 1946378251) (lf 1144026468625399884) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 1144037459110920220) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 9372081002112122585152) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 15570796648) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 9371864802941729341456) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 9371756729744811786280) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 1044909887320424456) (lf 893005) (lf 893005))) (node (node (lf 15944059559947) (lf 1335324) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036538034) (lf 7379535382582227583000) (lf 134153036538034) (lf 134153036538034)) (node (lf 1008921229322191048) (lf 123158724870216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 97860293378068) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (node (lf 1135012671898730676) (lf 837768490630152220) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778315) (lf 9298059833138968330294) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 104464611000356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 116558836432926) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 9371954912317672259668) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 1098976173398360114) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (node (lf 127554691563656) (lf 954846689523630104) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465414) (lf 9371810772940340330536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 9395699724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43431850270731) (lf 139648916504604) (lf 43431850270731) (lf 43431850270731)) (node (lf 1107989974220161174) (lf 9298059816646293913624) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771141) (lf 139653010145376) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007257) (lf 11007164452) (lf 2007257) (lf 2007257))) (node (node (lf 2080563207) (lf 878304194132918326) (lf 2080563207) (lf 2080563207)) (node (lf 11732696719070832541726) (lf 1135007169977434140) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1728667) (lf 8265006138411358617658) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 11140530214) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843072142) (lf 7084261372214724771856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 7379517371482252951582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 130856850292846) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 1071971073140834384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619602099) (lf 7084306412609045069848) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 112162266251316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 882793497424855054) (lf 1990771) (lf 1990771))) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11511056563710617616408) (lf 819741997224149020) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103367511432038938879508502) (lf 7600923348458071916596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 13959954512) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 1144021520219095098) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028280) (lf 954873077803057180) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 7822320312737077985344) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 11945836594) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 7600923336363444011038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258185) (lf 116011631607876) (lf 7047258185) (lf 7047258185)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 9371783738148436525072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 112161460944936) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 1062937482117349384) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 878300893584719896) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 7822230218754297856024) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 123157785346106) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 103365099159572) (lf 16443662549) (lf 16443662549))) (node (node (lf 114909770817673) (lf 12214362166) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001260109995) (lf 12080021532) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 8264979114614571089974) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 1062953976402378814) (lf 2089087) (lf 2089087))) (node (node (lf 3959676955) (lf 1135030264486920288) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 7379454321087469649950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 9371864833728054919240) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 129755526299716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 9371954874934276915216) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 7822239234749645635624) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 8707800026287440527368) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167521805) (lf 107214597963804) (lf 5167521805) (lf 5167521805)) (node (lf 34638441930803) (lf 8264979098121896673304) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 116561923440716) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 114354578456596) (lf 2023667) (lf 2023667))) (node (node (lf 46732801155093) (lf 17046683715) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 927840484519739420) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 9371864823832450269238) (lf 1007643) (lf 1007643)) (node (lf 2089185) (lf 134151425392676) (lf 2089185) (lf 2089185))) (node (node (lf 10551960982613777399822) (lf 819734300642738192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 6715425577628246376478) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 87970057707528) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 114361826410552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099490) (lf 86871619387416) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644899552838074382) (lf 9298077839840896450600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017663182) (lf 114358605185036) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953558581) (lf 9371864807339775852568) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098997070630109380) (lf 7527091336166825705524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523849851) (lf 11141382182) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893319) (lf 918841538581725238) (lf 10268893319) (lf 10268893319)) (node (lf 106115691372703) (lf 954865381221548060) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 9371846811632964010042) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 846774597621006374) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 9297870661063897497616) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 116011094556710) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 8707800059272789360708) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261111943) (lf 107214597963811) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213615283) (lf 98966247473176) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 138550545711156) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 1098966279539032078) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532957909018) (lf 918821190502694940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023641) (lf 9298059832039456702516) (lf 2023641) (lf 2023641)) (node (lf 1711436586065756268) (lf 16375873652) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10330573028832560971784) (lf 1008913531800387648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 21475369016) (lf 927853678659469340) (lf 21475369016) (lf 21475369016)) (node (lf 1843297) (lf 7600977398250670227520) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 130853829984306) (lf 3408153) (lf 3408153))) (node (node (lf 1351843) (lf 139647641436176) (lf 1351843) (lf 1351843)) (node (lf 7181279307) (lf 9371810767442782191646) (lf 7181279307) (lf 7181279307)) (node (lf 15638257833) (lf 129754989428819) (lf 15638257833) (lf 15638257833)) (lf 3457359))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 3557105701) (lf 9297969740255699828752) (lf 3557105701) (lf 3557105701)) (node (lf 13758980235) (lf 9371864810638310735902) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 1062972121565462608) (lf 15638012073) (lf 15638012073))) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061901273753084066) (lf 112160387203096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223439) (lf 112162400469046) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 1310740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1225023080250851336) (lf 13087604776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105016045559963) (lf 1144001175226662940) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023647) (lf 9298086853637220974644) (lf 2023647) (lf 2023647)) (node (lf 16980599021) (lf 1098976176351641650) (lf 16980599021) (lf 16980599021))) (node (node (lf 118757994471574) (lf 954873085252239432) (lf 118757994471574) (lf 118757994471574)) (node (lf 1597507) (lf 954876376337989660) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 9298086860234290741312) (lf 15101304993) (lf 15101304993)) (node (lf 3440925) (lf 15570108472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1035920284480454790) (lf 9298023783451228373008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 139649252048936) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 91268592222216) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 11363716797751741415444) (lf 7084369463003828371480) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085573321) (lf 113262583201856) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980549813) (lf 11945787412) (lf 16980549813) (lf 16980549813))) (node (node (lf 936836693155233928) (lf 12885450816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224218816401005428890) (lf 13690830876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 7600923349557583544374) (lf 14564368537) (lf 14564368537)) (node (lf 14093884494345342271550) (lf 1099008062188847212) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627467) (lf 5829855753602429288464) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 98966650126366) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 9371873843126332932172) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 129757942218856) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 810731499300290584) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 7822257249148155150376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554371768524) (lf 103364831576076) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 918813498284261508) (lf 112155286855708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307680295) (lf 7600923333064909127704) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 114361826410516) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 954870335466537012) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956087) (lf 837769590141796380) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 9371900852629469298742) (lf 2056413) (lf 2056413)) (node (lf 1843393) (lf 855774093315080228) (lf 1843393) (lf 1843393))) (node (node (lf 88521357582479) (lf 1008885487810871312) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 7600869293167915466782) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1062972117136277518) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1044949469739221048) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315218445) (lf 7379409281792660979736) (lf 7315218445) (lf 7315218445)) (node (lf 113813078204559) (lf 9298167911833444024360) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 1071960074803331084) (lf 7449944145) (lf 7449944145))) (node (node (lf 113810124955787) (lf 819741998096760862) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772715033) (lf 9371900836136794882072) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 7527109350565335220276) (lf 729111) (lf 729111)) (node (lf 17114833147) (lf 103365502828586) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 918839882200645660) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 8265096210403906191418) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 97867943788586) (lf 3375377) (lf 3375377))) (node (node (lf 123705863905425) (lf 7527028265980833103888) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595131529) (lf 7527109338470707314718) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 14966833214) (lf 16577798375) (lf 16577798375)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 7527091316375616405520) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8634004080183119200394) (lf 9371900839435329765406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 720652915320127496) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 878307490117713936) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 138550679928886) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 104464342564884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 1144021519011135528) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393267) (lf 837761893560287260) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 9298167918430513791028) (lf 2023575) (lf 2023575)) (node (lf 16980549821) (lf 134151156957240) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1135023662652096540) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 9371900858127027437632) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 12752224318) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 8265042144118633463824) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 7822230227550390878248) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501029) (lf 114358336749576) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460773) (lf 9297978751853001097240) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 139650862661696) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461493) (lf 15838576660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82814444134824463330082835) (lf 13826023502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 139100906021045) (lf 16912449564) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777865) (lf 9371810780636921724982) (lf 1777865) (lf 1777865)) (node (lf 17114816703) (lf 97867541135396) (lf 17114816703) (lf 17114816703))) (node (node (lf 156132597514252) (lf 7084234350616960499728) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412670170696942895236) (lf 109961766567966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 9298167932724164952142) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 134156257230956) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 900803493189877784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 7527136365566029725736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 93467883945996) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159850864772) (lf 123158389325852) (lf 112159850864772) (lf 112159850864772)) (node (lf 135802505322663) (lf 9371810764144247308312) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544182333624451366932) (lf 138552693194836) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023669) (lf 1071964470836232212) (lf 2023669) (lf 2023669))) (node (node (lf 1677910023) (lf 1144013272338382900) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705567) (lf 927841584031383580) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 7527136375461634375738) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 1044938478649671716) (lf 3252619) (lf 3252619))) (node (node (lf 8191075032088930599054) (lf 6641539514444890226704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 9371756724247253647390) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 122607493185586) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 1044942878306795588) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 63225610018867) (lf 9297870665461944008728) (lf 63225610018867) (lf 63225610018867)) (node (lf 8191291231262545068174) (lf 102266661453876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 202317522370640) (lf 747685508603494414) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 927820697673220230) (lf 900809546275553310) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737953443865) (lf 756691601501437980) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 9371783757939645825076) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 1540256) (lf 17114816755) (lf 17114816755))) (node (node (lf 31337759301641) (lf 1008913531397734458) (lf 31337759301641) (lf 31337759301641)) (node (lf 1144019871287689374) (lf 1135012667535654940) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778319) (lf 9371954898024021098554) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 107763548586026) (lf 3522833) (lf 3522833))) (node (node (lf 1008911880453079192) (lf 102264245534736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 9371783745845017919518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 15570985064) (lf 16040911015) (lf 16040911015)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 7084387473004291375120) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 100066832859176) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 10738532360) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 107212584484888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 29140480991253) (lf 7084360455804573614104) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 112162668904506) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 11006148628) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520417976457) (lf 13087703092) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015911211163) (lf 1008898681950502940) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7379535399074901999670) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527037) (lf 129754989854828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959660571) (lf 1008922877850550356) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 1144052852273938460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 7600977402648716738632) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 15839232108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 8265069165716397735952) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960662733) (lf 6863008542915004121128) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 882808890184990728) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944059559941) (lf 548892) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152566751396) (lf 7527109335172172431384) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008921229322190992) (lf 138551887888456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800691) (lf 103366038798356) (lf 8523800691) (lf 8523800691))) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (node (lf 138551351550138) (lf 864790088797028380) (lf 138551351550138) (lf 138551351550138)) (node (lf 680011) (lf 9371846809433940754486) (lf 680011) (lf 680011)) (node (lf 2089213) (lf 114360215797796) (lf 2089213) (lf 2089213))) (node (node (lf 34636696838159) (lf 711647907975233552) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217785703672605851654) (lf 123155906297886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 9372081013107238862932) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 855787295239290930) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1008889885857382424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 8265042157312772997160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 12617613324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 17043571204103) (lf 139651063988252) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107986125593821334) (lf 9371846792941266337816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406084) (lf 139654889193596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1908953) (lf 801730904363253796) (lf 1908953) (lf 1908953))) (node (node (lf 3691241495) (lf 864791194952532022) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405495) (lf 1144014369366392860) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 9298023806540972556346) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 12617826342) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 7379409277394614468624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754491495030974873608) (lf 7527091324072197799966) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15369543845) (lf 134155385176180) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 1062977068025610344) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617462112403) (lf 7379454317788934766616) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 113261777895476) (lf 1712209) (lf 1712209)) (node (lf 8255348851) (lf 936836692953399310) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 954849988058570782) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 837756396002066460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777875) (lf 7822284277342989189172) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 15570567272) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028280) (lf 1008916274136809500) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 8265042170506912530496) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 12617924658) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 7822284265248361283614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 122608701374532) (lf 7047028777) (lf 7047028777)) (lf 3490125)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 7379562399781945344016) (lf 100616656707719) (lf 100616656707719)) (node (lf 12248998395249496195084) (lf 113260972589096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16846282987) (lf 1071944681372106760) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 138550948364346) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 1098968476816801812) (lf 16443662517) (lf 16443662517))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 12214255644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 9297996782744185028662) (lf 5973286937) (lf 5973286937)) (node (lf 69826975227967) (lf 1071964474192019524) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10671579283) (lf 1144037463741677664) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 7527028273677414498334) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 7822347338732888768584) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 130855037943876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 9372080975723843518480) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 8264961092519480180776) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554371817700) (lf 720654015100207116) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5167620109) (lf 105564055535644) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 9297996766251510611992) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 123158993305676) (lf 679955) (lf 679955)) (node (lf 2089207) (lf 130849266139156) (lf 2089207) (lf 2089207))) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244535) (lf 954862082686615580) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844098957338) (lf 8265069186607118663734) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2089153) (lf 801730897383931940) (lf 2089153) (lf 2089153))) (node (node (lf 10551960982613777367054) (lf 837748699420655632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 6862999530218191224862) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 116011094310920) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 127555966140472) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128654337392778) (lf 6641539518842936737816) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967755) (lf 9371864816135868874792) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654017630414) (lf 129751768203276) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772813353) (lf 7822347312344609701912) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364932) (lf 7822239241346715402292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615723) (lf 103365234393126) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 954870335600754742) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117023) (lf 1008908577555300380) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 8265060181606887161914) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 103365233541158) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910161) (lf 9371657637358869921808) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035271) (lf 9297978755151535980574) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 14161428530) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 8781713142954398154832) (lf 3342661) (lf 3342661)))) (node (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816619585683) (lf 100065759117336) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 139650057355316) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 12617629710) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1134996726899245086) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957843482) (lf 927828389891653660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777815) (lf 9371846808334429126708) (lf 1777815) (lf 1777815)) (node (lf 208915598884980) (lf 97867272749106) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 88520954929289) (lf 1135012670153392192) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575613) (lf 954875276826345500) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 8265060184905422045248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 134152364916786) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 7527172388865490616350) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 130856045215854) (lf 128108608430249) (lf 128108608430249)) (lf 3490127))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 9371756716550672252944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 9371873817837565493278) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 1071972723750453328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001391241) (lf 878301992559493136) (lf 92919001391241) (lf 92919001391241)) (node (lf 8929043885775664726162) (lf 113259898847256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 113261912113206) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329415221) (lf 97867272699924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250834952) (lf 900827139132686376) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 138001528627387) (lf 11274616860) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826967) (lf 8265096207105371308084) (lf 1826967) (lf 1826967)) (node (lf 16980598973) (lf 12617777208) (lf 16980598973) (lf 16980598973))) (node (node (lf 118757524684936) (lf 1008916280780783688) (lf 118757524684936) (lf 118757524684936)) (node (lf 565315) (lf 1008919572671741980) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 9371873836529263165504) (lf 15101272225) (lf 15101272225)) (node (lf 3473693) (lf 15838576696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 9371810759746200797200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323595) (lf 6715425583125804515368) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 8560036922513145774088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995749) (lf 7379517368183718068248) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858284177) (lf 116561118134336) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 458772) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155217544) (lf 13087801408) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227823600260169882) (lf 13825064988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 7822284278442500816950) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 837756402512576650) (lf 83572547584016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 100066161770526) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 9298167931624653324364) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 130857453863016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 819738698689249304) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 8264979106917989695528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 855771899526365196) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 112163272884252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 7822284261949826400280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 138552290541646) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 129754989428756) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 864791188308672540) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 9298167919530025418806) (lf 1810587) (lf 1810587)) (node (lf 139654889996480) (lf 1044925280483213348) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 105014166282383) (lf 1134986279256293392) (lf 105014166282383) (lf 105014166282383)) (node (lf 40136939708425) (lf 7822230222052832739358) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 14966587412) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 1044939579771912254) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315169293) (lf 7526983234382605828120) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 9371954888128416448552) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726417) (lf 8707800028486463782924) (lf 7315726417) (lf 7315726417))) (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953542185) (lf 9298167903037351002136) (lf 35737953542185) (lf 35737953542185)) (node (lf 974931) (lf 7822257255745224917044) (lf 974931) (lf 974931)) (node (lf 16980599027) (lf 1062942981286101034) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 864796144299327646) (lf 927847081589604380) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353229) (lf 9298113878533520130106) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 11408965674) (lf 3408145) (lf 3408145))) (node (node (lf 123708011454617) (lf 8264898028930557345808) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107668971721) (lf 7822257243650597011486) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 14161576004) (lf 15638257863) (lf 15638257863)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1026919682362613922) (lf 8264961079325340647440) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1679437) (lf 9298167906335885885470) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 720654014831771656) (lf 7449960523) (lf 7449960523))) (node (node (lf 6198790635083801870468) (lf 1008913528579162128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339638579237) (lf 139648178307096) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 139650191573046) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724936101522781798452) (lf 129753110380564) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520417992841) (lf 12080021539) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399583387) (lf 864783491727163420) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 9371954894725486215220) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980484317) (lf 104466222415934) (lf 16980484317) (lf 16980484317))) (node (node (lf 2080612379) (lf 1008918479804039244) (lf 2080612379) (lf 2080612379)) (node (lf 1630403) (lf 1144030862041055260) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 9298167925027583557696) (lf 942115) (lf 942115)) (node (lf 3408159) (lf 13154877508) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 7600977371862391160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 8264952085320225423400) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 127552476479496) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103366241173668) (lf 9371765728147973521432) (lf 103366241173668) (lf 103366241173668)) (node (lf 123709085556881) (lf 112163608428616) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664330421) (lf 15972810772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472885) (lf 17046683676) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564270233) (lf 7527172402059630149686) (lf 14564270233) (lf 14564270233)) (node (lf 17114783983) (lf 11006312484) (lf 17114783983) (lf 17114783983))) (node (node (lf 1279038238836817932) (lf 7526956208386795044880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 112160789856286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 9372081009808703979598) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 103366038847538) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 918817891967795224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 8265006128515753967656) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7231889365801174908940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1171471) (lf 138549404860444) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 7600959361861928157208) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12544308436063486623764) (lf 139652204838996) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023657) (lf 1062963868517138452) (lf 2023657) (lf 2023657))) (node (node (lf 3691192343) (lf 1144013269854871604) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 954863182198259740) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 7600923351756606799930) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 1062952877159186468) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 6715326490739862650896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 6863008537417445982238) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 12617777235) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 1044949475376562256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92487031319406406334308386) (lf 9371657641756916432920) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297806) (lf 105565196386356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 202317522337872) (lf 10738581518) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 927828394321764490) (lf 900827138461597726) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 94298575369917379513745432) (lf 10603446300) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 581655) (lf 7379562419573154644020) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 12751994942) (lf 17114816747) (lf 17114816747))) (node (node (lf 31337759285257) (lf 1135014320964337722) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019321196298398) (lf 1144019866924613660) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1040479) (lf 9372080998813587701818) (lf 1040479) (lf 1040479)) (node (lf 3391763) (lf 129753781469226) (lf 3391763) (lf 3391763))) (node (node (lf 1008911880453079184) (lf 105562780467216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 7379562407478526738462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 15571083368) (lf 15503777959) (lf 15503777959)) (lf 3391821)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8264979093723850162192) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 102265856147496) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 87970057486344) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793767399558) (lf 878288798956634136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 64324987412517) (lf 7379508360984463310872) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 113262180548666) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101521842143284) (lf 801730896981164052) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 114908697043081) (lf 12214255651) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001528610987) (lf 1134999473395925020) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 7527109351664846848054) (lf 5973385241) (lf 5973385241)) (node (lf 139104127525053) (lf 130854501482606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2080595987) (lf 1135023667417153620) (lf 2080595987) (lf 2080595987)) (node (lf 97926681079912863791333380) (lf 92369580261406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 8265060189303468556360) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 15973449838) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9298086833846011674640) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301325) (lf 7084369471799921393704) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 936852085713534984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946296333) (lf 1597468) (lf 1946296333) (lf 1946296333)) (node (lf 134153036538020) (lf 7600896311467144855576) (lf 134153036538020) (lf 134153036538020)) (node (lf 1008921229322158224) (lf 139651399532616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 1098976173398310932) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 16912769148) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150198964) (lf 900818886352863260) (lf 138551150198964) (lf 138551150198964)) (node (lf 1007691) (lf 8265060179407863906358) (lf 1007691) (lf 1007691)) (node (lf 17114833121) (lf 127554355527716) (lf 17114833121) (lf 17114833121))) (node (node (lf 10551960965571011592206) (lf 9663905808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 138549069316126) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 9372081019704308629600) (lf 7852630117) (lf 7852630117)) (node (lf 3211577) (lf 1098981675117740082) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 1134990677302804504) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929465358) (lf 9371846801737359360040) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017663206) (lf 104463000387596) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 43431850270727) (lf 756694358199435294) (lf 43431850270727) (lf 43431850270727)) (node (lf 1107989974220062870) (lf 7600977376260437671960) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573217476) (lf 6863008549512073887796) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135256306680024) (lf 90170691354660) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10268893331) (lf 878307492667850806) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405471) (lf 864793387331960860) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 9371810782835944980538) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935))) (node (node (lf 88521357598865) (lf 7526983229984559317008) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877768) (lf 7600878300367170224158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 14161330214) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1071984267280367720) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 133602945179827) (lf 7822176175558769311768) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 116560312827956) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 1062937482520002574) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 864777994168942620) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 8265006135112823734324) (lf 1827033) (lf 1827033)) (node (lf 9372081034555501134010) (lf 15839002732) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10330573028832560988180) (lf 918841539252813888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 21475369022) (lf 1135017065582231580) (lf 21475369022) (lf 21475369022)) (node (lf 2089183) (lf 9298059838636526469184) (lf 2089183) (lf 2089183)) (node (lf 3293461) (lf 127555295051826) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8265006123018195828766) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 127557510332520) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359055)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 7527136352371890192400) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 116559507521576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 9297969744653746339864) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858317001) (lf 139650460008506) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576181) (lf 103365233393684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674566190327676371080) (lf 13087752250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9224227824150620029098) (lf 12482723868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 9371783759039157452854) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 1062963872007028816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579275) (lf 1144052854756982908) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 7822176178857304195102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 8265069196502723313736) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 127557308317776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 711652306021744664) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 9297978760649094119464) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 9395404812) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112709673787531) (lf 107215269134364) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638441930791) (lf 9371783742546483036184) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 138552156323916) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 134148203675668) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 878301994975412276) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244511) (lf 1008905279020367900) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 9298086854736732602422) (lf 1827037) (lf 1827037)) (node (lf 2072801) (lf 846774597486788644) (lf 2072801) (lf 2072801))) (node (node (lf 88521357615255) (lf 864770297587531792) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893165191) (lf 7084360459103108497438) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 122608164077576) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 129754989428792) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 6715326495137909162008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 9298086847040151207976) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 130851279847436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87420906365063) (lf 878300893987373086) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772813337) (lf 9298086838244058185752) (lf 31339772813337) (lf 31339772813337)) (node (lf 729171) (lf 8264961099116549947444) (lf 729171) (lf 729171)) (node (lf 8389615675) (lf 936839992696242214) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 1008913531129298998) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 1135009369000722460) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 9298077849736501100602) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 1044926379994841126) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954577) (lf 92368640737296) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147913) (lf 9371765731446508404766) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1728568) (lf 7449927719) (lf 7449927719)) (lf 3162439))) (node (node (node (lf 92918464454789) (lf 107212047613968) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213631667) (lf 102264782405656) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 102266795671606) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 8707800029585975410702) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 1135014319085289502) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124557991190806554) (lf 954849988058529820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 9298077846437966217268) (lf 1728711) (lf 1728711)) (node (lf 208915598884972) (lf 103366039699506) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 119307817394313) (lf 1135014321366990912) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575585) (lf 1008918473160097820) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457315920) (lf 9298077853035035983936) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 1540152) (lf 3522841) (lf 3522841))) (node (node (lf 1400995) (lf 6862999522521609830416) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 9371846796239801221150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241481) (lf 130856850522222) (lf 15638241481) (lf 15638241481)) (lf 3539279))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 6863008529720864587792) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197963) (lf 8265096195010743402526) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1071986468652433516) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187435657) (lf 878304191582781456) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061900174174208146) (lf 116558433779736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465169) (lf 116560447045686) (lf 5436465169) (lf 5436465169)) (node (lf 68727329300565) (lf 10737877012) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 79724190736521) (lf 918841537642201128) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 810740295393411100) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 9298113875234985246772) (lf 2023623) (lf 2023623)) (node (lf 16980549869) (lf 114359947362360) (lf 16980549869) (lf 16980549869))) (node (node (lf 972865490711134344) (lf 1135017070347386952) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 581699) (lf 1144027563506122780) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 8265096213702441074752) (lf 15101206689) (lf 15101206689)) (node (lf 3490077) (lf 15972810808) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 7527172381168909221904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 6862999535715749363752) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9127264264) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 7822239225953552613400) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709085573265) (lf 123158187999296) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547829) (lf 1540116) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 106115557187765) (lf 14227767324) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843417) (lf 8265006136212335362102) (lf 1843417) (lf 1843417)) (node (lf 17114816759) (lf 8560036937906308562980) (lf 17114816759) (lf 17114816759))) (node (node (lf 1279038238836817932) (lf 6641512492847125954576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289221) (lf 102265185058846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 9372081008709192351820) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 134155988795496) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 2617368583) (lf 2617368583)) (node (lf 92919873962120) (lf 837753097467166744) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 9297996775047603634216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 1062937482385784844) (lf 8523735147) (lf 8523735147))) (node (node (lf 112159850864778) (lf 116559171977244) (lf 112159850864778) (lf 112159850864778)) (node (lf 93696104730989123407757334) (lf 8265006119719660945432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 139651802185806) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 134153036005396) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910035) (lf 1135014320561684532) (lf 1677910035) (lf 1677910035)) (node (lf 34638576148511) (lf 900819985864507420) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 9372080996614564446262) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 1098968476816965668) (lf 3162371) (lf 3162371))) (node (node (lf 87421577519247) (lf 1143993478645252112) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874309) (lf 8264952079822667284510) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1728532) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 1071961177536184382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 7600770210677578252312) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 9372080988917983051816) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657385143260479568) (lf 8781587004781436207116) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 711647915559436422) (lf 878304192522305566) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953542169) (lf 9371954879332323426328) (lf 35737953542169) (lf 35737953542169)) (node (lf 679959) (lf 8264979113515059462196) (lf 679959) (lf 679959)) (node (lf 16980599019) (lf 11946688562) (lf 16980599019) (lf 16980599019))) (node (node (lf 6715326495144419672198) (lf 918841538850160698) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019871287689398) (lf 954868679756480540) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1135030266232471756) (lf 9371900854828492554298) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3457297) (lf 12617859114) (lf 3457297) (lf 3457297))) (node (node (lf 864779649745617040) (lf 98965710602256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035209) (lf 8264979101420431556638) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 9297978747454954586128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 9371954882630858309662) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 87970057191432) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 1135014318145765392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579221) (lf 6715425574329711493144) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 105565599039546) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781667380) (lf 130852622024724) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276699) (lf 900812289282998300) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 9372080995515052818484) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 107764757299268) (lf 16980484285) (lf 16980484285))) (node (node (lf 1946378259) (lf 1135019269370642508) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 1135030259721961500) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9371954901322555981888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 13960183888) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 8265060158517142978576) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 9297969753449839362088) (lf 130306155323589) (lf 130306155323589)) (node (lf 1024109) (lf 103363220275208) (lf 1024109) (lf 1024109))) (node (node (lf 1155085) (lf 107213658325020) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 7084387477402337886232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709085524113) (lf 116561655005256) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298262528114529304756) (lf 16375513108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 945853788618670227) (lf 15033172003) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105565801365684) (lf 819754091852234780) (lf 105565801365684) (lf 105565801365684)) (node (lf 1777817) (lf 8265042165009354391606) (lf 1777817) (lf 1777817)) (node (lf 17114718399) (lf 12617809956) (lf 17114718399) (lf 17114718399))) (node (node (lf 156132597465100) (lf 8264825971336519286800) (lf 156132597465100) (lf 156132597465100)) (node (lf 1630279) (lf 113260301500446) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 9298167936022699835476) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 1062947375842525234) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 927825091356753944) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806735) (lf 9298023796645367906344) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 97865930522636) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 17043571204107) (lf 138551552344092) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974220161190) (lf 7822320290746845429784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308434414017740820) (lf 138553498501216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007273) (lf 1071971067906097172) (lf 2007273) (lf 2007273))) (node (node (lf 2080563219) (lf 1144021519816441908) (lf 2080563219) (lf 2080563219)) (node (lf 11732417495893935570974) (lf 1008906378532012060) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056403) (lf 7822284280641524072506) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 1098981674178215972) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104910) (lf 6862900443329807499280) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 7084369466302363254814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 14161510560) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 1062963873886077008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014209028) (lf 3441023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92487031301390908245950482) (lf 92369177608216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 109963242962996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 202317388120144) (lf 87970460139534) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 927828394321764486) (lf 918823944785068062) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11511056563710617616424) (lf 810734797835190300) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974871) (lf 7527136372163099492404) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 13154648132) (lf 17114816699) (lf 17114816699))) (node (node (lf 48932092846089) (lf 1144016570873266234) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 927851479636181020) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 7600959383852160712768) (lf 778271) (lf 778271)) (node (lf 3178773) (lf 134151828045866) (lf 3178773) (lf 3178773))) (node (node (lf 1008911880453030032) (lf 109960827043856) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 7527136360068471586846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 16376291444) (lf 1908841) (lf 1908841)) (lf 3440973)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 9297996761853464100880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 105564391079976) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 103364831543304) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793767399556) (lf 13087473688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 64324987412501) (lf 7527082313574408159256) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 116560715481146) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 90163711868948) (lf 16980549875) (lf 16980549875))) (node (node (lf 114909770817677) (lf 12215148598) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816351084699) (lf 1144006672784883740) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 7600896327959819272246) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 936853186835775550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080595979) (lf 1144030866671910996) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115941660810297348) (lf 6715371534432717832222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 9298077857433082495048) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 16376103028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 9371873810140984098832) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 7379517376979811090472) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1044938476770623496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143965709) (lf 100066497314844) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 7822257240352062128152) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 113263388508236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 12616925204) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351550132) (lf 918833285130780700) (lf 138551351550132) (lf 138551351550132)) (node (lf 614427) (lf 9298077847537477845046) (lf 614427) (lf 614427)) (node (lf 17114833089) (lf 129753378816036) (lf 17114833089) (lf 17114833089))) (node (node (lf 10551960982613777399830) (lf 810727101253779472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 139648580960286) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 14966587475) (lf 7315693637) (lf 7315693637)) (node (lf 3227961) (lf 104466221613112) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 102266058326154) (lf 1143997876691763224) (lf 102266058326154) (lf 102266058326154)) (node (lf 100949364644900102929432590) (lf 8265060171711282511912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344877774) (lf 107761535320076) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43432789811215) (lf 878294296917508126) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 9298077831044803428376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716114) (lf 7084369478396991160372) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 103365100175396) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 900827140072210486) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117051) (lf 900822184887795740) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 9298059835337991585850) (lf 2056347) (lf 2056347)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910169) (lf 7600770206279531741200) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485861384) (lf 7822239229252087496734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 950357389050527782) (lf 7449944167) (lf 7449944167)) (node (lf 3260741) (lf 1071986466303623276) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110511187370119) (lf 107212987195422) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816485367955) (lf 9297915701458217795608) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 123157382692916) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 1071944681774759950) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 954870333990141982) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638576115755) (lf 900806791724777500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 9298023803242437673012) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 15973220462) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560988168) (lf 954870336271843392) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 1144024264971190300) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 9371846814931498893376) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 129754318340146) (lf 3375385) (lf 3375385))) (node (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 9298023791147809767454) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 127558315638888) (lf 15638257865) (lf 15638257865)) (lf 3408207)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 7600923328666862616592) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12249124496039062568972) (lf 123156577386536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 846766899026231304) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 9371756720948718764056) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 109964048269376) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706483601589) (lf 11408850964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936828446616682632) (lf 12885426211) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227824150620029082) (lf 12885426204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 7379562420672666271798) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 1071971071261786192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550660251) (lf 1144052856904466556) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 8264898036627138740254) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 9372081006510169096264) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 129756331606096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882795696314450053) (lf 3441009) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 92919941079177) (lf 756688302966538264) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 7084387486198430908456) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554371817676) (lf 103363488415756) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 112709673787525) (lf 109964249595932) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638441930775) (lf 7379562404179991855128) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728707) (lf 139651667968076) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 104466221613076) (lf 2023607) (lf 2023607))) (node (node (lf 83417800140907063963435012) (lf 878304193998700596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956091) (lf 1135006070465789980) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 8265096208204882935862) (lf 1810643) (lf 1810643)) (node (lf 2072769) (lf 9002812838871671652388) (lf 2072769) (lf 2072769))) (node (node (lf 88521357615247) (lf 918813493921284112) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 7379508364282998194206) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 1062965519932293132) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 134153036005432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 2885984269) (lf 6862900447727854010392) (lf 2885984269) (lf 2885984269)) (node (lf 114912858267791) (lf 9298113868637915480104) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976937) (lf 134149814779916) (lf 7449976937) (lf 7449976937))) (node (node (lf 113809185431687) (lf 819741997224189982) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737953558569) (lf 8265096191712208519192) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 9297978767246163886132) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 1062940782262845478) (lf 8523833451) (lf 8523833451))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 1144016568389681180) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980386013) (lf 9371864826031473524794) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 1062940778772758566) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454623) (lf 6641584550441164013584) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035269) (lf 7084387480700872769566) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1728700) (lf 6912794663) (lf 6912794663)) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 734173610343907344) (lf 110510650499205) (lf 110510650499205)) (node (lf 133602945163411) (lf 105563317338136) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465225) (lf 105565330604086) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 8781587005880947834894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 1144003926154002462) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105016045559987) (lf 1008893184392282140) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023635) (lf 9371864822732938641460) (lf 2023635) (lf 2023635)) (node (lf 208915598835820) (lf 936846589766008882) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 87971199107208) (lf 1144019869408149568) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559201) (lf 1135019264605519900) (lf 12953559201) (lf 12953559201)) (node (lf 193520556818520) (lf 9371864829330008408128) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375389) (lf 12751192120) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 7600977379558972555294) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 950373883738456132) (lf 15638241449) (lf 15638241449)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p35468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e643588692229451e13382d08f171f143e6886b104e1e2c4129147036d425625e9094a2ef442c0a48829036e1e4e3e88792a2eb15742568588a2e71464885917182ea45be410916d90aa1dea8b5c6bd0d7216b28b4cff7221d431e86381b690bb217c42e86fca2cf1f3441388250afd441e1a191072229430e8618868a2a315b48a85133a2661e2a8b2c6ed0dd616b2890c4c10dd619fa826c4bd20991e463c8912106e9458e2ba86ef06c21cc28b0c0e108d5457e25e856109ad457625e84d689a70e6c269515b89420ffc22151598f8a0dd28abc5c10c75455625e84d2a2a7209c41251518a3244942bf514f832606a28a6c7810ef1452e0c68149217206da7fecffd02e9025e0a490f6812b02540038096a2931914336514789c615fa8a2cf2f05323df28a1c69b0d4e16b28a0c13721bb12e486e513f84e20c6a89ec6dd0df544ee1348fb2a27309c418f51378a5e060a89ac2dd058944b62b6912ca26721ac40e50df8ada437a898c57706b244be0b181cca25b15fc40e886b21bf1e2c43490dea25714bc86a51038ada440a894c19d01b2072a872c515097243923d8c7d10f61449e7f3912586e6448e4129121904e1f3288fd10f223b207488dc86b10d1446635f8163222f09c416851158ada1adc1a1871ea22704e48755111903a3f9a887c56d0d6e0d3438f510d86ba058c7f650e1868a4382885c5190afd442638f910790d221ac882c7c506e5440e85e90e910ba138442f881f0afd44060cc86dd0ade054c134834705f21eec42f878d036d43fe35b834321d143f61da83f0a1f7404c37d50f990be217287bc56f067a06640db50f590c2200c26650f3903e3f9a878c807104e219437d4801816e18b472347e19002217c3f050ef8df643b68098fe6a1b314bc86c480390aa200a875c4b90a22133480f8fe6a1d315b436c90bd0e3e439e42e885f10d94396266817521c7200442f8778a1c315b436c90bd10ba217c3c6886d21bf06dc277871ea1bb133486dc80310aa1e0c0d450d983ae435e0ab8182a027404c42e50d582b6060a869c271066d434625e86a5204a16b2867c8270f21433680a81a88f03217c3c050cb8936017408150c986823fbc863c373218b1e2c861c86b0f8943060ad90bf8d8e0b4285ec6d90df542ee0c68fef217306a485bc78b216b21ac3bf50b382ae3fb2858c1a308121562321c5710c8542be0ce81cca15b15841cd84d4a157027c82050a98c3e1952840c1fb0bda4202428c6bd10a1429e2d185a7025a0a1a852c09f018142860fe90a0a1471864850c09f04b9032e0548558818f031c00480caa13f14ac286509d82ae426e2978184889717ac30f844b044d426630c8258a12f14bc35d86d4a12b156c26b50938d7e424629586030da9423e052825a8fb3206c3ec508d885610fc2ac508b876e0fc2844c3b90041421e1c284c7072d421619e833b1771420e28f850ca103016411248518bda14323aac75510a141fe309863aa0fb068c0d08020a0f7168c32a47478e8e001283cc05304b6166c113507783420c7a83ac5cd0c750eb61c5843d075941ce1c285bb098e0e623d3c51f09ad10a621c84290ab11df642b87a68eb31d643be50718aa6111a3a8c751109d41be1c583aca0db0164286506b8fae213641c884ca0d319d43a6c7d70e9a2134348506783f200e4105506580a6088a416c1f910590a060fc82808f3b215c3ce506383f200f42e982109063163c3aa8830a0c30e3402a84670bd20f0282fc63920bb185430b8558a0b7059416a505983f2174433c821300160a1282bc6cf049d1e8e42c87a2a09707e482b820f0b22164c8255057800e0024111859b04b5415630c825aa0a71e9c42b87b2a0a30e2c01e85d30751413e1c5803d0ba60eaa826c52109b11dd60a087518ea21dd2825c2230897004412d44458896150422250498cf20a1a823c1f9007a174c10750458c4602ac12e482d8ba219e4143800b04251d2e3a5882d0b1d410e05290418c3e096a140c2810506002c2ca82128c87156c28e85888c7f18fc2c98642808f07d4023821681df21ac3c540ed81da0044077503f8086176410b503d8156156281dc0a70ab140e6309865ca06f15c429284af0b1140d62b884bd0a3a1432819c61f0cad379e6f38de50a1940c6310825aa05f3e0c3328f84a05b4094329502b8de61bc42d650299fe6074c813c19d00410fce1db83b9044d0fb61f984f707d9409630e861b0ab1408e2968184a04314b40c3501f903e407642f8800a037132c0d39019900621543c15017834e15f480ac7812027217c40f50118c5a3512807c40708e140360fc81fb04991fee2ba850d0e4e15623abc7570ff5402e6488361196940261ae8c8889d313bc274871ea00f15cc1da83ff093a11aa802c57109460ed42375003876a15c4251846aa0031ba438b4fff8dde19f4143465b9c46389c1198e2c8cb3196c2cd86589ffb1e2c43587769ff714bc0c34ff98e3e3fde3c8882710e53fd60c982f88313188c2ac417f831213ec0bf431d861a02a412e431b863a155c18d4ff382ba066c0e946378c6a18dc2d64ff1892602dc0804fef8ade06347f44fed833e07327f5c2d9067609a416242a184d20a827f4c3411fc93f4e33186611fa53f9e2b485110afd3f960a981b69fc7124420d4fe18ad2126c7efc5190af53f7604e80a10ab1) (ReplayFast.packedGroup 6 0xe5e1c2839687330e141cc44538ad6114a266c4b90999132625c84c8899f12e426745818ad2160238fc56d0e3d06d62b781b4837715bc0dd47218ada1c8238ec56d0e3911662b6872488af15ac22c44558ad6115a228c56b08a108162b5845483e307c410247bf8fa21efa406c82710191f7e41387de8ed3209c3b44787904e1e1a3f2c8270fc91d2642987488f6f214c3db47f190b2212a3eac8590fa91dc642c87708f2f21643cb47ed90861fc23b3c8430ecd13c642a84f08f5b21543d647e790be1f9a095c85f02551fa642f87ec8f8721ac3f447b990d61ee23b6c7c30ed920463e188368fb71f0c3ed475390361d4a3afc81b0ebd1dce41c87728b1f215c2c743b390ae0eca3a3c8570e8d163e415858e901f20bc2c7453b903214ea406c8170a751fa6409853a8fcf205429d44f1901e13c23efc81109e11f7640684f087fb1f9c1fe476d8fd20ff21d9c7dd07651d4e3ef83b282571db409540058ea600123a4c749000908660f982188af715a42bd524d82a606de2b781b6a49714642bec5690af9492600c828689a7147c2b084d2a48f055c0e647238ada1c8a7f4c56f1fd145d62b89174a40714b490150af8aee42ba859c577216541ce0179072a11f07f4847506583f64192855c1fd215541260ff9048905b0aa44165059855241621f9c1fb07e549162f59032a06307f4818500f8ae6403a7ffc1ff1ffd084e0fc8212842307e410843ab87160eaa33fc4c10cfd0c760fe831c825f130c097420d83f20832107c1f9041d082e0fc820a844b07ec112422783f6089a12bc1fd04ad16262b88588844707ec111422183f6088210fc1fb043d136e25e84da89ab12f426a44d9897a1362205c38f08150ea61c583a888d715cc23543c1871a0f0212cc1fd04b109760fe825c84b707f412d446d8ae611b2234c57308d111be2b9846e88e315cc23847318aea1cc2143c1ff050d0a260ff8288850b07fc142428383fe0a0a921c15b1ff507462bb81d0839715dc0e54fed8aee3fb20e6c5770399073e2bb81cea453149491451b786ba46da890c6c12241428e0fe90a2a08b07f48224ff38aee3fca0e9c57703a549061db850ca47f06d429b8452a47b0ed425283f0a2df0fdc20c4fdf829a14642b4817722de3f7a91dc3ff088d48e625583eaa46f15cc1da850ca46b1a0436a52338bde0f5a918c29d053e3d02917c7bb0f1944a62bb9128a45b0d740b182d0a4230fd405784469bcf14ac36783e307ba48446f3522b898e37ba87ac68b21e948a62b8855d095216228e4c56905c64722913c68b21b920fe0c691688fc719b441f87e2a44b21943f9c8270fe543d625c90f4a447201c432522182b6061287ac6fb027a43d23f0c7e1079d442e2b4910aa43f036406e8020a43b055c8c9457f8ad215fa90dc1d9221948662b881d92165485e2b78149036d485609b914ea42711f48f450df83f2437a908c4c71bde1432373c6e70dca16b2907c4a1088148362a285570e2d406642a87e2899712e409b914f2032132a905d16f02e148261b89207a39e05da3bdc77b10aa1f241b952059052453c3c4c7d10f11480e0ab81d5010e0602434c86b0ada21a438f52018dc215b41a486b70e3d47fe37091fd83260d2c896d12d23f7138c2708ff8a3f31b841a49194a2c315dc1da84a522c147de1c983d6a387148c8e151f5817e00828f9c4b9099547c605b81aaa3df04dc87251ed8f021f1a8f5c83b0cd947a61d883d4a3cf1fd43b1483f90aa20fa8f2c1e3206d45ee290917aa3c70b7c1bb51c58656471286ec13d21b9478609e81a8a3bf0a5c0d4474f800a206c3a751c786be471a8eec18d22ef15bc8bb51c38d5a470a8edc1a3208307f482051d9829205d226bc4bd0ac6135a8ebc1a3080615627f2c56f069a3f923b2c7810ec9201e41388068ed71f443b547f590d61fd28eac6e9065644e282ac033018105e60fe905482e305e42718170a3a714e40d451d182ea473e8b687c8a2f712f48bd44d3897a134a8e6c0b708f60402856c4bd2159472e01d80c09083210c42051c9829a45ca8e3c27121811e9e25e85630d5a1e9a821c6c72086458a8e2c2710d460ac28bdc6a122f5466e28a919aa38712f48bd51c182ae07540c1465b9eae08f432d4825904a209c3e68378a37f04dc0d450c78ade431a862c33d02920dcc86290f6a37b43e43e351bb826a46148dcd14d02e9410e377835f033e410c8db4ff98ada3fe2884c56d221146de2bb8163033e074a8dac193230946ce284850705a146661ff8558859f15a436c9198859b0b3428582cea3631e1c41388649ff33fe40db51af82b646b62918182a357150c2a2831ea21b15dc88650c3a1860dd2897c5450a7a44ba8d4c35f222d469e0439020a34b01ec03880208f77217c3dd51a389720e4c26447af90d61eba405c86b101613c28d0c539221d135e29184d68f9f1f443e7519f90e21fe642187f8a33b01940bb519b826e05d28b4c56f069a45a28ccc71f223a15fa821d0430641465e19d8372a32b09a47fa51938aee0d847f6519184e20ac28c7c29d02e515ee28b84950af546360709006a31713042ac51899fba00828c3c6d9221d461609a81a8a30713b40b9518180ca05ca86fc5c7041942d60c686d9069606a485a90dea2fb15dc8be51698db245a47f2517f8a2e125c2be517d86aa3fb28bdc56309ad)) (q (ReplayFast.packedGroup 6 0x493699c924c81bf0ef406f846aa7871adc167522fa45e0be29e0c19b02ba07329dfc68b21d51e6e3cd8394a4a7066c92953bd82924dba9ddc81f22154ee60a6936ea37304d48dc53b7833615628dcd1b923694ed623084b2a767053441b53b188ee4ebe1fb8204a1cb04e487253ad8c961c8a93cc1a1050949ce0b092729fbf122c1fb83b11fbd45fe24583f722fe49e27fec1370a2a06347fe51f9a3f21eec4369200946f15b42b58a36a3df05348f753ab8c4e1bf29d4c18d242d4e9e31693a58dba1bf29d1c05d07d54d1e09c9346a74309a41a38fb2901b20344324ffd82a63ff492650f1a1e213329cfc6ed0e614e7672f825f1edd4e6e31986fca7333cbc7b3825f1ca54e5e1308f92a72b17441095393a7262e941a58c7ca7270d241a68ba6a7231adc2f2c723223a15f21edc3e507b614322f1c5e50bc614329c7c7e908394e3635b938ba6d615f29c4c5cd04254e1e2bb857506d94e160a68174a7070e4c8f95381869a321a9bfd1530af940c618f903106354df6004825a8f631ec443a537b832606aa9bcc49b0b014dde1a09375905e0dca9b9c08b02b640829a0d34107d14dc616e91baa6df04d441b5345826a4d129b6d16d23354dae434881ca1e71e04879536980ba094240bc491016e205a9b3c137106d4d969708454a68f05343459346a6c7179c1135361a1f21e329afc8650f0e46129aec27d04e21aba9adc009011d4d663e1877ea6af43e437d483180720302409c74b07f9017e0528812800b20c402f8004a5330d641939298a6ab18b420e53538db243d2997c3272321476e13886ef265e1b1c18d91db0e614d4630c9074a69f04dc9a6c18d269743348855349a02a442a9a3c2dd21c94d1616e8174a687468440e5341806e41ba99fc38f0ab14cf60a282d0a6770e442215339a2663f9a7fbcff70e454cde2f7866ca66b03bc96c40ab8c4602ac12d533389f613e41a99116a3ab067c8ea533183320d2c370912c8c0300e410945fb8bf618042d6532f84e24cb6377831ea5ab035c96a8204a65714dc20e52c581ae06d23edc19925891e6e3ed879aa653194432785ac9fcb06347f252d18c961b6488d92d10e42033419c81d0a64f06340db53258782143292cc15324b14c8e36e87c2a6431adc278886ea5bb4b740da47bf85f21efc433531fa61e4c7680a857ea637035c73953198136030298bc6ef0e614c561da8468a627207c936c78121f249b2988c53508394c3e0c681a8a61b2194985d1530b014c2603a815921354c1e1fb87c2a60b1ae433f53038a16060a980c5cf07554bfe06b81b8a5fb0ec483c52fb8a2212241c99276a5f3037c010527ba4f6133297bc3ab0b96111a97ac053044d182630487c2a5e744cc2be52f1810a05fa977c085030d4bb613e867ea5d713dc2848184a5d31adc938476d8eda0012973c5ff0b594b962e9906ea5c7142c0c352e18ff2208a96fc157030d4b762768452a5b711dc83c52d9868e066492652d78c96115410284ed25ab14dc0da52d3876a12ca968d11b0fea1b64325871d09d61152967c6130c794b363c081a6a5970d8c0e652c98ff221c439152c78c8a1c72962c34b242d4b0e01d83a8a447488c37c52c18ada053435b87df10e61c7295fc451233e1c7295ec85704a14aee3ac8866a1c7438c2665183a0320f521ebc3d707aa131c8c152b98cb23c8295bc1390d16133295ac1630d8e4ace1b182d0a56313b40bb52af8aa61122956c51f0d4a0e848aa52ab8d8e0d8c39852a9819a074a953c41d0fda1e12949d29323354a9630185ff075149660cc9258a5471b6438e52a1806e00cc22251cb8136472a94fc6c304ea19fa94ec5350e394a6e29c871ea34303bc88d91a11fc94a660cf8271236e0c7c18d86f3211d4a5e19c9295833e074a949c75910e9498e0af9262a5230294820462b8c561be2232c68122b9102e812846508154a3e1da846aa51b0ec4229528b8b921b52944c5c90c754a1e2008558a50b026c0645283829206340da52818afe063440e80ef036949f6044927ca4ff44742bf527d8a56180c91e527ba03a207c2bf5279872647cc20c87ed100949de8f9901d24eb207c2be47e187261f848f9475788a2199c3ab8844a4e7057401052718db21c7a937c1cb033e0d9a936d1d30df549ae316866aa4d314ac3019029a0520fba933c8610df549962f786d4a4c709cc09752618b9e0ea2764c3931d91497e322925d87fe11a292dc3b108a9496637083471ff1495e1fb8452a4ab14dc229501f8afa407c266525382ba04ba928c5eb044d493e19c81d28e9f1d3c407523f8b8a0ea28bfc65f08a145ce28f915ca1c7438c0b95167821a01f440d505b8436416a8a5c09f019143463168666a13300f42e98212a0f30fdc228506984e20b3281fc60307e240a628386d4a03714d437e501787fe11aa212c4250ab13f7e32584509bcf180c1f6486b8d7e1b5242fc2e31fbd216634086f890af00dc26a485582ca214e027850c8fd711e4316841908a21fd43f5484b8d9a379a421c69921a120e62b5923e906f15a48b9482f8ad2459a415c56f22951e2e2b4878a904f0a44834481b8aee40a240cc4b92035205e2b49016902b15a48bf481383fa41e23e8c1fd2131112e0fe844a8e4b08d481f41b98ade06e2137c1f704dd09b60fb826c842f07cc10b425383ea094a1cac3850729) (q (ReplayFast.packedGroup 6 0x23ec47e8020a51f1294947475787ee0ec43ab54e7867e0cec5a95445894e162427b84fb08d615540e5544186760cfc5ee542783f65112817d02f1f01439634590e4a68b05349a250ef8d1643baa12c34328815066241941889770574a1343fd853a5092095c4bb02550ece1c483fc870f0e1c1d950e1831a4382a67c575299d539636c91149c63027c71854e3814a095a965c163259547561ae91d4a56f145495b54e18cf6168c2ce86570cfa1cc293bc51124ed53660ab94d8a92f1474a4b512184f244829eec64b27ba1c8298fc13d263d537e36c8345225952d617c87bd0f76433c43694b4a9bb1e440dc53cf88de11b41de93cea9b715ec24a8823108219baa4cc2710412081ca4c54d983ae45f2841c4bd210552b623e83b108a1102e2ac80a7081546a636391a88fd70fdc3f5442189221084a569432a9af489c29c90f4a9ab067c2bb86e90aca1562a69c19f039553460ea8157030e44a48d2531f8a224c7aa67c4bf071a14bc35d850ca99b1b84a0354cb924a0cec48d54c98a3214544c954c78a161b52a62c62f0c62263aa61c0850c0943c634590f0a6ff4dfc43254c18a3a156c8aa4ebd871e16941c6859f094e3af2a5fc38b071e15742568440a97b12aca5554bb8dea156275ec65508d13a6e74a8ebd051a3a6aa5cc65508e1388e325893a845b388c11654b787160e3429683eea96b0664a59c34b0e3e52c627781b686270c4c2ac54af84c23e12a50c6c729414bfe1a592fea95b1fb441154ab87160e34043852d07d552a69f79432a94f064c8a054a58a421352a51c52f097e0e3435f94a182b61432a4fc157226d527692590152369526e0b182d4a17704f485d5499859a086c10e907d20560c7a8bfc0db080e11aa3f0c3b10a360e4c09b91f30fc21ffc3fa917ea447488c266526b892649aaa4bc55b09a94b9e2fc92e6a28314548a0461b8bc2186c2d654958c5e19aa88ed10b223a4802a49c581226606e2a48c53922ed0eb601d85cb0759523e2d2825aa91b10bc828548b800e00240785489926a24dc2d65487813e05e2392c1f30e490236026808ca90b166c12d400d801a0322a41c593041d52062889342a8ff027c12b547d8b8e51ee01c820ea8f3044c0f654778e1e1d12a38c5e70441378e6f1836f28e23782a3ac6cf0565514e2e39452a8e315d42b8857728e21d12a29c245285300d41074de39bc63784a14832b28a550a61b79428a8e7166c31e547186560daaa37c3f70db2501a112c5e7044951b62ba857712ca26041a588e8a8d72fcc1c98beca8d3035c6e0543ba8762fe2a33c34b1a2151960268224a8c7334ca30c64b1989517e2f58220a8bb192c592545b80a6087aa2ccba91946035c4f6545786862e92a2ac345069a31faa29c5750aee514c64e8345174d514e2ba8577067a0cfc5db545195da2cb49988b1ca273152c2a49138a89f0134111544d809a087aa25c04d2893179c1114c1b8ae615d4611864b1835511e0208068a4b31adc92c4d718a2e35c23cac34506860cfc5e6426d8cea1e543be826ca88b088ca21c0170b5951061a6834917bd50fe6478ba9069632aaa1ec36b05a147f636e91fca8770d1c6aa45dd8bd6088a10cc0430431085e2ee8216a87306340d35437903a50caa1ac64b0e414fee35493faa86714442be54318db24dac2c047a190221e82a17c04901d150b62b985750cb150ae2f59064a85315d42b88744a84f3fcc1be81caa84b0a647a754238a5614bc0495421a0a20ea401b825087c30f84828541f8a52078c8ba541d89060812a0dc67905093cae14c828f1e55364e2478d92a83311e423f8d949b27120c24a8d92a82f184c31c54158a42158c3509154a8270f8c2e2803707554fee297915f27f61362814c52b2051504628b847d0af9503e28b857ca81b014c362540b990a480464a540982c60d640ed81d0a80f120c32594030e3a1384275857d280b4b84228540390e221cc3fc915308a2137c2be52c98c963f7c35b92c8a803145c24a938aa7ff394c79782651f254ff62ff86d4a7f71afc0ad93f98daa06147aec0370b8a0f8c1d44f458c323c9e2e6863c9c6300e40644e25822604642214e21826e4722116c22d1e8a3c9c1188e20845b08b411582371c4908b6718822d1eb93cfe42088229c473cfc11d822f1c453cfe79f8e1ca7ef1734107501f8a22407a9fac76b10514fce2e8820ca7e31de43c081aea7df40540d552758f0249d28dcc61f04b13ec6040807500413cfe11a8f249e774d248da4eb58a3246e2758cfdd243e030274aceb11d6a3cfc14e8e949d6b0a6c14c8eb49d633ec4758829f1e754fb62e6820ca7d702ec0d652f58bd64bd250ac0b514294fa61ad9026a7cf123c2be40e581ca038c01053e5807a13529f1c59f0b4a195a9f0c5930cad1b1611386c50bd61cc29a1d3430afd4f7e317863119f94e3e9c7881ea59b4b343c653dd8a6a11429edc8710ff23f7a9ecc83f14b54f5e28e9094a7ab067c0f453d38a8615141904ff7869a3fdc7f253d19fe64f440e9881b0aaa0ef423553d18a12058423593cf880e0082856c51f2159487e01d84d4a04f4f0490f93c103a2073c0b09026a79b01f40398020a6ab00e49c4480f813603aa3a9c49326a90fe629983f707f2202c40780450ea54f2e241938aa793154c22053c786aa067c18f53c5833e073a99cc4ab07d9) (ReplayFast.packedGroup 6 0x596e37886f325ce40ac35e86d4acb30e3c1c58448acaf1b6437e518fa31e05dab2ac4c309820a122c7c58f0d19594e39184eb27b94dde28c82e126ed594602e9268ac9f0eec235551d87fe5472b04c4952c1159369738250ac6718bcb19564380c6590ab25c5192685592635b8ff8ac8f14848af5645a61621ca42fc06710bd590e1718176ac83450c9fe563f8fea03bc06b81bb037249562769254ac7b05240dd563b893658e6891857caa271294a895637880602b2b1ac49b13e558ce241866aa67f12fc99f5631943612146b7562f892a126c50d562d889211141ff84b4a87b125c23e8a1e84f7056ca1e412f84f604baa20c1ff288158ae03b9022ac531284b13c3ff08d9589680986fc8ee71dcc3eb55d3867a574ab11c4c309820a22ac2c3ff2b0a11c2b10c6dd2c3f18bc37e55538c5e554ab0ec05d030946662b99198a5bb1fd407785390a6a4b721d3c3a709a94b5e06b92d6ac2f10dc2158468a5ab585c96a561b8faa20ca96ac48525a9586606b92d52c2f13b422a56158e961f02b09c3ff093a4c528c5c3ff0ca2462ab08c0650205462e2d6902b2315583e96a87f5103a492ab06c5352959582e4209148a8734c74a1c5609890635ba8c4c50102b24622971c3bb0a1913e627c92e2ac0f192c5b25605826e1332b01c137261d58067ee80c8abff4ca425855fd881e22daafdd15d09b6147c82845b9a2da4762013c0270b7207c2afcd1092bb357641b955f7903a03bc7f78a7a8437086c02d55f584ce0b4aaf9c7cf06f157c61328ef4abdf03bcaf4c4952bd157b63c58374abd7174c1d555e9903a503a96dc3b1281e20743fa92daabcf4a7c31b8716abcb0d1464655e386820d145a955e1868a2cb2aefc153068206ea01fc52d007d57767f38b26abb707fc0fd82d6abb31f1caebc78123a557568998feeaba70d0463e4d1d868a3472ae8c78b06e5573e34093d6ab9b04ec3a755cb89a62acaae4c72f1e2d571e09c8b3485db1ecc17655c58f024c3aae1d1691a4157062e585c922a956fe2e5863aab7b18ccace95bba3621bf280bc4a1202d56e61a39176ab6f166c31d4d9b892a120c6cd55b58c5e554c2bd55b38b4e18eaad8ce5104c63d92ad7c2031e8156b643295aba2a615eaad4c0490041569e317866eab4b0dd48f681aaab4705240a98aaaab4302dc1c98818ab3f009c0f8554d9aae55346ae54f7834253da97bd2f70885212625686428b1f163c424559d817606aaa41c039013e520c12d559baaea4772917c19929691dd60948774874b0e9426d4127824e04a4917559987fe12842235553aaa6207a3d4c7cf06e91dd63ba87a8a5ff066497f5597a39e0de2acac0b50355564e19e9582ab2314d437d558f8c5e1bfaac6c3411635487e42e87c6807f0e8c42b921f27ca00faac5c791036d562631680b70926561e0d595058f0a1e243f688672a094bf612d832488eb11d497e522fa45e43da99cc39b010e4ce2ac2c4fd0ab1560e36e950b0df5560606b94dcaaff0cf4635557d893e1622abdc4af0c8555e62948588aaef026c0925405876211f4a0255758682322aab9c45d0a1955c619e8c9aaadf1bf429a8418aadb2104431556ba0c21432953c0b7254e47c2ab4cb192acf04dc53c525788ee495aab2c33d06823352a33c34d28cd0ee60ac83b8a4831b2492055638d8e0d7c98b556182b6557e04590228d571aac34e85acaabb13bc0dd555b868a2a32a86c33d2a1955663229316aaaf4d8496c441fa44a107aaa5d54b083d555629283b509460faa844c38d2111554e87c86feaaa3189c37f554f8ec6040a73bce7f0b0e39da9a0c4a3076a14949a09508aa9b0e4c6b24e0b8b0e382aaa5c3910d025302aa4c4a70c85551e09c90f0aa8b1b6436e8d54aa871a04158554187ee22daa9fc7c70a722172a9ec3411911116e22d84b0aa77019c0bb55399e823eb41498eb68f7f1efc89e55378bd6093aa5dc5a90b4a0e3ca5d54b98b3e0e342d2838f29710bf601e92e483ef18c433741f583ea07dc17e5535843e088402b8850a12b147484a9261292d420e31880b91cb50ee61dc9082aa6741142ac5531869a322291fc3df247d54be27c84fb05a13866746816d1c3154b616682d502be0a1aa87c2492a1e0942a95c5cf007641baa94c6dd0db235aa27ac4f50ab1549e2d18638a64715bc9915525a8061c8aa91c4770af9031604f80c4a5f3036c97c55218ba20842a8fccd106963262a8ec3bd08e1546e2b983b5210554661b683809a27344c0328a06aa2f404c89e52d387de4b4c1f655158db24e2aa89c3b522fd54462368471076a12da9cfc5c9282e4e7c31c503d8aea1bbc81e8320aa1f0134113544183f20ab20c0c857030134761a0833d1a391e563ca944117d554369d3950ba37a0dd2a84c525094643f27dccfb91e09541e77a85871f3d541698886fcaa0718b437f55019dd653fe2c38f8e9f73161c7dc54fd84ba164c10954fb871a12fc28654f98c6219aaa7bc277025d53d679c8fab04c23dbaa79ce5f098e38f27b5cf9904c63daa097c155025d4c0e27c9302a9e307fc0fd82d2a9df3e347cb84c71d4d510619e94409467124c2478479146553b643688c78f760be245bc4b90fcd01be46388c9004101b645c88b700410006036800100dd53ae3258723233e4eba991c19926454bbe0ad92eea9d32384472802091f7)))) (q (q (ReplayFast.packedGroup 6 0x5d4606681d32e9f0ce41ba574d810a0612ba5c33d22ed5d2605c8e46ae8f14ac1f8574588c21962ba1c5d106364f4c154867920c65afab86c1572e195d060ff81fb05995cfe0cf86ef06c20c828e6c3f7239a114ab9ec56107361102829c29120a540860459020ae77055489b5739a99e2602905d20b0afd5cde1a98380ae6b411430c80cb04b94496892910aae6703d40b94015802a006c0755731880603aa126c6c504995cbe0ff81fd064910662608286879f106432f83ceae0b1a2cb82572d814e03aab95ce4101ea384aadbd5d3174a0cec5d354a18aea5282acfc15910a5446688c8ed09e53098c79451898b2256da88ccee104be39022dec5bd2b3d427e17b82c318f93f5e0ad815706c93f560aa91889fa70d7488c4fd18c0a1afc84f4fcf9fa23f4c7e6865f1f9d3f467e88fd50cca3f5a9cbcf2f272e3d9a918c0e128113efe75b92311f7d5ca616c90c8ac37075490e53058b5a40ac34d82792609414e179905304dd0e5e01285af0796131c1cb961b0be94cae0ab81d929a51fce05b965710ca1e1c3f9932b03555c9e32584870db249ac41d97258fea446c83c84eb0e395c8e35f82d0ae431464167571f82b60b42abec55d2af95c762478580ae3716442f386af0da95c6687393a6a96b1b840cc834b29694d2e09a934aa9db09a4a769200ae2f1b747fa5715905e0dd23d5d13d04ce1d5634082b2824f1b7419e819921c242d4a5a94b3024e0a5c137867510b61eacb2b87550b6a1a42b89c6d92e015c4694385acae1f127cb13570d83b214a40c151178d7e445ab85c6b7068657e2b84c05904455bd628c882f2de95c1e17283788f7f1b743df57058dba09a43df5703ad92207294dc7c5105e1e2c88d84e1253501de0ac807720415c061709106a3f747ecb7fd4b310395bf617385192c720dcab7dc3452cd64562b7cc50109e6061284ac55b10ae4252843c5bb210d5a3eb478730827f17141d54003800604fa843c4c7210e41ae83586948e9b131c3a69086a483056c29692409f6b030404e81ca9e9f004400480908b6716cc74c8f4f052e3cf22d9c5b31d660a5476345b3853e0a4c7da426f8cea09ba0f8c5b303e1086615d8218adef058cb58855703a55bd61709196ade70d14415538585c24e128cec51b23395bc61a692c8addf055c0c394d1021e5bb60cd81caa9d718b436c8fdf10ba1fda266c4a709991d4623c94ea8d2704a4263867502821d44349477382821dcc1cc56e9825204fa969d6e925a612dab75c3b707dd5ba62958527096d10162028470adcf004c00c80eaadcb192cb6450dd8d164372b71c1f903f6091aa49c18d29255b860f096df810e05fa9c7c3f708ee18b49c78580a06f077481b56bbad5e4fd69fa81008f3b5aec76842198f3a1df410c858b04dd5b760418020842300d42e382108303148c0c056db8cf20a0a93ac0bf02491c9605b927526f516c62d88725072a1f543cf56d9814a0972b6bc4850b015b5627184ed07a95b4e0cf86ef22c64a44190540d8d8a50340b081d2ada3146c276816b07a95b3e291915ca9330d4ca4c56cd8c420972b65c81d0f72451c17c48698db20d140c6958b06ea13bc43456c98fea446c8cf55cfa1f2573ab63c85b2b9f573c89e5517aa2e3f9ab62c6190c2a0c82b61c46908da0ef407356c1a082004411156bfa94a1abab5ec04d047e024a74bce97052e3d1ab5dcef304723ba2b5cc85126490b1e35b82c6ad6f188412c56b582ae075c81056af89221602983d30b1089479e2b59306a39b479c8e6526f83b2055c93796aead67180c0459508ac23125cb0856b18d8e1cc28cfc455040a13ac94e44cd81c213340ee85410a8a11ac28481ca88b31214b0c966288af06ec0dc84ed09de14dc29c8457233e1162b57c15703b20742b56c00b00120c1c12e85a3050d5aae079962f093235ca86ec19321b95aa61a190c329c95a9e1a081532d4b0634ac556a38d021bfa412c82526f15a8627090e8ad3f0d141738372ad3b1864847569b83c24bbab4cd07d23315a5e0408020ad2b031c723569382ca0b42b48c137105559de1a2967692a7254ca78c15b0d7e53c280fc68b203d0dc616c8370ad1f17f42fb9164a3f7066437091fb0af959de88d80ef2ced5a363258d54ac331fd40779618ad171e3c97987f909be1152a22c81f270743e4b1043a58d4a0e9268ec2e721891e5668e8794899b0774a2241a18a221332097c1a1025d132628884c8a5db1b0c97645318a264e0a25dc19b09750fe629883f887af146c1eb549983f25262758c4bd1d614dc60a69370a1c7145487147e188f21f82b44c84309a556feadf8442ad0f10043125685aa2e15fab41c2a92d0319e435752c7875e13ac9638470a967066488d80ef0dc252cab3fc3450c9659aa8c5c575231559260a99648acfb0d1466652d581ae1214b3a85810672207439880ef0fea191496a47a98f5220a2b3dd1a12cc559e6a0980370756173c36a563f890a58fab3bc1b9037614e42745675890a1604b1f881cace751546555671876e0fa2b37c2e705ba34a241cc48501ae145c40a83b1103a4bcc3fa8838acdb120c2c05357a6ae1f1a434c8690f8959ae077911b0e421c8c29c94b0acd3174435756678db20b6488354db8be6536ab32c68b2b1d598e40e8580a26744cc2c056618c3218eab2fc5c90d5d59769ca83a50425) (ReplayFast.packedGroup 6 0x5eac167976106aa0d6c19c87b114fa2a3453c94ed2ec229043d8d7ab059e0d541ad97b316320d6c1aa82cf2f565ecc596835b06aa0b3cbd597b306721ec458e57b3a2165ecc410911d22da1dbc63557b3829a327463d82dd1d695ec609a8e86af570dec39f82cf2ec20d541ad97ab1516326c88e8cd2af570b3cbb0835506b60ce4bd58a7d151a4ba443687bb21f22904b8b97afa27a099caa157ab86b60d54bd58c9d2f5b1b74885881f21f2587abd5c519059e0ce49e142cf86b20b3c208c73f19150b3e1ac976114f614641ad8c8d06aa31f4370856906722c6c167857f0326139440e881f0f861e0487c914f035644f437e81370d021044643964719055ea6325871caf4753841425363848e4d8c12857a186520e02a76c1930dc253b26d1c1571b455e76241864b1bb51ec635b87b124015e6e32591eaa20b0d0ca259104ad8704d48e756b984563e0a2c7d6052f0a16ec2c756538dc24b0a869d1b7033e558c37790d2a26b002410947b18f6205341349134ac871b0c13e82d09f033e04b5755eb816e5abc80a81aea22359ac88851db864e0d5c8ed5447890e511aa93c6a927ad512e88d87f50c96121cb2950d3a0864a448698324a88f0d1422b53b788f218b436c96570c965c9442d480d901a4e9a972c85b274d115e325919f01ae115a3f9c62d09261fca961d0c30e4148fe1939736a3df0b9c09c91d8a303146c8c051bba7ca4e528b9d06d2d7144ee17091eea16f06348a05067831a4c3c85b81b69fd7130c9db4f81a02a47c20c4c18906493d56121944a9dc30aac9f9484d9f023ccc1158f54906b45340b948338f5e3faa413c28705a1204690a87d7a29a466a360c6c105051f5600b801f02ce53ea3d0c1b5103a138c2be47738956111a3b7c51926891d7e28c814d2c851a5686792d88d27007400f81a5267d1a460c691ba8beb0cec89d45d9831a05248dd45b7852209ba1f0c303060a42320a0c1c901465b0c0764001af420004768406b886248fa023c5c5258500060238eef1dd63b8413185d3007a411c109979904520a2c1528e411dd23be47418ee70b6a19d409480011de2199477982450482384c76c816d004a0864021875b0ede01ac0a083c3098a57aa000c03d0ba6084c1459047045210c482892e507c213441e184c51c2603cc348816d00021d7c4274047af423b440238ef30bb23bac77082631c82171c01485b700721804bcc828b054a3ba47418ef91dce05b426381290d2618cc3b945d9808e176470994531de51766bd08ed0872b148c8aa40479d065e847688047078e0f2c2db8ee104c6189c1ca979d1df2131c7208e131de23ba408a829d2f36103483987d7109a18bc34a43959dd60aac77c8ee91dd60a94263802f008e0f1c1e585b71dc2098c3138e411c263bc47738115104e5e6c2068398808f3bac77082632f42011c7688e410072419cbcc828b1df25ea474140479dc25e841ca8029008d0e5e40885f4808f08a42db82631da2384c11f97a31db217643d08046872b3bac77082632f420e542c585d91da2390476c8039047e5e647748e131df245cc14e8e82872b08a47758ee104c65e841ca8ed11c825e8c01c8e132f323be41cb8e828ec7202c3b143958452549c2db8ee1008e5eac41988350faa1d7c1ca840d04525e847688ed909a208fc07994471c255eae11485b70be9549e2db95270f3d5e8e7688e411cda00d4bd157a9805e18bc84351738b6e00a48b987d7109a18bc346421982520862bd3c5612f155e962e38600af47041c98c57a184c23b82bcfc01101815e762e886011ff73fec72055278faa45ce3188394a0df3b8c12f8ed696f7168c35747158e2a2dea3d0c7a10be91c5605c89f289a3031cbcd8ee11dd6134438a863e89a3390412f8ed10b9a3bac83787132a4e1342837c5cd1d065e7c9c482a51dce3ba4bce906f22e64142bcecef91d063bbc26d979caf3f3be4bc5803d1dde131c4f980b501722dea268c2ab2f321abcb5f84d127c95e7626385bb104e27cc05c9072af373fec0638e40af330aac9ca4ffb9dea098c7704da3810a3fea229c4531b455b563e4901922da5b548ce579785ce4dbabcac18d2bd95e4e82384d8af230774886566b868a59aabc7c19327df02d49f785809ff3139c2728ff8a33f1e4c43a878f0ff2035c325919e89d321b43c686e109d243dabc6c1932d9500160308004af035e04298578b807a136ab81d2cb0aae4aaa7fec1ef03da055c94a482b86820b847fe47d3826e0cf44154747a4e614322c6c345070b52cc8ac412b870a16ec1ca87d30fae2134346858d0cea04ac3a34ddbae0650ca6eacddd1bb60aec6ea5789831a562c1ba84ef0f8a1f1c88d878123a61c7a94ed29d29595e1e05a9754af0b04dc8f95783868a4772bc0c7ff0fea11d2bbfc2e72375489691286fcaa971e143c487ed10ce1bf437f85352a955df6ace853927355dee401853924cd5dde09a82e72eee06bcbbcc7810f8e0de2bbbc0fb239f0de48e78170aeeb14e40d5577381621d1c3e98398aee31aa4b23576f826e069abb6c6bb21215dae3b281aea6b315b425c8193242a1b849ac57698ac61562a6fc18d29bd5d9e8d890bcaecb067c0ab81d503995d8e0ab81d529a55d8629791c0aebf02040c2575d8d525b3abadc03502fd5d662f18604aeaf017484d5755a7ea1602ba9d61d0205)) (q (ReplayFast.packedGroup 6 0x43fa933c781229d440e37086dd133d228e19f833b2fa21aec15088a52f96226a406c64d024e24ac2b59103114a149cbe788931146064c25c926710f607748ba873d1142229c1fb86dd1019499e449819306ea56943e287c7015e02dca2590f9114222ac2ae87332cb2229c31393a4a3f71ce4a5d51038aee193415094a32e1a266c4ae90c3a18648026d1c1d51b4543a628984f0920f0764a0f8da3120d251e32688f90e7a19340938895115a005c00e800f003e23ec47c8571294653a419d97cf11ee0bd42d285a903265c14a8593a7128e1ce437a464d925643a493391030716193447e941511ee3f9c40e911b21ee1ccc48050f7867e21da326c92b21d2499c88191fb0c9a533c0a290f701de4c8640e9320a3f70cf4495848323f519360cc833d0af20dbc17a838b0b52007c4cf94150c9a50d6a5186bf1bc60a1c13d51038dba5b5c881833d033244b43c5943506e6138c0a9857f12c2207440f94a30f7243e46f182f9227a0a444a75103adae1b74297838b001e007c00e80172cde240440e833f2206446c340920129d2528c29e8de322aa237487788f6adaf533c0a2838d097e14bca50800f003e007400b943529d20cec3d4966fa8221604b6b88ed08e652ac4405435867a1e463c890f6a4cf049c44b50e9824e43a41508896a1d3049c4959267112e1b742bb852f02ae53ec874881d1052446c3e797d926d70cec1ba50e99fce15dca51852f282215dc0ab94fb0d620e2c2c096d708e650d419f90e926d61a0426c895aa86b2244a55898aa6d7055c87f868109b2060c0ea89f2a4cf15dc0939267133e229ca51895f240221cc8a99321acda24aa933c127112e24ac297857702ae53ec35894a307165054933896112b61b8419f936b1fcd499e93397df240221cc8a9966ca4cf0cec7fcc7a91fcd0a860ab94ce824f0a84093892a89d30cfc2748ff90fcd43160a69321240119364cd8997249a2582093c64d067a025c3c9887524ce1f4c09388772fbd049e86282e10fa659bc09397cf132d499e32680970f2621d419e88d310ef1b84a1a464d916a21dc933864d2fbe1b84bdd97d52fba442abefc38b132e50544cf57dd90521f3cbedc33f06e95f561c597d48c9b0e0c28a9215026e1e0c3c0916d103e4e1488597d10dc21932be8c99b12c2058cbe6464d8ad648543bf84b903261f0c1fd87810f8e1e0c401911b0f72145419f872103ea1c7c1b9864d0d665c8243bd26707160e0c007801f003a005c43b88ad120223ec0c986e1067e505447b8515228248549ac877f0f061e041fd87b92236200c3e382f90e420dcc33a864d2e430b9c2c75267ae42499c45697d111ee207cbe7910b11f1499e36e85772f76499c0b197c71259499e1c597db12b625744b0833f24ce440abedd7132dea266abddc5272f9e5ecc4cb970112b55c8645a86dd2f92145425c85a905ea169437b86f50ad6064c90a81370efe1e0c3c0911b0f8645b440f83f7270a442c4a3972113360cfca1a57218dba5f642bb86f705ea12fc293972112b225842ae833f0e4252ec32297baafb31ac435f8961067e1c7abddc5272f765c840de89612faf192c747494791ba23c447c8de30aba1a4a150c2a1128e22b439988fd2fa2207c885873911f15f461c5878121f2485489e926711ed251e1c5833d2fa21ce44a397d323ba5f564cc941513255f4e1c5800f003e007400b806f282a233a4a3c09701de20743e98946afa31ce4b37c199067a45dc04b878d21f21e041c588cb242a44f44c992678d024132150c739054245c628a88b5242a1e0440f857f1265251e7f388ca85430a84496493d85d60de2150c6bb0aea0dbc1c594150a4253ecb9081450e721364be886810d5224f436e913d0542219409a91532216251249ec9472cde4dbc4cc42a18542257449e851905ce45c42bf42a1adea0b844a282a10f5a499abe8c38b001e007c00e8017292e232cb7a806caf9f0e2ca4b57cd8d7e5eeabe5c5272e415f2628a9546af8f148435f94faaf8b1484be1c6a909b15f0635d93e322c55efe3548f46a67f15dc0cf933eaf7b4f8cab14f478a46136274dce951d360a3c1498f46af7715c429394fa8423091410857b38d7e5c862bb816329f5484e2a785490a193da628b921280ff02fc03f81249cab395412f8f68a5534fd42be47c1835603fc0c592a88e931d243e056838ac64552a54c117018d527e05d80b5146150c605d94a8a70741748ab5313853616f23f5c3b107261faa2dad10b026a4c4a272c5d12d050d6e152830729f90b3e1be97bb0e860d541ac835b06720b3c6448c9919a21adc9c19270859f5eec167835506b20d6c19c943109ca27e4bdb8b2c89cb5eec19c835b06b20d54167943109ca5ecc4f444e5af760ce41ad835906aa0b3ca1884e516361adcb90949f1481139624d86dd0ad2064c2c0881d103e1ee488d944b0f0243e4b8b81f5240249c4390937b23e244f437e86751232139435a8647016216d440987e6a86327ac63e8c9d09361adca1857bb8e860b3c1aa835906b61cfc64d8ccf19a627dc645920110e6454c7f0949f15155ee639f8cd2af6f126cbc75383a70621b2bdad1f11971106e3f6841aaf674474a4f89a4af57447454547b18afe138493842cf859e0d543a18c9906b232241ad8cd10f6253b6900886d21f21b84b0f47b1859e1d0c39f8cce859f) (q (ReplayFast.packedGroup 6 0x3b3a704c5a50b52167c2cb94889c0f18ec2204e03826e42b44ca4ddb88f64c6a6dbd349242926168a7878910ce44f24c1c6e1067e192c9614475a7ce4b8423a43cf890650cc4109019103e1fa428b83b107ee0e4c1e792da91f31b748fd48c5a1ce595a424c1dd1091113e1b196f6824f049c492873b089d1f86079800f002e257cbd9852b011e260c25a8e2a89cf1cfc47e444f9256139c47c84850fc2113c4629331130a5e3c456498591f224ac22784e7090a2614bc78892930b23e449587e1089e139c4628485001e007c00e80171b862614bc7806c930b23e449584e7090a15dc0b197c7116a492c40f8781229e04dc4964983914e01944c348f9889e1f8449584e7118a23e43f0844f09ce26144c197b312b9261645288cb01e6003c00e80170a4214ac4c9808f130a04dc03280c1016a38224c1c7e11196113c273812712f224ac46280f305ea003c2d4801f003a0adc1a48289059e260c06080b506fe39124c1c2b70b3e005c7d98fb70576089c7b048f98fc2139c49588f925fe1e4c43a8982918b22ac4cd84851b6e234a273c44f0fc224ac27388c51156266c46984831b6f492ca4e881f129e1e048a78941871604dcbe28996918b1cec46242959d363a5414882951d2d231627381271302113c093889d0fc225e449588bd118a25cc295910b103e1e0487c89410e6625f24a0c38b229e44f409b868109b225da462c38b08fa36dca4e85212f862502273c44f0fc2049c49586e109ce25e444e8519118a23a46ed8e0712a9376e2bb897902c65eccbe3852b12e611f445e8db792ee064c09b90cd24952316227812709ce36dc44e44e7a042231470184e70e321f8449585a50b3e194c6ed8885110221f40b197b30aee120c32597c70a5627cc25a81371d9d376e46d891b0aee058ca0497c7019a120c3258ddb1259408627388c512561b8428c8e078d6e0d249e54e0389ce36de1a58199242e1e4c43a88771255260e1a5887689cf225c227c4e71306113c1678db6889f1f8422784e712564084701844f2042381c3f084e71256440c446887d23fe2242881d2d90f2621d490096751335380e47c88811c062402810c73b1305395672a8f309c0f0d1c1a489009307049c49587e1089e139c445898311d2055cb9c89791c0712146e1d6452401260e4bc83472ce9113e273852f0fc2049c495801d002e113c445895529465ecc47480e903da51a232ec08b0c0652da227c92b0fc2139c4c1844f12ba2214242800f0b4a007c00e859f002e440ca74873b03ae055c4b086532042192c25a8f1e889f14bc495838b001e0e3c2d284bf071a00742cf8597002e5284a5197b30a7a03a439f865d018218ec22484b3298a381c6e1844f1c0536de00e801703ae055c07581d09307139c29787e1125612fc1c68983111a257424394a12f6636dc4cd88f90672115a4c1c4e70a5e24ac007801f003a005c4c18db7110a121c88194e90e76075c0ab92df03a2258402e80cd0c965b24aa75103acea0d2c39d89609b6f16942d4859f0b2e056c35f942705a9260e1be83391256003c00f801d002e44ac4429675059e53a24a3d2f3264d23ee14c8efa91930e2c007801f003a005c47b941511f523163f0893289cf231427387e11b6e266a462c9472641139e4a3885b103a1f84495812709ce078429791030af6533446283f71192056cbd991a711da47fc45f48c992ae52f44ac48c5a402120ca19864b0af6500c1fb89831192231485688be930747fcb108983010e52f4b5a873f1801260e1c58983282a261a881c73f2c4226624a3c7e10a5e24ac88d89471b6e266c900887712ba0d2cbd988f89b6f24ac09387e10e76139a4a3c92b128e446c297920110ee0d2c48d97b311b5251e3f0892b024e139c4a394bd0e76262ca08881f21f21cfcb10899e928f1f84495812709ce1cfc39d84831322267c88188d30326479c9d384dd26fd139e4bc84e712fa251c4b994bd12ea0fdca6687331301251e4bc838b09ce25f4a0a8db701de446c8fe894711d147f629797b302ae255490097389b6f25e423e943712ed251e96c933112aa056cb9c44e792f2139c4ba94bd12e6145c23e88bd1b6e23a44a392f323f936de36e852f1b6d47f696c912b12a9251e0ea857d11d2207407792d912aa056c8fe973889cf25e417a83f7117a064c972894703aa548c474881d01de4c8c96c84e712aa4c9ca3694a2a5cb1b7426e91fba3ce4b924a3c4770dba14bc4a388e91b6f5ecc0ab89552e720d249c6494787ee548c40e80ef26464b646db94a312a920360ee91748fc3049c37ac74312491a4e46989970fc2262a326d7cf12ed13a639c8980824f049c32684e90d261cf445346938d2613a4326857129461cf44af4693901a59644a344e98c9a2034093892b09d21bdc2b882f5097e007c00e8693114215740d291fa8d274edc39c88aa89d31934406894712561a4c2b894a305ea007c00e81a50e721b7437b857103320bd42b584bf297625842ae84e907ee2562349c64d101a251c495869302a6066419e95812d4a2314a0f887c8d271b740cc856b07ee1a4c45b878d1fd11a4e37b857105ea16942d487390dea50d42ad8692a86b4edc4cb464d824e1934452852f101a251c1b782f50b5212fc00f838d2cb22574a509434acb3066419e88a382a6562a406c64d024e228c40653a58d16) (ReplayFast.packedGroup 6 0x24741e7873b0d7624ac9f19317067211dc2c088290f9e0dd449243cf9256236c1e784770b022074492967f12750fee0439022879f24ec2d485970b4a167c495946f0e7e52221c1c2391c3903460c6918480db018403680d081ff20a43b580fe81a324ac44184850af20e2c1c684b301a21bdc1c180d711e2232439983cf2866240447688230c9614ac1f48841266d0e0e06883fb0af212cc00b801d01d224ac44184850b4a167c39986531cfe192c480899103da376a068c3fb0af212cc00b801d01d224ac4418485024e16942cb8639070611d435d80d11cfa11f4b3a84590672556223ec8f10c5a23f223ac5790e890fee2bc84b3002e0074074892b110616942cf873f0e76194c1fd80d711e22404a3788fc87f712147118e7e8707165c2d2863912ce25b447380d70c5a39f2036c061070601b439f8e0880db249403083fb0a7a24ac44184850af2003c2d2801d0b3e030c03684b30ca611f42c0881d08ea25641a1944a88eb121423a88b488fb003c00e80c3090a26444698475816e388c73343fb8a7a0e0c4958883090a15e41c5838d0d761ccc15091630966263c45386450a3211d4983866d130e17bc29583e8870714f437b857907060fecbe0874487f7007400b88ac870715e4259892b110612142d2859f07061cec32983fb1322192c7d043fba8de4e3c05b88d287070e0c495897528de5f044c04383870615e41b781ee87071bdc2bc82a129b21d12037c157003a005c037434f8a560fba095c99129ca2562036c577221a528c0f7406188fa220c495847d0af20184036812b069e0e0c1fd88d31c461e821fdc3831256192c22c438380da236a1a7c73b03d905de35b8892825724ac03680d1002e11f400e80e90b3e3704a5182271cd6236c48d8e6f057a59d2068c0d711b501b629e806d125501be07594d280db0e3c25f94d5126e0a8449d84850b02207488d85770a5e055ca7d86b10db25ea2030c89700c211f400b853d00de00747b08519125612142bc857d001e440c23e8017011e12d4036892d01a222fc06ac0651c5503460a6882122da207c3c0881d223604dc8c0938512e6474c39d8905131501b6007801f003a005c4ab806d12b6019409b8e1080c3146449584850af214f4037852b2f6605dc2be882122da207c80e881d223616942cf847d03de1cec329835506de440c1e1838f097e53540d8840d024e0e2c457944b0c965b2406680d501a24a540a2834f119e380c4ca87e11d9605ccb02876f120a018429c812a869f192c28c8383001e007c00e80170db24a8c48294070d6a1acc036887912b60d3c1fd96050d0e5852457c5190716265c4698961026e58140a691c90d0205ccb28890a915b0d5407593c482ef01bc29597b3071e12fc29e94d50a3224ac242838b001e007c1c6801d002e440c2be881d1042446c8b6883911ae233c036814d0ebe22bc30183ef00ba05dc17088bd0e7622b446948d78a5614641c5838d026e380c4ad814d0ebe242430183ef00ba05dc17089770e762504456c64b0d6e4a8a41cc92b2f824f8c7118e8e80df14f423e85791256007400b80e9220607a441c852b00de22b447b813711ae371435d97bd0fa901be28c84850afa2074077838b001e007c00e801701ae40840a4963f258a39c473486450672063403784c70c9639e446986cb262d20e628c84850afa2074077800f0af207a400b808f129e05249628839031a22fa4a7c8ed115a23dc474c06511d1241632586b70e3923a609b8e0e9127192c94e447d88fa14f6093891c89cf0d0c9ee447d912611f4a51853d02b614bc1c5838f11d244aa23ec92b08fa22d4b36881f0f02440c0c6892d237e225a23ec905129e224c49588ad09ce11f444a910311ee04dc46bc901125616942cf86532fad11f629794bd24864bbc476805d11ae145c23e941110424064899c5f323d1139e482889322662414456889309ce078444a91030a3223dca6b813724f62374340932ea26715e41c5838f03d614bca51815b0a7a23a671281849127253c495800f003e007400b88e92266120c469806d069a1adc8be86d92716145c449517da9025f4a899c8e9129e24ac899917d031a25844cf97df249a0d0439f8980a2fb0e2c8fe895f22fa192ca0a89552222256a8fed1a1103a59b28bec73f12bd44ce474818d129e24ec8b4891a91d3253c482892b001e007c00e8017120253a435b913311d2139c32592a310e6454c885857b112a52f44765133868644cca5e88ed076211f4a08881d0fea446c9ee494f920a253c46d5133915a2254881814d05c24d9c47b5103871643362b094a4929f1cec49593e32ac6249445a891b1fde120c89949059256440cbe0910d12360e3c25f94d5120a22d42d285a90b3e165c4a790cd2911253e4c094d906aa45f44558145128220dc16e894f064e0e02866c6b70db22494a6c88972216207488d8e230e39224e45f8519297a224a482d10d12360e3c25f94d51c122414b89893a920b0e3c25f94d5221a38248668da3297a42cc19c893b27861b64883851705be2412881c5a50b3e440c35d865722c547ee09b9384a207076c2bc838f097e53543a250cd914e59b444d88ab103a446ca724941826a25044a750218292035c242968b2c1d1e860c6848501ae5a2cb0c87a09ec303ac8db4e9b8d621c7274bc787229d3a567478e458b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec23494e5096e5354a44465d92662494030857312b624b47f3881d105203bc3e788b512be528c32e891b12063fbc8f188db06860a8449d495f92b624b445a889703de04dc741495b9266220c492849b0b0220a43e7895b10030e2ca0a89371106003c2d2801d0b2e22d488181ef125218e4061880092b701842b994a30cba246c481895785be0de2489c9331106126c48985810a562494441838b071a007400b88290f9e1dac4ab80cd01ce040cbd9805d1236532c1f791e30c06240a4abc81f21f201842d285a90b3e165c473900712524e9c3999488922724cc493857b103e20a487c87cf1226255c49649598a5e5d4a4abc92500c215cc1ba94cb294645c444b4913871650542908937274e44f449486810ac24552242c061071e0e3423580e111b6167c2cb85a5126611a432a80cd071624dc70388b50a8a1584496851129ae4a044898153090a246a4aac061094218b4494495190462104335494f8b0224ca4a2c34525352506017908692570d84b69490b83b64fa22d8c0290b611c96248872489d71444275407f895601fa484c5152f09241e28e9094914f16fc45348fd846e4c4a1adc8ed06b523ee309915691ef1454b0248f1806a5af2476c2a52d59239ea5c806091af3af403043a58ac20e92465d0650b36423a1fcc38907f12326327918a917f1594af348bd890e4b5a45cc5612cb922de2b9958483ef124c0fb48af834640f2456c34528cd229e0188398914b4e1c113805720d9228624896ba8fdb1fb429b85352b7647c23f6c0b7083a4a9c3f6853910c61bf244fc18d2b292276ac5837509c658ea44dc1992bd9224e019931891231bc4976488f84ca097c7b6488b8066027c08a80c0910f3b84bc943a38e5e5d121cfc3a3073e159a1d3c561074d1d367d782c31f81196e2dd874c846b08d432d8f51046b221c71382351f05221e11982311c5908be443822f1e5a08cc79a48879e4a3d4411c8f56845f08bcb5c48858aee156428081cc90fb164c5bd4879852623ea41ccf191e023b9484f8ede901b464c28591628fc30d5407093c48f43021484d478f89064c1cb1946f58a5e075c96f41a78a2243d2059c0b30276069a349c6d92b79040605a81008c9b0aa426d44eb826e49ea274cffd278912161af86ef04e2169400e92fc80c3018446d84850d2613ac37a84e889d712143a184850c9a1574349892b12ea11e434984850c9a156c4bb88bd031a24ac2b5855f12fa1b642ae897507ee22dc43687f70c9641e427592a28c9b1c64349848500c224ac2d2801d0b3e005c37a86530c961934074888b01ae121c73b464d8a4e15c43c7864d29464794a0f895512e65bc44ba478f87160e3c1c6847308f211fc2c489750fc225ca326c64b0c9a227445e81371d291bd63a184848d271e3c24285710f42528c1b780611256169400e8597002e1bd434980e911221cf406b8487133e20344c886390c5a39f42c38e74901b2244455800f002e2034254898b011e01942c38e0c901b079c73946938b4a165c3498991297e1cf431d4693915611e440684af2f9e1a4a406c40d115616942cb873d133e18e4469862d12823b323c7c92b288e220c4958345090a1e84be681450f1e0d1499388b48f1f192c293838b071e0e343c787930ff221d49d6872109d61b649ee847308f211fc39e898f130e45d42ae87e19c4a0faa3d0c7a11235115e2438456837306340dc47a1890a1bd449d88b50b4a16a42cf85971fde1e4c43a94e50e7a522237ac739090901b6243919e80c3018403689328257000477a406f81723992036c06f03b25f3c29397b3025601b4030892b0b4a167c39c86530f42192c37a888513e621ec43e83430d6e0b840a692930e451bd632581d9090e391444b86f5117204dc4ad43cf879e0de23d0d7cf2fa2234c4cb88ab128214f628a812785c2565c9c2406f825601b403081270e7a14f43d0873912e25f4403788ab05c205343f0933f0dae234c1bc83cf2f751f864cf800f0b4a00742cb855d11a6030c31c880113211e8639e85272f66049c3d0896d2d5225423d0c7190a7a1cf429397b3125616942cf806f0ca61e844af86f5114d1e8600780172e4e1e84914808f0c96121c1c58f1b1c361f8444d889f06860f2ca2591ea8fc3019437a89568f4322844ac86f585c2441229ec73d0a4e5ecc0938887110a223c037887b0e725c4c448412b80da04ac3a1812712ca14f4037889d117a5f3c4bb8137107114f6445892b090e076444e97cf117a25dc09b892b0b4a167c39c85871302194c3258ece825701844bc806111961cec4cd806d111a24ac00785a5003a167c06080b50ca6192c72e406d80c201b437a893280db0184093892b00da04ac242873d276e24da242c061126504ae1c784bf025607740ea896b131a229488188cb29aa53244c98999026e1b648789713128a3f4c4ae412b92661c64293873d22ea5ecc4c7895902560d0c43a87cf2e2622848f1890688fb149c40643cfa6da1f22030c3cf00c201b629e97c11275018629e806100da0f3c494892b08ee0fdc242847d0d6e192ca92447d88ee11f448d448588ee11f419c87a112360d0c24247a188ee4f148598897019a14642be96e5103912160ed892488fb15dc1c5910d2f663f4c8db94a3022214842958913112e22d44968927026a3b2222cd6c92cc50f3e0308929024e) (ReplayFast.packedGroup 6 0xce40e186c7042a056caed86e306de0cc437685570a9e15d429794a30bea5284a9690c1030a07540e988511ffe16b44b282110b861ca4b73845f1f9d084610886d48e4f1b540c2821184220c522fac6ef0dd61b1c0ad854f0aea14bc39c952d030a07b44288085289d085689581c3842a1b8c377836f06621bac1418339038617d464381c30dae209c37186ef06de0cc43758283067217d439c90ef1911085635d86e30dde0dbc19886eb05060ce40e185f50dda150c290821522aa0e2c48b86d50b664b9c83142158dc61bbc1b78331104e1bac141895503860ce42fa82150d022c6c53d819326be44f2161c38b2949085648b82150542239210ac6a50e721a0429086bb0672155c2a7857522ca25dc0ab81cd03aa484c2f185e9076e0eec25a8fcf0c4e1bfc432915319124de44f441c392be0ce44bb81c30aae074c0ab82d90dde1b8c1b783311d6e2c7409a8a7c8387257c16c86ef0dd60a0c371836f0662070c10a82c28387257c16c896712d625dc4bc81c30dc61bbc1b783310dd61bb42ab85530a9e150c2ba87270ff653ec7ad81fb10a242044ba85ac92f31bbc371836f06623c12161cfad05863d6a4bbc6ef2b6d25d635293fc92d7209c37786d70e7225ac8778c9892e74d5c1bc496b8dde325a4b3c4fb0aae0ce44b381cd0dde209c29086d70b0a25ac5ad90ef16b125ae28794d7192d259e377882712aa148428786d715e643d45f2495f8dde31f24aac6ef2ba5119636b854321f2119437d494f867a0d0468d4935a0c61744b5f482792aa209c4a786ef0dc60dbc19887290dc62ed43778c9b067a063400789350dd61bb436b872b1f6e3f1c16c82e719162a2c363873925ce056c6678fc52d96198c2c04955904e1bbc371836f06622ed43718c2105ca255419e872b1f6d256e93387c692a31ce40f548278dde1b8c1b783310dd61bb42ab895112b61b1c0b1836303a6257c2bc96d912ce07bc070810900c24e644b5820b0016209a4b5c6c70dd61bb4aed82d5043a16b44b2888292cf1bbc376895b06c6155c0b181d32db21b1caed86e306de0cc4375896705aa0b4410e8fff003e16b44b2909b12064e5a4b3c6c70a9e15d416a8053044614bc42849658b9a172418a495f92a2253c37786e306de0cc44af4961ab7e18fa4afc6e3199e076454582e7026a3ada4adc6ef0dc6256c16c86eb05060dbc1988c9b04d23eb24adc6e3191525464a889558dc61bbc64d49518dde1bac2ab92cb0506253c371836f0662254477e826912aa1cac0e64955828a055c55582e71d69254637786eb0aae4b2c14186e306de0cc477e82690e7235123dec7b90f891a5634a87bc929f1b8c595493b9ee60bdc7b344198986106249bd2d12f3524ce8b982d4925b52c49384929838a04440f6492789fe1404168492598460d345ca47138e264a2248ed3fd0b59246e30989138b921c1c31d4903847e513a474c1c503d522d62e886d48b630f2c2d848978c26195a25fc033097e130c04d95a889eb13cc27a48839f26394c1318f66907356c47c2414188d205041fe48018c5a300a37ac5910b26195232ec5132345165e2cb8493091e28aa2cbca2709363652231c18d29b90ff62b984fd08c6156218acfbf07fa3a6414d8ec681cf004c00c80e686270c5418944a3a9e6395a242d6250af9030e7288f2d04be3d9200bc19f2659003e00787390909003e0308485071a0e3c2d2859f0caa11a4251892711ae220c00b800f0b2e225c047806500c2127c4948883001e007445a80c3016e382a2cbc48511ae01841c6838f0b4a167c32a8469093e24a44418017003a239c073800f03b222d406180b71c811216030838f0b4a0e342cf89330cba1bd449284850caa239c49d8469019a038425288db124e59dcaf444858e6624dc32e893300c20e3c1c6848511b603848b0847108d6249c322847312aa2544a0744858dea249432e893300c20e3c1c68801124e12542cb89290942121423588b5123a033419e94928b2f165c2d28933126e197437a89251002249c24a940f1046210440f90f9103a03bc030838f071a10349d3862d0c72247441c88e908e2191433548e980c2033423095df2ac6246a41cc06107160e3c1c6846b08d23c747ec8645021a199c1e58e38900301841c788388deb19744998061071e1bd446d88011073129494794ab019a225c28c8149250222d2400c6f511b619742cf85a5126601841c7838d124e145c39d865511ce24ec234811110024d0c998891b123a0d4cbd048018b3e1694499892700c219741c6838f0e76195423484a1125215ec40f90f9127624dc39bc62d2cad1bd632e8061071e16942d4801f071a00742cf8597002e03840ed9409059e11c423588e7278a089c14484a10e6e097449b941712aa20e232ec65d1206200447480cd1266220c493857b10521dac24d81032c22017437a88969207197400e801701ce23a639d88e6900324cc441849b00c20e2c1c6852b1002033445a894f2eaa20a405b876b1252040c24e93a2900324cc441865d00c2239c80389292d5e208c4208737126e01841c7838d08e2401c322926b1251197632e892d116a240c400465d8cba249c441800f002e22d44818897011e07bc47449038b3e165c2d285a91266249432e89270af6207488d80ef122624740308573071e12fc1c694a312363fbc46d82a10caa)) (q (ReplayFast.packedGroup 6 0x3ad475e8ea505263dc275ec299051a3a8a75acf2d1e563a4a74ac01900160302747d59d202a548a14fc29f1d4939fe2c985952492097273ec5d10c0139e612090de9cef00d41054e7584c23aaa738d4af1ec939be8d984709cd70dfc77a4e69a89e490a733c5f323ed0f5696383d49ccb1d0c60f4e5d89364fd47f04e578aba55e2722ce4505993946834956304e239162f58c429c731b1c0b182d52e0650ac0e84e2d893619ba711c59d20f538767828ed705323a22630c8650f0e06ba4f1c49b091e278a621c22104461b1cb494c4189364dfa61acfb71e920a6475f4c31982630541a48c22924b24946094c2983c201ec0bf4c2782b258aa612c2790cfd26462b084da92873e0c11b8f349137149c2c447bbae3248022fac5f517291e469d3848f26191a5619d91950f7a0dc22facc13182a06c43c886f70bea1cec3dd86dd031a1a5461847bb831a1eec8b48c648f77063496c91690f1a03bc87c881d1fce4e9c630977118b51e4637b85f51616066439d9169162d17d63c883330be91e4661d8c33186a0cf444d45f58bea054c3dd8b0b161a0d1c3c847bb9322311462683471fde1e343dd971704ce43e44a14991831a264461f83411fde03bc926881d18861604bb8848f188126460c686dd068e4b643c687bb21f25ebc17c4943aa8644f22fac5f5184e3094b2c8c288beb17d470e89428beb30ec4a18e1d186630d436e8f3b067a26448ac85f50f72138c0a78ff520a65a124a1c94316153876b949101187d30c68b48c309c230ea426c4e0fa0fa27ba706c1e125e1382e645873319193826249862d0839381e003820726c5380e16783809bb70ffc9074dc1891e43426cad1d30df92dee044926896633ec40bf46dbab2a0dd4bc3818b1661182636d86090df92d66290886a966303349274a9182060dd406683391035291e523909a81ff03fca194a4782fe055c0f64a2b903e5aba513c4c70df127be377832484bf3cdc7b6825f1cb5267e1ba87c50f9a446c8a987b09337124c05b862d083a47c24cbd2051fcd265612d80ab04b2068c2ac431d86020c74a99488f9cb2223c799499384b222bc12d499183320cf4ae8498f8a3640648b692b107a1005e1b08016931b0294075498b996a0d145d54987891e294a4bac59128e51a5e34b867e92cf329c5d98c771992322485d8b2892ab47bc63b49538ac2466249fc5210a19231e17397b08913122424a8cac8913122424889ee901f14ac1f5441d8a6e14e4912841c8eeb064cac445f583264c9c833878d051e231a161d319000e203a134c49b04d1007e39d801e84df123c9bf93a684d31604232881e803f24fc3ba8955003e1bac37186ef066225d44b3873904de0adc1418ca70e5609a49d086d7034e1cac7d987290a5e154c77e8ca508ca207c7d685810afe0af423985171eb20b0c5f68483262a2fc2161c1fb0a860b0c297854f0aea055c0ea88512c5e4ab48b2426f8e561ce44b389750a5e1aec37186ef066224fc3ba89550326007c37586ed0a9e15d44a9826f02b6528ca50912b0bea54b40ea81850bda08448b286810d4a44f443291530f0e47846c3937913e509be36b8d27034e34942a98465103e16042bd8473091e347c1378d2092f3145cb4249778a22489a4bac73912aa259c49f801f194e3cec53f496b88ca4eea4b3c01f18d9259609e81351589257e8f8862d016e54124aac01f0e761bbc647493f8e7624fa4a1caeb22022c2242fc49510bd24fe00f8b1e91cb04e45b34899833256e23bac6e3003e1cec6544695868e1a548ca45f58bea44aa137d73d2512134a0e1c1e102b6469a094d59d19f9007e371801f18f2007c3778557038609bc094872b248e075458c8c6b18d2279c22fc33b08be143e3e3837488bf064c3c0959482531bbc00f81c30252070c00f873908be2e8c37796a719aa226c66e445f83861bbc00f8b31165e2bbc0cc88a284df070c00f8c69003e09bc1708a7884df1bbc00f873904de117c3ba8a9b26ea465c893850f0f8e119454c47758dde007c39c826f08be5bd463b445f9522339c170912484df0cec6354129a10a55945dd402b825200ac3ba826e83871bbc00f81c30672117c2a187392e82239444c893f058645c44a148e5803e1bbc4728951aafe2e8a472c6c706721bac377952d0e721ca422f86e306de0cc42ab85530a864b2c0b181d303de0b440708111021204347ff800b11ca148429586d325ee18fc7e748e58dd61bb42a7857510a245cc2d690652eda1744b26445f8d8e1b8c377836f06621bac2ab854f0aea14bc0ad912b29424304a9685f525d63ffc42881d503a6002c394845f2ac2419222fc57529461bac37694f10a9e14bc0ad88512942016404883c125ce117c2e1cf911f1e08563318f9483871cac37186ef06de0cc47c5401f8dc61bbc1b78331003e1cac7c5401f8aae070c00f92cb042a1b8c377836f06623a242e181350dde296419e8a7c8b870dbc2ab81c3003e4b2c10a86e30dde0cc42e1882785ce3c123fdc13914a5170e523833d1479007e10a81c30d8e0ce437186ef06de0cc437586ed0aae170c3fd816303a6576ca9682d1043a3ffc00f873922ca4b9c0f7896502221ca47e745c38b861fee1b7821512a1170e39c83390aae070c0b181d3042a1b8c377836f06621bb40f796d9021242fc7ff800b04164e6210ac6ef0dd6) (q (ReplayFast.packedGroup 6 0x414e09a8ecaa07b34fc41f8db0a0470d641c04e8b8e863a2a810d61f2ada52523b2c1af0eca04127fec85b2c3d3f3e1be8f8a9f83587c8d895949d1710345ceccc9164e051e0a38b9d1d163f3c7e090211ffa3fd44f9836302ae1b1c9bc881f199643e489e86811ea91ef63de82f89feb0d8c0ab86c72bb607547fa81d101c20182810c7331ffb32947fe8fff83aa44aa7fec9f31f7e0cfc6664f558a5e1b540c28f5505a93fd61b181d5204e01ec9214fc1828e3a2c6438ca506763f047e7976117393f8605a95a49fb3022c5234fcf9762051c7458fad19493f1e1ba86dd237a587a7e2c6dd26c2587a7e0c9f31f7f1ea49bc4faf8a86154c2214fad867a064caf64e8b8e76051c5ce90d91d162ec27b0c4a108893a2e8ff8ccc9b37021ca614c39903a446c370833f0e3e1ac4bc64bd7832656525cec14717ae30e4543910b103e43e43998b9c98732a1c88588290f9e3294bed8ccc97af2f5c0a3402b903a207c3dc878121f200aa5ebca872216207c87c873f173b58846654147828e2c9a548c1d5221922762bc81b103da44aa3d8c05d01022a420a3c147192d1d261b190c10a5e1b1c0ab801f2d62191433685ef0daa41247f980cd2ea5051e0a38cb90e9222743d8815b0a5e2ec488691b703aa27cc066899f89362f5c9bc47b18af214bc3d88ca5133e2e744f98bb12c6a055c1b084e926f203345ebc8290ed65d4a5ced61b1761267e666899f19951ec63d885790aca1ba419586a31bc240046528b9d1b3627cc05a8eeb1bbe394c0f6819f21192e763518565065640046f086e91bbe3bac5ce89f303da02d40cf908d1ca52e761958f7d1f5a2f5c16f8b9c933f3d844cf4bd7aec22f5a3d8cfaf194a1ec46cd8e8a8f631ec45d8961b13e631d461c88249f6b1a049364fb3990e599c66547b1999a31d47b08c3906e61f143e6911b22a61ec46654fb185b220927d7cfaf1d1632927d7cbb11f5b055c0ea8fed1dd60c047b4c70f025530e617282d918713d861a18c869d1727cc63a882505b2321a6cdcda3176122763a4889d028d302e98587cc916b171c45a474f80ba1d3a393c52f21f21c9a44ec89d1b36471c8e28c0a9b37329464383412f2923ce1a28374913b23cc35f815b0a5e06c42bc889d2ac60d7c16a85eb225607b4684ccf3289e061244ec8f318ea3294297818d199a25141a29707113a30744f98cf3810a4882605cca511eb3334a6f8cca91e7329463a9729190d231e24d93ee8e93051c3a4912b131e07844f9815b06a6445c29786bf0e7e0dfc24d8581103e43e463a8ccb0e4f42f434087268e9f17cc7b44749931e53645d8873f06a306349c0912d0db2332a0bac2db2b5d051e5938c971ec22a1c3a78579028e44348db8fd31f5d051e3a78a871ec2231c0a38fad199a558c1af974104e254bc88588231082207c87c86bf1996003c7288d9b0daa052e340958e828f15e47b081eb0e9e2a1c28c82b71f5a302c1af910b103e1e046798c75221620848b6881f0f02146409a82e71d1606bc0ba920b23b206a41a88023028e052c47a88f303221d22679ccf301a22fca605cd8b1816342417385d8918f15e4463910d236e47547d7c1ef01c2044463a8ca5198204d417384831d71231e8e2857903d61ccc7d68d8b118e34227d6cca52f062ec27b6c4832d913d8639f8f608e9f1d3c5438f611ed93e2635d87309edb3db46434d9b8c8a17bc36785ff0c0619b489093291b353dc605e91f49edb442c41487cf1ea232927b2c50925293d865438f599eb2263a7add5950a72587a7acd10b103e43e46658f578db2587a4c7c73b19991f860ed87e08e9f32e439f874f190e442c41487cf131e3d461708378931f263c3998d8a931f442c41487cf194a0b84419c34306ed1d3e553874f0e662b8a3a7cac50d6e0d0c1ba87c50f9a446c8a98723275a15ec3228acf2c262b6a34aca87190e442c410916d0ede31d2344c64b28391a1605a81ae82670de43e587670f9245b40328f51233a05c4082898f0be2051c0a581332ee5181e16c833b26ea465c27184e110661f120cbc6dd0d2900ae0c99717227a453c9bd91df005506560a483450db25a7c342868905ce1f143e387c92212431c077966b21f245b427086b5032a065cb1e9657231e47643038041004a1d3a7a8c0652daa0de2717c23b1c5d3d2631f93fe8597452c9ff42c985920b2c8b94f37a0a2135279ad3e52579217636c910f10ba21b2299d2bf0a664b02799c51b00ce44ca4b2c52903b24b7a1fec05509fa15641fe972c91cb25944728a489e57048c01981209e533a947c482971ee13c960038011019102b62a08545015911a61c6838f08d2018278ec27720ed3c6e37496b68cff027c33f47d7a6fa083a00dc18d02921f5cbb7400d8036003278cd51f176515ae2b595408d87006400580c88cff00cc06445ab897a5da213fc5ab0d86008413f867e9dcb00047844edfae8248c403090269ce339c47964ed784063cb275fc5231d7d3b36614820a9c833b44af88e409d9755a463a4ec98066224c7da40a984ae538c05481ca9d8f0d241a68bba9d7f158c84c91bb2d05136e2b184da9d7b3a8c75782911d4939fe71e82631d55392e12c82570b2644d2476ce7f11da084a724c135269909968dd915484c30d2cb48425f84be09841328f2884c339241308e4a9d6b21442f1822e8527) (ReplayFast.packedGroup 6 0x308439991a3263e2544bca4c218e6614442bf88290f9e14bc35d8575098a34240ad81852e9a01c490b868118420dd419c90c105aa0a9c27282231bbe3ad2610cc212a2e305290bc15b2e9e3d52684d5b706e917f6b0d852f0d76131439985fd1fd2056c1af90c105aa09f4b8d8d089fd314442bf881d01de468c0c68fe918d225dc64551a39746105c5da45fd8e6617f48e3961b0a2215fc40f868121f2207407791a3031a3fa4ac78c8aa3471a04288857f103e43e4ac78bb48bfb471cb0d85110afe208c42088290f9e2074077852f0d761b5489091a3242e003c2f786bb12ae0dd448b8339262e19143368495090632042fe8c84a42f2e547f78c12a3471aec29786d50bde471cb0d86030d760dd419c93170c8a19b424a8bab2d4e32025f3c5450395065e1798be70e66468c91281968c13182490b4197832e3fd45d941978e660dbc1989227032e2f62913c1d51dd5468eb0d86bb12ce0d7cab1815b0a5e0b542f58d0892cf0dbc262896697cf0bcc5f38733234648969088ccea42f1ee40c684b90dba543499181f507121db2908cbc71931483e7448c98a3475d845d94be7a38e2f9c71cc18d114632225f3d61b17651d0637f87410cd12f1e19e8fc691470d0445147b786f249b43e34197981a2f9c0cb8bc68e4b17d46314417827a4efa179c73905e50eceab6866a85e7105c8d182f3151214442bf881f0f02269444f8a5885e7468c1b7841703de1aec544920f056e058c1b192cb221a07448578733031647dc2268e39045214442bf88290f9e207c87c8781103a15a425c837923c206ac17987b714fa2a2c4d286dd0e4a182405883b30f85483e544836f03de14442bf88290f9e483c0cf86ef06c25034288857f10521f3c53d837506f23b6615e8ed8a41747848f68370a347105c8d15181a3021264b6851f781d6014c16a51a3826e0dbc0f78e82882f1ce420b4d579ac2355cbc08d5c8eab168c32b44178eaa105c8d191f70a2215fc41487cf2416483e53d936b14f91eae19d87aaa41714442bf8823108220a43e7873314df2a2c53d86bb22c619145375209857a3d4a537c3792c66525416f8a85092a29bc93e8a80a3fb0384b1451f78eaa468c54451f59912053417088111931468e09b8515082e1c648d1910b104245b49c28e0b23d7442c40f813723d343e43c091b1a3a6587a8d1c733199e105c8a48c88a02f038480b51498c5e365609b8515270a1de4623c78121f2365220bc417188e452439991a2a2932a2420bc417188e452439991b12216207c3c092151936442c40f901d12120e4487c8781026e0d8c0b191d3237e06bc37e818b015e189c96581d323bf044422251b18e66326490a878910ce58846674f3388fe3cca8a4ccbb2216207c3c092151925311e1b187330d76058caed836f21a525b62f582d48817159c205441786de247420681370a2a0d8c39986bb02c6576c26291b1221613ac247881f10461a0493b878110820e4490a841712da55348498c4705d6482c02e90290bde4524b4751b18e66326490a878910ce4e9c667491d86c61ccc35d81632bb6434a3aac7330e721d5448e8a5923621444afb857ea36306345548341232924763aa8a59123a46c28ecc13d1d9546c654491a7a63e29e248ec91d1512468e54591718a2215fc40f90f92c4229f2744c33d031a06a43c0850e923b1aec1af9563222e5d04834864509f617ac54485110afe208c4208a8b1ca2003c48e864f2c662a123aac7390eaa3a2409b85151766442c410916d270a2e92744c36f03d604dc8b883371d1145c63aa8bb3221613ac40f86810f0248548b886bb06be445c13890691ca213ec36a895584820aca3aad34f0e7225543aa953d2d2125560c681370a2a06a43c1916d12a9467e63b868b199d1d563e98c990d760d7cab1911704e241a4ba084fb02ca17ac0078e51123a187c4f7907d216e081c3aa491da286224448e519d94f65ca453c519594f64934544477b85c21dec9c25193a5761bf28c7c6812a05462e3168668a2fb48545d345fd8bfa4ca220bd1d3035e105c242517194fa580c5d347ab8f565c5a8aac0650902040a8a5c14d05c20d0c9045135999a0d14a238cc1031a5bec1ba94dd0c8a1f1c06687812e1e5ed2899c18d067a5692896c81f0f024dec64b405b81ba016a893c36109d134062438d00a24b04d40d7510fa21620743fa93b1198144163139210a1eb34fcb898db0a03719ac41d883d0fea43e480d8204a1e35e4466450ef87fa1432868c499026542fe31f8f84a13f0b5471582431f3940f61a88ca49eb35884745d1bd06f1263e0a496a48e831a049324351964e1cfc3a08f59213e53647458cb906a227cc05b96af103e1e044c7818d0355263e4cd8c0886a3427c7ac94d91762263c1a88740931f3d644afc1e122550d461a8898e8e831d04665909f1eb21cec4af874329b240f4603495f9eb2427ca6c8e8b197244ac0f281e1180e36bc4f98493031a257a091d577024542ee00790268e831d04664509f9eb2436464b898f17621d0c8ff8cc8a12b03344504693831a1a4a847c4af08f23c7a843cccd0c9633027acc7431eb14216a8884b29eb31cfc7ac47ed8c5a124c3f6507ba21641dc40f43f98bb60fe27accf59150d41e62a98555063d3d667ac8cc8a0ef43e43c0977ca047076c811506783265672831c6d91f81)))) (q (q (ReplayFast.packedGroup 6 0x207c3c0921519353d867b0917115123d8636c81371f8e32647f3881f0f02407487c91bf035e2424b2b8537015e0e44313862d280e324c7b08c949f8f0cfc7e350db814e0f3c85bccd1151a36dc64e47518a5e45d41b784cd24de48640668339197a1d4435b8c8a8ea31d44662482b8d165a849a943cf9f8a20ac6ca83cf014e334c85b83452d222a2a85bcfc510565e441e78bb492cf063428a8966879f3f1441583cf1b2b078c89545b9a1b614c21e7c82b014e3f1446b85b910d21b64bc88a590a2a551c5d18d95172a0bac1bc83cf0f8a0514277911b222e0ce49384d958db25e4409b88d91b2a2eb431693b72cae2ebc432927d100e14c45d54d958a4e1574256862f1b2916e641580a71f8a149c8ec90b7151a063409b8515035216e461150b7814e2a340c686bf026e145485b814903521a043c1878521261b548b68803108232d42f7817312120f24ad351d9af222eda6cac515026e1afc37e922310ca1a043c3880711221b540d7890925ce02bc1c88d948b731e0c17585b89b2b1004221482b9b2a20ac6454ef7868a0634ac58145226d20ae7e2882b014e36546698ef723421f148d4c34306e9467e09e8f5a9def2ed40f184cd0cb2518c77b482b814e36546698c8b014e3f148d4919f10562a2a8d4c6b706861334a31872310de45b454591a38a2a47ea8cfc3430ef629aa6cacfc51b2a21a48c1c5272d5243ea8a4c86d21f23d5a87dcba5213b13340ee9175190a4edc6414d95814e36547f4d6a7191936562938d952ec22eda6cacfe903ba45d46ca8c8c9e3f12bc78f4d95997e18b46ca8a8ca0cb1e244339502a0372ee4b898a5a9fd32f748a48a6c9f8b029c36fc36f0e89163e36f858e9eb70b64b85477b826e14543bd4f4f816e5dac7f84eb58d1649b24adc95b06e91ef63de83749baf03340dc4dd585be4322684c5132b4130b68c187c8948f076490e4967a3de45348f049599f8a3fba4a8c49f247522760b191a8911f3fcc14247b1a3da48523d5c6c706c6526a3aac361033e0c92213c427086a156225fc01302aa4c92230d0ab27fd0bce26291d8857f3eb453e4233a1f615fa0cbc1ff03f20aca053c739014d038e2ce8754814f029c0cb82f306de038c0f682330e6644ac7f442338a2215fc40e80ef04660afc7df912b2b6d0afe1b780eb113a2722119c5110afe207407791c701d608cc24d91c70dde14442bf8823108214bc35d8fbf06724c5c322866d0bde1b54353869b174a4b54007891726523212119c7330a2215fc40e80ef1fde471c075881f21f21e047ad8bb481d727a47f789c881c7029c0cb82f301c608cc07587330936055c288857f10462104414876b104214bc35d84b9057e1d246348417191508ce0ab85110afe20a43b5836f06c213a406684bf01d71ccc4f3841713ed038e17980a7032e038c288857f10521f3c3d5888f0936055c41188410ed614bc35d88251f7e0ce40758461182608ccba987310aae5d42230c1570aea1182119c64528be19b42f782330daa08bc1558f5281d70bcc0cb80a70a2215fc41487cf01c61eac447849b0542055c3b580eb122e426c98487b0911f055c288857f104214bc35d84b9057f0adc2b48575104a3efc15c82c1057e0af419c84f1075e484c28684c309821544144940d1bad1eae0ab852f0d7615d4447837506721eac4f4446188c20b52447c375067627aa071c1570a2215fc414876b0f9e0dbc262836109d2033407184bf89362562071cfd313d2038c4ab89dc81c70d84377819f2e5e53dc1b784e90e660a840ab852f0d7615d44a88a470a1a01d404580810a7e153425f96790042038c05284b52e7e0c9422182a50c7e364c44749518d76458c2748fd920c1029e0cb82f306de029c4a881ed2256259c4a8c73312a20dbc1988c77027a3a9a4a8c95106c61ccc1b794f121a525466448d090e6630b44a84d0982ae0dbc29786bb06c21ccc8b184e91a120cdc00b4d098aea595428684672dce5e8a616cc77233e04f416c87b698430b7c16c8c2c92a335a46858d4503260cec905484b9efa48247c540a7832e0bcc1b780a703da44ac053884a909b1264081484b99125a9c5d940a7814e055c29786bb0aea0d8c3d5c2d501d6118623092ab089e153c428906488c30d8c0ab85eb2856088c0e980590aa25282075c6bb02ae0d8c16a94f1054214bc10e80eb25561bb4b20916481d753c429782a106c6430413a86bb02ae0b542ba80eb0d4e0a9c99495611bbe45ca075c6bb1ea9029e6448733014e055c35d857501d6326419d83750f8a1f1c3dc878121f2426ca268ccf229e426c19d852f2b061eacb8b8681116a099c36a8dd510965d62075c73302ae14bc35d80eb06760dd43e287c70f7243e484d8ccf0676560c3d58681048a1b52075cc99014f0a8439986bb06de067c377836122c613a4a7b972f0c8a029c5068d4508c203ac52380492d2d03ae1b086ef033e5cbca7b86bb22c60a8484e80492dba03aa230c0cd01c634ec243862f203503ae0248c3b141a4bd46978f4f01221264075803508c22132053c36106de13a439989f5199e029c60f89570fd71f1c2fec78121f23d6a053c733199e0d84377819f2e5e53dc35d9163054215d432281570a5e131484d93092abe0204b3c90611962008428680e3013614fc66184b50fd6029c2218cba832f0bcc0cb85fd2ec2) (ReplayFast.packedGroup 6 0x27a4a03929501c232121c4c36f191231dc8db910d05ce07bc07086591986192c75d41f5951a0dbc3d78cd1191a46dc88680cd03de03847f3881f0f0220743fa8c7b198e0b9c8f0848324aa4dba0e6c0a70f7a42dc409881103ea0bec7f3881f0f0248540b1836f03de04dc0e689ea85f71ec440941f58f7a029c09d8389216e204c40886a305f607d48fa481395123f9c41487cf2fb629f2408c0a702761ef41c490b70f623f9c40f8781242a31f435187d39fce207c80e890907221e0490a88290f9e04dc8e981a9035e24f429b80af182a501c8498c9519220be497d8c928f6304ec37b82c7993224c449782c6839b4de440f87811f7e06a419c818b03990e2605387b1056e04ec37b80a7058a0e223dec7bd06de07bc09d832b1dd51ef609d91d50f7a29ec053813b23aa1ef43e981370d4632247f3881f10521e0480e87cf23a606a40d78909127a14dc05783911826501c5bd8c8519020be497d8c828fa7475464647bd82761bdc05387b1058a0d0c7fc8a88858b04dc170814d106e24c449782c48f632a343d7c13705c2053441b8cd08a7b04f48a744cb97965a9c670446383261b8419f87bc879f0f3c7f3881f0f02118c90a934f17d50f3e1e78ae683eb3f9c41487cf104245b440f87810a2203cc1b781ef071207d4b8a8137242a46fc49e83390316132c29e81cc8ef71dec0c991e113f64804502477b93fa28648cf8a068d2f14441a29714870b5a9c1c28d188c93056403881868c23123ca7c46098dd21ae413c869688c73f9c41487cf157a29b419e8374879f303c3e98d6a87130e247f388290f9e0f3c55097db15590f3e7f388290f9e46a47f388290f9e4dac55e438995722b9c554833b21850bee5068db7140d0be62b2915a858f064c90a9359067e1b848a0877f0f061e043dc911b10061f1c17d861105f107d60a682e10ef620449b383431ad504ee1638fc50a4e0f3c053813b03ea326c0c98cd3067e27dcb2983752b4a51843e280b7296632f45da81d92af907d60538c9b19a60cfc1ba87b1151504ee1638fc50276118c43481f5174e0e24b868a7c87135aa40fa8c7d0d7e21a45d381630fe6324c2938571026e14540318d57182a1a0436a90930bde324403284990712161c24f893719290e266f4909f0a1a0ce41d78c2d06e907d63f986d90ada12e40c9833f2ca6560cad283750c8e192432586830d0e02c43e287b90f8607d41c488128a7b051428581732122344a231c13b058e0f3c7e389ea82770b1c7e280a70f5e118c64e813b176d118eb86853d08c6182454680631845118e2938c9d08c6182609b8a8c88c71afc8a78985151a1e0c3c08681203245b43e390930daa0de465a85ef230104ee0c984b90ade3a2419e9133027604c41ba84632b0202c43e287c701a643e430443d78bde0f5a2c7c345027a5e22163c0a7079e3f14163858f13ee334cb868bb5031a0d147f04777893e49722c7c2c71f8a0f3c05387770db2278443496a90b1e20ac5cb8ba30d16262c4b982e517292e5eb5488690db22ee43459353186625cc270851310da0b9438e8bd1172e192c6b0482ba432486c19c882b18d1163eb5488690bbe2e940ad858e9ac35acc5ea49e193c2486c43489c893c35c344f08873219e03aa3bbc2c71f8a029c3bb815b0f5e163c63d8c3313161f1cb838c229317486c0ad86bf098a30cca6b87c70a260dd44c5833926e6022c84882d10b0e379c2e7935c8b1f163c88b47eb8a1a2144b8447af879e029c4fc4777814e0f3c7e282c713f2177c7f48bb68bbf48642c7c3390fd60dd2163c0a7079e35841638a8b014e0f3c7e28d61058e04dc66989f70bbe163c33ad10d18f20b9cbbb85871d71177e1e78d61014e0b1c66981371fa6163eb798bb4858f0b1c2c789a50fe621a42ef8a791506535c61984e10a2621b454092a30c8a192cb098a848bbf3f4c52c458f8db204dc63086d92f9204dcb7989e71fa62722163ca8d026e0dbc16383371d4d0b1e09b836f1fa6079c74142c58ada12e40a685150d6e468c3bb880b06860b843d782c70bbe44ec16286750ef2407488d919f0b1e44526b0cd611d6a2a2a786c34306ea3f843e2853922f13ad66b080a719a63ad4645406385d6018c8e74eb586861dea6b0c3cf1ac21b646d696a914f604dc630c0b518c2587a6d6d6a913d13586053853c9aaf4504bbd88f68a7b323454681370a7930ce09e8eb4956b0cfc64d49e1a9ca27a2265cc3313c230ec19f8fbe879f029c1e784cb1f8a078c895836f2ec20da43ca81e306de0ccc78642df85be441a2b5cab514bd132e2658f610a4e0f3c6d68d571576064c19f856b070a29aa2b5c6e1099a077456e917521ee15ac56b4d57879e3d842658dad1aae064c90a833f0dc24d648a0877f0f061e041c487b92236200c3e382fb05f207d4308c6110cea145438f83730d6a5c826abc137079e3d842658dad014e149c6ab96f317d1355e26681dd28c235848ba86591aae423c6ae4dad9b5a3f1c53e456b8ad621b255ac4cd03ba2ad48ba93b7156536b67e381372de6149c5d38d17899a077464a9175276e324a5e6cbcd099a077468b9175276e3452265cf610a4e0f3c05390db1ada2ba43e985151822132c26681dd1b5a45d465f839308f2367c32c94631e3d436e1e780a7151a327490a878910ce58827b0c3cf21b63d845458ccf1fce)) (q (ReplayFast.packedGroup 6 0x1d5c88588290f9e24f460c4757aeda1d5c6108d368eaf442c4118841184234b424a94948e831aa4290961b199e2a2435d836122c62274377819f19765cbc3ab889d156e0de43e588410f8e43e435d91630c8a18b43a04757a242191435d976d27fa1b542f78c3312ba4044697932909161d5c69d4c3385c218b485f4ab785c20bac61d43a18742136234ac931014e1a5465c8c2d2ec22adc885881f21f2332c9d38c96956f2b843c88ab6985b029c664469599721aecb0d91630c8a332434a91b7019a03848878a868d2b3324616961b0d2930b6b0d889d19922a1c6438c21a21620a43e78f50926311f44984979a09245724b6ca8d026a31ea498d761014e24c48bd8966926324c436f840d0aee1aec61084bd0a42440c1d2896d15125dc400f897902c60d8caed96b122be1a648569329182525e6290915f0d0242b46168aab154225e45524c2d94fa181c53c4b978d02591a4b6c40d1842158429086bb2ee22e5c885881f0f0225b40c5819b035245748248135187230cc634496d803e158429084bd0d7615dc8cc8559080225b4885882122da207c87c851922be1a0461681351872337c89e8cd498735bd46354c2d8f02453c9c2926d1a352e5e2068c212ee2158429086bb172e066c8ae9049185a30ce0b192b2985b0dbc1988c3319120b8475b4b97881a3084bb8801f0ac212f435d8577233215642008b9712db058c1b196b112da195a5cbc577081a30842b084bd2ee2007c2ac84032332148435d90ad074e591c5cb8c2d186704d466e8ce7181e342a616d6db06de0cc474e8eb319120aec75b4c21814e24da609d1730f55303e1708f58972f01842bb81fb24e645ca498c9310dbd2786bb88c7a932f417431d495b828e2b7a498c36112b624c24c5c1471b5d259e206893692b703847b2901692630dbc20680a7126224de0a38cc892631aec8b186ef033e15dc25e85610ab2409405586572e7e1d542f08337054e24be29086d4906f051c6d848118722204207ed61d01f920ae27d929490271b64be4481187ea11023e9c83f14f51ebe19c911685cb308461d82e519b91dee05d8a2e8b1f02ec4f843cf801e008216fc6d905bd0bee1fa846c83eb0b9c9dc413ba46a13aa053c13b0e7a029a0e6d0ef236d060e0709762814f0bec0fa81cd014e0dbc1e7858f1fce1dec0ad818306d630e45d3931f18d5060e0e681f505f6029c1e7813b0b1e1deca7886bf1fce20a43e7881f203a1e04288800f0a5e060c09e970721d606bc8f9931f23c2474c5ca8681015e0e4429b90930daa2244a038bab0bf22ebc97d8bad0aca0be431b962c8307029c1e7877b02b63f9c40e836f17464444b3b967f0c8a0334639812f030606140f6807b02324f3a3bdc5110ef6467c98f8ba48ef72e8c36dd34318d1163e63b858f17650f3e63d8cd1263e2eda17dc1f5039a029c1e781570db61ebc7f3881f10521e043e7877b1ffe0bea3bdcfe7103e1e0440e911b06de0d9c3e9877b0936204409e919f229e31f2408cc691b8631aa3e9c15703aa074406680e12f3a502a3d7cc77193204f419f895a8db731ec6688c9d0d2f04f44cb43cf833e07340ab81f50a5e04ec05383cf0d2e3f9c414876b0db646dc54880cd0f5e1a04875813d030a432c4f347af8d7e055c1ae8f548db704ec0e681f5014e067c1e786970a225c5419c97650db51a5e63b813d233e067c37481570aee14bc1b7900919125d9427486bf13ea03347a78cbb0aca0ff46e3850c879f055c2978c7b19a23f9c41487cf0ed65c1c6118da313f2126cba8975283eb073409d80a703ea0f3c34b836f06d63f9c41487cf103a03bc35186f70f5e0e149c983748f5f0dbc1b583850f5d1a5e1e780a7027647140fa8fe7103a03bc37b86970f5d1ef61b7834328aa2e9234bcfe710521f3c1ba869728ad1ebe5db8fef1c150f3e1e781cd02ae07d47f388290f9e207c3c080a72ec21ebc17dc2fb2fb627aa3d7cc9d2f6e27e21e7c13b23aa07340fa80a72ec20f3c36dcfe710521f3c1ba868986de0ce41a184e913d2033429ec49b2f0d0f3e0ab8fe710521f3c40f878113f20bee24d86da858b1afcb8f41f582760734053836f03ea3344162836b1e320bea1c2c6bf02b63d5217dcbb319321b841c2922f0d7e056c8a342c78d6e3fda162ccd1176647141a28c89234245620fac1cd0276029c668976113ea07d464c8193067e3f820fad76113ea47547868c88839b07340fa82c51512469c52c42c583ea07341628fe710521f3c9a787b117450b1663b8967176507d609d81cd03ea029c546881306561a8c52c818d2ab646448ca41f5839a07d41628fe7269e207c3c0917c858b029c0e681f505f60f3a0fac13b039a1bdc05381f5058a0cac35182c7269e46445d243898fd60b4a163c1372de62eca0faccd1269e2eda0e6c1f5039a0b1c5448fe7103e1e0453e853d14f10b1e05381cd03ea42dc09d86f7058a0b1c7f3881f0f024854275868118fa31ac17387d3104a27aa0fac1cd014e07d41c48a891fce207c3c0881d0fea1ebc1b78a7b14f246dc88691e1019a07bc29b868901c22a123d7d19f14f10e2605381cd03ea04ec37b8137058a0e241b787af236e44340f780e11fce20a43e7881f0f0204dc8e991bf0a6e501c63987b185ce0de23d7cfe7103e1e0409b8c6905ce47848e9936f22a2209429b81450672) (q (ReplayFast.packedGroup 6 0x449c35d9163276a07bc4fa84931de11fde16f836f0fee1d12232c4bd07ea11942ac487ba3321bcc815916b25c51fde29084bd033e15dc1b786bb224e0d843779163019a5cbc322887b15b6055c150850d075e119c2f49061111a1fdc9bc849b103a1fd422a8cb68fef36846d2848708aa17f43fb4adb90f60dbc89381ef02c232ec54187c185c220920b0c3611fda05840cf86ef2e5e1aec8b191030f8121ee35d91630c8a0d840cf86ef2e5e0dbc89380cd0a4212f42bb887b02ae0a8428683af08ce17a4830888d145e259e51688c989064d942c0488d8ac25a2243dc361033e1bbcb9786bb22c60dbc89381ef1fda05140b0888d119221ec3e089ac91935e5c4f8977113cd22361b08fed02c2067c377972f0d76458c517888d0f830e942b0888511925cc216fc2df0e6633323a8d61d0f8115ae6a08d3f06e71fb40a342df93e60dbc4b38cb9016e1fb46d98daf212a449a13ac0a706de09d438c82df0a4e1cf426681dd08fa0dcc56d87510ab615ac56e86bf1842336c32c833119c52b760ee957b099a06c45e6456b83ba55ec23e84cd0e7a15ac6968add15ae30ac568456b8a4e06c4a72886d2b9e5d842b54751814e09d416f847d099a1cf43a84adb86e611f40ee84cd0e7a149c0d88adb2af6156c6608bcd0d7e30841b78331099a1c6432c81dd19b6338ea308f1499b715dc26681dd2af612f40b191731a2e0cfcb6387b92bea5c5a5e6cbcd1a3634f469b8d31067e4f6c43b4bcd9f8e2f32660d5271a252b6e26687519972332c9db8cc086e711f40ee84cd0e7a1c640d8979106e62b6cabd91830ea22b7456b8ad1155630ae1a192c895b70dccbc881dd0e7a1c640d88adb23061d4256dd18315c10dcebc8873d0a4e06c456d83732f224274645437383ba55ec23e84cd0e7a0d0c17097132a4e0dcc27687c5026a1fd46818cfd1fbe33e256dcd0523063502567c54522b92a661708c8895230b9c6344a758d7e148425e909312650b7e053827505be45ec498c7190dbd13b6aec84ec85bf0b7cbb08a8690e70b9c63a42df9992442c40f8781028e0b7c8338c968d2b0cfc64b44eda2120dcc27784e123a10b7e34a82df1522321a16fc69505be259c65c8873190e46dc06680e109d921ce498869590e60d0c16f896719723324543818318ea330434a837090e70b7c170834322a2338a16fc2df10e647546434873aec22a1c4b38cb905c20d0cb8083730a721f1c3a6c7812b390b7e4b38cb90e9a0b7c4398a7515232a445434a759f66336a439cc87236e033407090f109db442c40e87f518ea3304bcb84ed24ad0b7e3a682b710e60b7c7d98d0685bf0b7cb338c2b1b462a62439c34305c25c4c8a88dae8e9b3f4c6438d050e9a5d84570474d8686259c65c87190e9a539416f93c310e6145c8a9858108ee5d8456d8a7524fa2b3a682d7131995338e6828c47826a3d6a498d0f11a7d1d36bb08fd321ea2b7a13ac36f126209d439e84cd03ba1ce43a68cbf188e338c1988dcd1a2a32740c996c70dba479c6634d1583ba133432c94631e29344e1b7833105c23c12671c2752a4e1d32623c1dd197e1cf40cf9791191a311c54685770a4e1cf42ad819f197a0774321957b26563cdc0858e40997b12f4ae0905e988f334c170855b097a15dc9eb86a520be18b47844c218d5245723a6c275014e0fde39c8ccc84eb029c13a83f722f6333234ac47718150fde13a86de85cb123c2c0881f0fd243e43ab42758e6624c434a852107ee09d41728ff50e9a1dbc4cc910b103e43e43f4874119363cec63c476f9506324c79d8c708e9b32ec5448ccf1932064c9d388650f0e17b68c28c7685cb0fdc498869504ea0dbc19885210bda0b943a68521244e26623a6cc831926181c63842e59512368c17283790f8e32ec66790f9274e32622f6c5ed0e9a442c40f8cbd0fd243e43a0d18f156d17b63a085ed19b23cec68a45eda21620848b6876f2dea338a13ac521097a1aec2bb86a91842058c1b197c72bb614343d582d10daa17b402c87eb04ea5db42ff916507824ca4b584c219a5a14846108c471332344a696c15703aa46b2689d1c11505311ebb08a8898431aa42908c211866311c65ecc8b2dea326a623d10b103e43e43f48ab69867320cb7a8c9298431d043a6cccf19120b8464c93a7237a465a3a0cd351ab6303c6d243f78d2a1484498836f2c361d043a683f7151230844ccc48f0b02207c3f490f915161d5ea81868112b91d36377819f06c25cbc86943f787ee442c40f90f9082a1d5c34095030e991d5e885881f21f21fa42908ab70e9b382c885882122da1dbc63c44159906442c410916d0ede31c21fbc6bb22c619142908cbb07ee0b941bc87c70f961e0487c8841082a17bc36a86812a06333a20ad18b0cda19a4685841522490fde65d86ef06c2067ca0686bb22c61914b978757273e1a6435286cf049e022464482e107ee40bc4cc95fe87ef18b417083f70e9a3fcca0d47578a420dbc35d875687ef18b406680e119860fdc23c820518ee1fdc09a8c4694df11ac030474d8e9a3d7a3abd16306c20cdcb9f8017125602ac30f825b1fe6002414284d90b2a538494783a88e8322743a087571842586c24785811052208c3e7884114dd3086b0d8a828eaf1aec8b18645113a1aa43ab4ab7891e2576316956f072213623abc7572216208c42086108eaf) (ReplayFast.packedGroup 6 0x333403186450fe632e464b957d2e1e1ddc23181c504ce46ca04cd087199a018e36c869525850156053827502c2005402a96a9190d015605387391ace2b8c6078d42802b5c3402a801500c6549cbe7855b097a149c2bb8099151609ac66f813503e509ae6238c7883e7322c35b834305c257e2031c01500aa5f3c2ad84bd0a4e15dc031809903e5018e02a97cf0ab612f4293857700c6026635f816306ba576c04c4063802a5c4c02a952700c65f3c0cf85770fe631a464189151232245c173874921a232020f9d6a914f5018e03186bf02c60d74aed97cf0ab612f42938577013307348ae86a52056214416a406380c627a4b899667134d018e7e98dac80ab015466585df13e501564f9801500aa32e43f9806280ab27cc00a805500c72b840318d051a81018e5708fd31a0e04d433a405593e6005439c809909520154b549613190e2a1c71186f51fa61abc63a9093026a018c60e405580aa2a1c39c81f3210e196463a81351d9d07cebbb8d00813327cc02a8caf150e01948298873239d0156b5482a0802b1ce41fb8ccd13f20054669921906721ce41ba87c70f02266c65f4015a65648640ec86430ab60e8c0ab8181097a486c0cf873905ea149c2bb83a52ee248a4abe8061002a5b9c450850d22e601541fe8021131a0f041888305013217542f18edb1dc63bf47888f1503e6183c129900b18f6323449c87a50be209ac3a543f78e722a341fb952708be5f3c0cf87390aee11944ce8d0f026a0b9c1bc96c30f8e01943c08d9f035e1d2405b8da688cb067c39c857708a6119441b813505ce137c03187ed06f2316c69c87c71f6a424a26fc7ed239e01946cc44658aee1ce40cf84530ab65f3c29390ad074a103425e84650f6e12f41d28465074a12f40cf857700c60de48e787c700ca49b4699898918aa1a040b1835d10f629d2232c19f0aee0b9c670894b0d7e058c1ae887b1265114e3d48837026a1efcbbb813505c2156c293837900c6049c3f696c30f8a1f1c26f8c5b00ba1fd43c084650c0606bca8480f508a520de3f68cfe8f7f049c3f6851b1b311ea6856840d05c21ea43dbc135129a25248688cfa8f530b849eb86810f6d1d4609a9371270a14e48c947498a4e12a41cd84d30d321b3cb38896688bf1ce44fc416184ea029c0b0845f22f61d244f98147016e44b4b574749a2f63322276c2e7026a13b2344c985051e1efa16fc521184105860b08275014e117c37487510a5e055c3a482df097a158c0e68c8913d21a247df41cd833e15dc0e642df8e921d444f98cc9028e5abc414876b103e1e0424880b702ae14bc16f4751a2f61d241b781ef221a321a3a4d17b068627cc66481470f525aba22fc93102c10b7e3a88c8685433f4c643416184ea029c0b082a122f627cc39988371b62359c0c98f808543058416f86df04ea117c4d689690542282c35d81570fee1d244129379103e322c634878121f2453c14e913c94171aec0ab87f718fa1d2624d93791052208c3b588410e910a8635d81570fee007c15089eb13d20d8c86096b115b627dc3c889f0935b1aec4b481570fee26b43fb8a0b104a0b6463549ad93d6181c4f3496986de28344b489e926f2207c3c08a7b135a064c79d91f118d25dc461949ada6f220a43e78d1b0fda0de461982e72ee233524b4c969135a282e19d8fbe935b26b453e814d2f2e30e24d6c5212ee21f044cc8ab292d314844f596f50c0e25a435489a692d327acb7a915f133226b222fc2751416117c51c86bb02ae1fdc00f82a112d232241b190c12d622b6c667877519752b6e29084bd0aee055c28685e92bb61fdc56d49698d76055c3fb801f0a4212f42bb850d054234644b48d6906c64304b5885e90fda356c56dc3a50ac22b6c2d686991ea92b6e853902494730dbc5068c8888bf282c22f8c988fef148435487f72f7d28d67ae86d4941b148425e85770d76058c286836303de5c0c0e890af08ce47da505c27513e91fdebb893f885bf0584053827513e630b40a380b72d5e207c3c0937b035638246b2416184ea029c16f917b02c1073635f81cc82c3029c13a87f702c11d461ae8750933f178c4b3416185be058436f4967897a0e942b0853da0565c420b0c521097a15dc1b786bb224e458c0668a0d02c214f40b1910d0a1a07bc51c90608a7b123c2c0881f10521fa487c876b0eae3fc45074161941a1aec8b186450dde067c1b0972f06de449c0668521097a15dc0b08157054214341d7846720c217a4446899f12cd05861b79127019a07bc0b0910d0a7a282a506c6bb22c60dbc89380cd0a4212f42bb8a35141a058c56e4a0d941a1fb46a24a358d76458c377819f06c25cbc1b791270a4212f42bb8a3502ae0a8428690610bd2223469a8a398f563f643f54a35a24e07bc0b0910d1a69228635e916b20564a1a3fbc0a704ea0b7c29087f7114228d451c80b72d5e207c3c087e921f247c429b85391fc60e4426c86810d521bec7d88d0e94730b9451d4a3594721fb46da48a18a4212f413a857706de1aec8939163019a191456d8bcd02ae14342338a35016e228251ac48f0b02207440f87f50fd243e49d8875714692f36206836f224e1aec8b193b5056e4bd40f7848f2b923b7415e8f0695b71aec1b78275224e03348b18521097a15dc56d815715bb14341d7846713ea124c3f691cd1b552b6e13a840d06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483c3d0818500f60844a909144848700ac12184ed19ba2564673450f8d7615d429084bd0a1e056c0db450f98ee13b6b948c888487342cb948d44836f0d7c16a8cf30fd504761b78745002a00ac04b811d036e090c276833d951605248ee9797067a33a2276c015012e00ac08e81b704860dbc0f58331031a0f0427686811e0a29f453c833d0d1113b604b802b002a04740db82430a420e7cb23876e878305248ee97972afd090e1218a8b02925e5c63c42438a42090c28786810d321a948ce835f2ac619141e09741001e2a0c99490ad150a13b4540450f848614841cf838bac8e2a0a121c01f0d7614840a4910b23ba4ddcbcb881d103e0ce43fa87e921f21cc43a0864518e2440c1d29647215a1a0434c86fb0a6a31a4ba0932918e652b463741b7823a2ed40db838b0d02143c52f87912d0a090c532450fa21616d440f8bbb21f244f21c5c38b14be1e4420ad64714c90e2e290910b103e1fa487c8ab72c8e2f8c79d8bc0836f14840db835f2ac619141c586810d321a941e09741082a22545329329215a299c53184ed8af6207440f87f521f25644a5644158c8a442c2da881d103e23745e087f521f24ca485686fb178658345df438b8a42591c52c910b103e1fa487c8ab7175906de0db868107162962121d0ad04850e2e2da8ba2836f06dc52c42438a2e298a0dbc5212216207c3f490f9156e591c20a411d86de07ac5d9811d036e2b946b48d1d1a1506de1b78331036e090c34095928487591ca868cba836f339c4138ab8823b333c5d983a3031a047434081b71976540c43287870bda2a220dbd0ad151231dc65882e70a36176208ed5630c8a1aec2909647197618b408e92650cd104760c6883d108e1e0487c87cf0352540c1bc829d18ed00ae04b801506de090c01587450d524fecbb886bb0fee051408e838b031a55d43c581b701de20742bf85810a2e13b42478d3689db478c2478c592122365a1c5c11d0d521aec9fd9771071512168489051048d0e2e290838b19060e7e2478581103e1fa487c895c871706341a08fef0f16478c077881d0b0215ec2478cad2122306208ecbb50d525dc4bdf96cf0a421aec36a87f702aa1aec2f78543023a15041c5971506ea145c3e691530b02123c24188ef17f62ffc1cf92f9251d047619c8731175a191424793071b8100ae1b78745002a090c04b84850a1e00ac545957123b900ae04b80a7002a090c01585210d5221ac24286bb06de07ac08e84ec83e716042bd848f2b962ac208ec18d0a32052488591dd12d64a0440f8339253e1cc406687812e8206ac057915f09b20e2c2e28f5d265204741ef84b080571214287818d0d5200acad1894f23ba1e2c99385bd155500ae2ea802b09a62a0c3c8848f03e62a82015c5df15422a9419e802b0af5177e7f7895901de57a455845d5aba64772287c50f08bf1aa4290845e8a1f063435484df0a1e2aac1a08fef0f1616f607791e3103a29dc2bd976d15a1143eacd84df89be13b629089992ee22a0a26fc6a90a424ddc885881f0fd243e455b915f190512162058bb508cb119452f87912ee22992232d10b103e43e43f485210d522adcbb88bac88c71214354846314be1e4453284d308c912165358be92dea2f6a232c46314be2974531833b0a2e5c52231c6a90a42442c40f87e921f22adc354852108c65dc45e94463adea457c5f1440b8d521484205845f90d609c41af9563059a17ac4aa8c4288172ed435491211bc6148435d87d50daa296435d85190816178498b83392e29102e290910b103e2b3c87c87e9156e23644b38bac84db120c60589568487025c00a836f0592090c3a293fb0d761fdc0a2818d2a7a562a121c36f03d61d1466792110d520a2c29082f507460adc435827106be558c1668e450452090c1208e131da23be4773826d0b790e8e544953d031a052454c90c6859300545d940d185920b4a04bc0a7012e00541508c2d028e03441d1846302924774bcb833d19c903460a382a101a214bc0ad840b1a0e123c2c088290f9e5c1cba68c5e88170a84068852f028e0f0635f836f091e160440f882321f22104a8186810daa1d142f795630c8a3702068c14705420dbc0f583c1091e160440f840b0f022b840688d068817102c47a445b82925e5a205d5630c8a0d7c00f8575031a051c206848f0c5a160440f88230f0243e442081ab2a06199c05786810bde159c35f86d51dd613cc295952f06121564205845b02410f060a38c09178a29a4247862d0a32442c09a84852bae207a04bc0a7002a0a841e0845f028e0e8c04b846399960adc64b8147067a00acb8e43a38746302204bd10b103a03bc04b8c9688bf029c1e08015180e36bc5e38d6287ef0cf44c743c186de1d140538015054233248e38ccb150e41ec0a343a38f222f92135cc091b5e262c1358d40854324dc6648c8704d62ec213ac16114d22b7c553826b891e07ceaea858082c3051c4ad8c071a7e018e17090c8802b058439e81612e1a005202ac1d922550056053827502c2005402a806301322a2c55a952709da31e204cc73919a5018e0b08055014e09d400a809903e6018c04c8a7d06de549c1988c6b05ce5ddc7dc41f38e7207ccae787c7151a1dd41bc8cbf05ce27820f9c7391939026639c89f913d6018e19f95cf0a1d01560538ccb014e09d44f98161002a149c02a87390132) (ReplayFast.packedGroup 6 0x5d7437b93d70d0243fc5e582d9014e049c07540a78ab61fb41bc897304da1f143e387c90a7214d43fa878121f240640d586ff015e189ca4b90ad0722029c5fe41278dee507c0f1826d0c5a18fc78440a7814e254460240a789320ec4946845101ea197c1e94063805607d405382c90e7a1ce41b2818d00c6049c9eb868121c233840a58d3920ca4612093c06327ae1a048708ce102960b9c0a486910a3642b46994063907e018c0a540a780561cf400a82c903ea00ac053813306de190c0f38527024e0cf487d8bda824f1ce45ee8bcb14da304416c813506f2049c3e3851b0f0243e49368bfd23a61a0426982be84eb02246f3413388e61ce413a833d17b6238c46f8a5d17720b9c15080eb0fda04cc13690ad17a10a8625384af095a0a8219ec33d14d6311c5e4433dacce406a13ac7390ae22f745e58a6d18220cf40758453031609d219ecbcb17ba12bc2568bfd04da146c3168750859300aca9381f4857f200437e42a197a22f54a758bd283eb00ac39e80a7005607d400a82a117621ce489a8d9513e50a865d887392cfa332c43496a502922b8a0fac02b002a029c5d887392d4e35044348d42805700ac00a80a722f633245d88147031a123c2c0874d103d00fe0c6959c805700fc00a802b014e07d4150836f0e8a0dbc0f682bf031a09ac16489f722561afc00f92d5067a558c322835f0a421afc9bc849b10462104ba0866d0bde1b5434c86a5001e4ca466242c986e20b248958fad078229f2164d12b0d7e007c96a818d2ac60d7c29086bf059217bcba086d50d321a940079329150a09d46394371a256269422d89e6857f0dbc0f689c9225620945d182e714b10a8600a802b007e07d45d9836f03da44ac0c68c77151209d61739779230907d601f80150056029c0fa836f03da1d1413a818d04d6099c22f82a11f5a326a150c5210d5221ac2f7845f031a0a8415f917706720b269bc849b04d2208cb0596b08543117c0c689a52e9627aa135c26b13e509d615093fb04ea3022150cbb504ea117c232427586e627ca0fac36f0e8a00fc00a836f005607b489582c9014e00fc664845f19320fdc54441618d02457a075c0eb139900fe0538015005605840fa836f03da0a8401f8275073e0dc4b5395e51f7d0dc61b88a1129be283a1cfc01f0d7614bc1cf96a71f7e4de4412849b0672207c41187310f022104322930f0cda17bc89b86d502aa506c634828f1dcd0e7e4f4837186de3fbcb948dd501de277c40e8fd90af6280213ac161002a00ac05381f5054238e401fcbb3007e09d44e68bdd0f7a3efa13ac0eb1f7e20941a182d9099503ae4ed89d92cce272a01fcba5176600fc7d88ba2807f007c35d8575176614bc4ec89cb05ca181c4ea89cf007e207407780ea807f158443f8881097a16042bd848313a6275c1dc803f2d3107d60fa82752d4e0dc44128a9123390dc60c689a913f6052428c977e84eb0e8c0facbb303ea09d452e8bb905ce209213ac7c11f62296a0fac9a3139a07d44e5426b9f02051a0b0c01506de00ac0f680a702c20a84133c52f0d525dc4bdf817f260628d20b0c0150056029c0b08267031a568caba958a84cf099c26f83a284cf27cc13a80630ad5058600a802b014e0584164846308161b7a0b0c9f304d61fb40b0406180c215ccbe3424382920b9c863411d90ca454c08e414b953e5ca4556411da216296204bc633017656f49cd8537083d00ae1b78745002a025c015811d0486099c2ba86bb0296056c29084bd0f421fac16a83392f29052e133814b06cb322cb948c788297148417283652e52320c8568c810af6207c87c814b22bd0d966388c69215a3fbcaf78c6e84cf0dbc133874484db300c5e996671781099e1368bb5036e056c35d85750a4212f41b287eb05aa0b4c19c826706ea5c543e287cd0a2e1ee48a997170b022f8424790ad17c50d962908cf284db2ed41b78ba304da0cc41b295b71f6e0b645d2426d974614841b8826d073e0ecc04384a50d9e43f21d9c5bd0d4a1a6434086bb262e1b3c32283f307662eb21f9c4a111b64ca447088d511d60b6424a85f31f850e7e290839f2c8e2eb2136c37117460fcc3408485097e0ce41ba87c721f2540c856826c897f1a0435d93170d9e191499c826d076718b424783b32a0512165d1837107e61a643408061003e1aec2ba8521097a0dbc2878339262e121425f85a10bd214340aa941b066e056418f84ed874e41f225fd033066e1712242c26d1b264c34a8143f38d7614841cf826d09a61b5435d850f06724c5c2f084ec86e32e8c042848506e212fc2de86a50d321aec98b86cf0c9e194480694430ba90dc60428ba30d7615d4290860326720ee42ea83390bbe0fcc1f884730b02207c41487e921f21f3c3ab837117a5177e042824e8bab007c362824e8b8b0c6c93c8320897f121404284bf0d9e403225fc6bb1746143c19c9317090a021429086cf2a6e15d425e84bf283612f42ba84bf00c20214397903313de15140d18f350042093c0ac9172890b148435d86d50bf20214b2384d92612089c24244ed8d7615d429084bd097e13b498b85bd8672143e5d28bab06e2448c2bd44ed8a421cbc32b90330b460a1456789ee84db2f4c5ff826d1735090e12186de836f148425e815b0d7615d40db4243823a005404b802b1766143c121815b06de0cc435d852118ee)) (q (ReplayFast.packedGroup 6 0x60406880630bb203ac0f094d9072a5cdc0bac1e11c1a14bc0ba8099a7e639dc86f809882eb05d439f845f18c620fc61d445f84063cba0bacbd902ea2e7a1cac0d101d606040f080630bb244ac70694d91d9a0e5422f8c3b04060deca988f3088bf0ca41a6837b08be20fc63144638c5e217222fc20305b63d0a1cacbd9173e0b6c76b426d83b644320c0c1810e7e03420c0c063199e018c4fa8181031a418c2ec418181d60344031845e824f148c84c91bb072903ae0318a8881a3114c031c74300c5020e317863115ad018e2ec80830e7a005419b80d1024e18fc287806301d6078c0c08cf7107e44ac66b4181866e049c00a8d950302362409e8ec48303063436c86fd10ba21943c380151a4a348409e93ea81d7005454988e51d89018e00a81b1066e049c287863f1bf20604075806304da15ac694426d831a005436c86fd10ba216c69191e71a4106060c683370c7e0054287826d1e9a2a4c5648ac10176177c9f582991f79049e00a860e81a30054068941f14fd0346293818d002a0604068846313fe049c51140d1802a116c2318a230db218bcb0f885d10b6282406894b31425118e26f818d20c5060600a8ac90b7a26aa041c5d908161cf40c08015066e118c5de8bf717e61b649a9868b090204f4270851310b621945f6911b100e1c7426786450722192c5f895552d664014b0980831cee4a147a44463866e149c00a84651b2a507c46b84cd0c7e143c23180bb0c0e3982231c0151afa33bc65c8d791a421b64231848088cb0cdc00a84650c1f031c2f8863f1cc2143e31786311af9119619b81d902ae149c00a855d2afa1624239863308ca02d49218ec90c1d060639e801517520cdc136855b02ae076402a81810c86143ca0f91290c7e03249ff450f88e60cdc232849f0c7e031c9ff446583b2055c19b80150c6602d432884652a8a4084325850f19e247e46914651802a4cac161860e8c6700545118a1f0db24b447fe460f8a66183a2f8c0150be1183e32c8e628c0f003436194d08be302d405d8a1c8bdb46b40aa81591ee1177e319954a8bb333443a1841e8bab1d0c63b45c5a1724a0a0a5c311029514d61a6964884fb005465141278a6a27ca031c1e300c503462b894a329e2049c19c80d102b61afc00a827d0e4e1914299878d1bae5c3a2dec18d03620054079806d0fda079c561957d15811686181830905a103462ae86bf02b614a42b884bd024e0e9418182ff0e9221ec068456ba83e35f40f180eb2af635d4b788d828a6b1a2cbb391e080db01b432592c5117a13bc3fc8871254514ce3258ca28a1f5a346a644f9802a323a276c1372c8e0d42265c47f0a361adc26544df802a32a2265c64b076214ca25fc49f24bd121628a94d689031a2c85e4465802a354c67b91f91a51118e873890488bf43645d9445b802a31b213ec6bf0db2056c2948571097a049c19c872110da43e485e868111222b3c4cf86d4824f1afc0ad9035097a14a42b882d105aa09f44288059024d114e00a8ca6883f0054655440b802a29fa1fbcc9d1e7631ea0fac3ff0942037c0fa427384e6494a07ace2901ea39ea07ec0b501f90fce05a877a87b3031c2b08eb0877300241dc43d3a2be41421e0c64b1ed90ee620192f687670e24776402f805e196a1d1c469279d0e7e35393fc87130dfc7e7437382124c6210cc28f04310dc6377875486cb1bc46124107820e224a19ec35116cd0c4629183a680d700ec035430fadc65932164c5051fa90afe193949885470754b77421984620862150d72b1cd909ee84483f0826718cc099426da132525a121c06509020412115c681159d080613b925283eb3dc408f41338176552cace412f84e248b2073c2e702e1029e2b986c925c5026627c86d480c755eca0f855b0e72190c25e873d0a4e15c435f815b24864bbc1008389022a3cdc16a836b05fe3d22015d6471c210056015801503ea018c0538099025e039c34090e10d421afc0ad90350a4e08acb7d8ef728c2078c1de813284571a048708345031a156cb7d94dd0c8a5184066949724425584b87885724c1039e350873919a61ce434080a701ce564c64e40e78d424fec2b886a50d321afc0ad9035031a156c25e852701ce24d41c487eb05aa0ce4188830f05fe36541fe8f532a023df473d8f2f2b4a03dc11589dc81cf156c25e85272442558442b80e68267156ca4b8133030908062ad84bd0ae2479407591728267215c1ec8090824f149c2b881268133005401581f500c6029c0c68133025e1aa43508099068a2a2c1218c7881331a8404c4133802a00ac0fa8063014e04bc34086a921c21ce44b690e1031a06a43c488672a062a3465f8c7b05ce176428d90ad196904be0fa93d70055039e0978906814f1afc053815b206a15c4a5194f127f6156c25e852706de4f5c3529497235e06140f1885710aa0f644838091025e1ce42c3836b04f60b54824821d22e604b407388432c4d04be29386bf0ae2056c0c28855294653c4097907d004221ec20191730ab20b4c18882d4824f13b44b340a7824e1ce4a9393d70d021b3c0538a59026a2e8a053d26d0f8e1de45db90bd14b22e8c430893d05ce1eb45ca82a302e208049b44063805607d400a8063014e04cc39c88691fd1052e83e896682671cf42ad975d06c9029e5d280a7024f1cf45da40eb83c65522053c7390ab6) (q (ReplayFast.packedGroup 6 0x15c44da8aed068a5bec22b88630c8a2c940ad82c50eee5c3c2d0830507f921ce429873902d605bc4398893802a5aa4578858d1685224636c80152d524b0c3258b4a90e7214c39c816b02de149c00a836f0cea4884431c6d9002a0dbc0f3957d28ba4b0a0b7c16f1fa6213600a96a9163505be4b2801506de19d452080150db226d41ba92c30f9619143258767164a584cb87884d164105ae39c885302de05aa38dd0f9112223520b7c71b02de204241ec8670f9e00544798aec8e370054596865d906e133400a93b7164905ae293873910a600540b5865d0e362c0c5c08a570c5a48845a995e3114654fc1ba471b802a1c6c3ef87372d522d223efc01510b6219c88d87cf29ca23cc578471b802a2c8c00a9221112a28f232ec01512ca29020b5c73910a61bdc00a836f02d205ac0f3816f1702271c316863f018e5d220b7c0150dee2094307889282d71ce4408816b0e72214c37b80150db205bc307863f018e1c6c4df89b90cba4e6a38dc0152d522d2405c806f0b0e391a32ed0f9118105be7e980151646005439b88670f9e196c1ba416b8e72214c37b836f066219740b5816f0e3643e445e88d48e370054436868b12ca295a345c01529ca2c6c90d8a4082df00545c08a4d166e486cb338b4882d7214c39c836f0dee0cc432e8015106e18b40b588d510ca218c43390f9100e21043e788c10d1644342c3871b06f205bc17393b716811c6e43989b682df005424983790cde38ac17385ef00ca2ce4a848b3482d7214c39c836f0dee0cc432e8837033e149c00a85710ab632f445e87c7107a2304345910d02c61afc2c386c9075e05ac3d88b4082d700544da873710ca15b4316849306f20dd49358e2b1c0205bc0b5871b0fbd23063e38f508d1700543d88b2e8cbb149c00a81951186231431688d510ca218c433880710821f3c4608b0315de26cc57e93b709261a2c57d866f0cba17bca848af691ab005439b950316821a2c5c648c5802a2e045268b3719724e949108b489187005441b8aed117a1f1c460c375002a578245ec01521f2224439b8493138d22463168890912b005452b8737068a542a0cac01506de05a40f381950c5a23040a488bd05ce224c44a90e51719225632184731129230600a8b0315de1cdc1738e8a912b18b445e82e7112922f600a8893168122561bc87c711232244a4b4195802a2e0446188c115f2065459b48438ae20ffc4a889610c26210c82e48938db20d1490f837481ab126406a4891872222063f490f92add21fe8808d3890e74adc4f948718c96121ca4a48618c5a2182434c62d1189218687c9656909b0334032884c90ab005432d48538e7a1fe2423c4872dc9210e27e925c906f0054591406f892618c40374395826e06340d487830f12200c43393ab0729209e0c686d92b7a14ea412c01515d9204600a8b2c9003019464f47f9802a2caa3f9c01514811f5600a8b048e8f005459046338e8e18ca1a7c34f09610bce76582f302722902319cfcd1c6a0f2c7e4438f9b2618ca07bc0f71ca505760ae96ec871b0e341c78a6e81ef39ec07b8f8e8f7f18643df87d08f8300449ad47bf8dd226523dcd06f1c851d36120874c811b0234a27474d8b8e1d34a3847b7822e072a3d6cf911efa08f471446af8d5e38a2112c5c70482083c003922104491d362f3944900b21d323d4c5eb2d81023601a804d011a490404847a5800e5e7a361c09f10611abe3618f8e85db27b415dc0151369012e025885284330aec10c82ec809f013c357474b8156196485492910e951e2e290852b209d1dee2a190708eeb150c957476f82ae074a3abc1ef039d05d60f681748eab329c3a8c01516511d3602b8fd08e9717a423545978932165a141c2b505051d1e3a38fcb079a38ca3a3c3c7079238da3a0c7411e7a0a3c74c4741851a0a6475947278e4e3d2c70f823d1e811c9e3938237047238da393ce2f1f751bee110821f0b22001c10746df843e088400894848d9312f449f40f581ea394a361c0f91cf505f60be817b0a191af62f090a88d5f15dc3a34695a4e6074a348c2490bd6543a046c035011917d62fa8b14821f00e401e84488047008c03440498092043c0484195832a42f48de969e8d131af4a874349ac0e2db21a1c34929ce2d7c1a18b4286932d545b6834916890cee58f8b1d06762c6a33acb1f0cb72c7419f8b2c8ca351745964633a83236742458da081a30344668460f8c5e18c45bf46078c5e18c46d245dfa08a1104223803b0756164c85045958b2a168c31d45d9802a133429992b88b7b00546c48cb90d262fca2b5ce931cea3a7a29dd5c31af9144ea358bee8903000474642c18722017417182c118a21f746f383c51aed119623c9724881f00542078d21179e4e9ca59885a881f064c29a82da872b12e448488110a7506b609b84b903264e9c42d88650f861e1c40381ad081e242216dc0150f762fba0bac0011e25018e031809902ea31dc031813501323a9a0c0c25b000105d63a1801518da04d47534099813205d439f845a82eb026463b8743066d0266031809906fe04d474140ebab82265a068c64b19850266229873d066d018e0318c770302034407581e12256060406880eb09020e5403185d90132368c0ba40998a5e0784232809904063d0416d8c88899f39dc0bf448181a20e5439f833488cb31148fc8c3a872b) (ReplayFast.packedGroup 6 0x66625f8199048612fc44992591a421fb45a24199897e55f40cc44bf897e2f7c00a8af28a7b284c00a89ba897f224c5aa883f1a210e560cc94ed06972f3c00a8af083330664121d2591372005450441998332496403688931a4505ae36c88711076446c423890501ae2f3a06ac56d2189006e0b58743163e1cf400d40979ee2111200dc73901aa12fc0ee85830b0a161c1218743003605ac1a58395195205ac287857900c614f45fc8bef0db2144c05d8097083a0e44245847917da55545f8453d82d6143c2bc8063031a144c6bf80bb026656746c595050a2a04dc2dc881908f235dc1c895551b09144eb2b88650f0e06a409b95270b790e56654857900c60e545fc8f570db2216c432911b0f0e201c44a8571026e24240d481af0722062c0578843088611145f8854d117a192c74d43958af2018c46b8571072a057e0af82c1aa4e362a0afc97f029206342b784b90a2a04dcb4881a906721e0c3c0916d100605cc4848391058234ac35f8271222e249c0af81651ee2110c222855511790e562b786d9072a17621a5c74301aa12fc0ee85870486006c0b58ca9175255146558c8f216a1f6c1a594b302da1e4c42d88752cae38ac3308720897f090c3a180d5003605ac39e852722ea18fc2878e18876f19644758f20848703543a1816b04861d0c0b5817f14fd0e765fc8bef0a261b6404b424383c629fa0dcc18d037206d419c933c81ab238c3a182ed0e7a1d0c0b580b501aa031c31f850f1cb503562ae880102d61d0c2bc873900c61ecc05a84bf033e3f4c293873d003615c4451897d12f634a46c8814d05c61adc2b68c4f0486161c06a8d750c065d1c1f6850709fa0edc1ce90910d3614f2121d2292afa35d46c1851b00ca0ec41218db90ec5228e0b587430af21ce403187b3100212fc7e9801b112234ac1718c511146161c06a8d770c065d1c85685071b1642443408d56914748a46bb80651c2520060b58743100212fa3f3d33b12111ece3a1873d066514ee3f68d7e897f1d0c29d88a30e8605ac4f68743097e05a40f3816b0f661fb439c852717de2fe4914957d17da2fc4032864b0cb2386a3f1c5f30fc63cca3d9c4bf0e8605a40f3816b031a052444f877f01de4b1439c85270efb227c3c488670fda3d5c6bf957d1b0916de1958ca8897f228c3a182ed0e86241c0f3858502d61ce425f42f185e22f7c5f98bef179e12e43f342f1831a45a41788d111a4a1ecc85a94b529661df4098885b0b6e42f225fccab0fda1b647e0818d17de488425f490791461ce43a1816b0a4e05fc5658a6113561fb40c68ac100da55f456148f597de55f45f848f3860204aa477c9d1144a288c42e8a0891d714cc65548ad915a50ec69548bda7064a2c4cb40eb897a03aa456c8ad1179239635b9271230e0ce48598af48037006c471c16b10f5006e00d857911c31ce404c48dfa5224f1246ec32b191d236e56090ad157d006e00d88a291ab1d0c39e8ca891471cf43a1816b19511196256927480371d0c29d801b02d61ce4232941f14fe11f4256855d114623165fc88c52ee2362a462c1490ade0e5409b919b229a474a451c4ad1eae216c43280ef0f0e228c0c6928303560334057811e914711f45d4486f872a329238ec6f70665119629387390a76006c2ae816b08ca1c74914889b2afa11cc4518801118a28945048a1b146e287c4e897710d6e461c0a983b113e621bc25c90e8918b230c5fc8d85031a227c06b877f25ba3f02461c6d91eae408442d864b01de2fc47f28d22917b50945e748a3a48629fa38ec73902d6228c40081e70e3a22f44e8471d897e2fe4695889f02a61dfc0779673264d12fe36c8f571f82216c0c6911b25d62f3c48286b717e212fc38e47e78db215b40c9920110da1e0487c87e726f64414b2b48a38a4e200491081e69003259453f44658a4e1ce429d801b02d605a423281e7245255f44518800917b289441f8a089147063470a89ed00ca35dc0368d6e900327444518bec88cb006c232816b1001228e0328e1490030bb491488011c29119639c853b00361bdc0b58587066627b47e980b501aa22446958d77029a42b42328d8a91231b6463081370bb3549c652453b82d62c7a232c13727e2466a00dc46502d61d0c39c852700362c7c2ec8d7f1582063437b92210a75176600d8b1f0d262b2c3f685d91449006e6508b1f031a02ecade813300361b646c545d983c605fa232c16b0e861ce444884650bb22ea244ad52717e5176637b862f195618fc0ee85d888cb2bd45b18b6d099a18b4b2b86d916ca0d24232885a91231d0c0b5887b19421fb4176487b8e862c7a431c34102a621ca0b7caf9274e2bca0b5c85302d605bc43180150e722cb2439c62f06ea54fcac5486388fa20f641e8f5682df1ce40b7881088af067c00a88d311a2157429385712436058c8db8a57019a0b9c1bc87c70f9640743b392b7171a12f41d2874910f62ddc8aa8b8682df214c0b5816f08ae1dde3de86d9002a5aa444892c306ea2bc432287c52e1e03bc88d80cd2aba49c222bc16f10a605ac29392210a4e0054576834510c505be429816f02d62134185c36f0dee0cc490d80151482149c36c855d039b0dbc37b833106ba058c00a8b192f922c9c25e9723061607320b7c7391022214c39c816b02de21cc22b85a18fbe3d5a22bc27107fb1afc2ae8527002a)))) (q (q (ReplayFast.packedGroup 6 0x4bc1eb801b03d60ccc138835f2ac623ec1668241025642ac720412f87ae1b1c097833287af1cec00d8ca70e760f5a245d4450afd115e007916487af0f5c654441b831a46fcace8d89081f5dc46be43d794fe14641eb868107fb554c2bf43e38d76458c367869087af0ccc35d90910a3215fc40f88230f0243e442083d70c5e0f8c37e85ef0a721b542908ca5237e2c7a1f1c62f076e1bf43229317067252445d443d78a3215fc41188410d764244377801b06c2067c8b1940d0c8a0f5c36a84fb1fda4a540f7810d049d0f5e2f783b78c5e199c24a8c9e8743064c885881f0f0246fc652439d80361d421cac6c702ae15d42969561184e1fac111854f0bd64aaa1a5c015171d0cfeb10848326fd0c2e83b8a2a860b3104b1042f1aaae587a170c01b22162e3a16cc01b16510b4e1bf8f088583006c1938c9884c3147c1d041f7a6f217f440f41cd831a17120cac8050a6e106a0b8d1b7111d05be171953a82d7313c1718d288283050452182d91489050617082e7165d040e00a8ca081fb2fdc00a8b0081af1e54456408f84c25dc41a8408d8db2132a037c5f3147d013e0a6808e805f0aaca2986d480371cf439c801b01fa035c3fc8825102211f432e401b805e1ce439e8743066203f400a80d700de006c02e808d028205ac46688cf1602271459f91b705ce03341bc87c90f9645b43b38171020604e42498b8b009e2dfa0b5c01b0e8601bc06b80fd066202340a08015104a05bc4e38b4105ce115c1bc816b170105be88685830a4e03f436c81cc82831fe400a8141109a234c46889c716822d4c9a388c1171a07dc0278b8082d707dc3e34141802a2c0c3bb8194811b1d0c19880fd002a035c0378a55148628f44d08a572cce291418582d3149900be39e87392a4e05ac07e801501ae006c02e802f011a3f4c0a08b9317162d4428a914a828300544268b8d16a61454170814d240e0de2046c015160220f4581402f81fa1fe43a1806f01ae03f4293808d02d6006c408884d02be05bc0b185270ae2050428a833f07861afc36c828b00ba0dd4ac192c30f8a1f1c3e486810d06446c87c916d10d649c4b2b83e307ce0f7427786610a1a05cc0178dfe82df213400a805d0cea050458e80150a4e26d400a83752b061f245908681203245b424c83d710d5023600a8b011606079c579833f011a55f40b7416b80de1fcc07e4133895a111207ec0fd11a9023e28a8137106a06ba027c55b0a4e215c25e819f0ae20e943a488a10f82013c04740fd90f615e447080d70e8603f439c862f0dee2ea40ee84cd08fa18fc1db40fd8e8603f409980d702d61ce47e989d117f21b646308137112905ae07e81330e721d0c0b585f1058206bc3c488671eae14ec51242c1826e549c65c87ed13e505ae3a1806f01ae149c0b5819f003601742b88305144a25fc69580b5029a26041608c610eca14e424c82f11aee1d246c542c1826e0b02182c74311220bb20b5c9d103ce2fe40b587ed11e90b6e69082e31895076628a813702e504ce037813282bf005458e40d78e72035c00a815f10a6035a0afcb2d036220f2099c74314fd035e39e81d90e862c7c16d87390e8601bc00d805d0a4e035c4f6815f195206341828acb1afe052409982f11b150c16287818d03621b6428995bd1581057e3a1815f19510bc628a91bf026e20d20afc7430a4e12b42ae88d7036215c41788acb02be2312178c4ad0aba15bc36c952710de29fa06bc1b101e602d40f380d70c7e143cb4a40d7836203cc0f380b5245255f43e0942f20aa38ec06b877d1b050b6e3a1833280df1cf403742d38d1621b40fbc4930e3501be3a1806f066d07663a18b1f033315e439c8062811b00545818af313062bea037c08d002a01bc39e8b2a811b01bcb8687430b6e1ce43a1808d0e7a36446a98bf724b234a20a0c015164d01be03787430e722044655408d8e72056c1a5406f8a52023403781e301fa4354bb081e3283e006c04380850dee1d0c02e81410c1e0e543de965710b6219488d87e529ca49c45848b47169a2d24270848b1ccd050638c86f7002a209c1ce40fd8e861c72046c55b2eb901be3a186f70db2006c2b8819905b6161c2c181d902f603f435f911704e20ce418082d30282031c31f808d0c1e01bc1ba950725861f2c33182ed164621040fb408d8c7e005428785f104be36fc11f808c82830c143a1814107fa2c7a0a0c3390db21c6400a8f5710b6446c390864511d65c3c1ff814081fb006c0bd81d90b0e1d0c37b805d01fa031c31f82f1109a01be5b1806f13790bc638c86f7002a143c41388ef0fda2fba07ec7190dee168431788ef02d603f457a885d168903f636c85291eae02d47e08865031a1da45f8810501fa0ffc24c80cd20062fb216dc7430a524354b8686f70a520b6c06382f10c1e0e543ef9656872b2d145b1886911c90bc637b863f002a143c2f88e4685b71574abe889b08e60b6c2d089bd02d62d9216dc015118506663a1828b003606640bd82db05e207641ca416f8b1a0dd48de816e872b1c641b5434b85e21d0c1b542f18d7e0b141538f5485b7076436c8743097e224c17882db081d0bc657a925916890b6e206874303b21c6444988ad06d2160c2c3816905e23dfa0ccd70d0e8614a486a819884872fcc00a8afc833312fc0cc824306960b6c90090e702dd090e25f957d0729) (ReplayFast.packedGroup 6 0x44bc16f83dc88c703b440880ed08c6168419385138a2614fa2d0c0ed1955118e178846305fe14e60ad837f226d118e07682ff2c4221948a9816b0afe16041a88519091e5dc456c42f181da0bc417f83270a7214fc19385a11686118c57945a18db20c9c2d0839f0ab60d422d0c5a105562a822d0cf5710b6219407791531fca442c52f453f96be2fac0c6862f03ee12fc50c8d5f08122af40f092f12dc23124a6d8d588a730c9c289832721b23d5c4329153221629f2289cb5f0c5e07dc50c9761157a442c40f878121f241dc37e86ff1abe0e761ce91d288130634885881f0f0246fcbb8814685e30bfc178840929da2c6c8ff8ba488134364a7697ad14f50f8634086a9294e0d42199c4ed1d2d0bc6076833305e20e7c1eec16b06a10e7e1bf826685e31b74bd68a6d05e22ab21cec68109d90cce86c8332868348142bf433381da0ccc52b96210a3221941378305067e454c5c089c7170e15ec1ff916116ed0cce076837b06fe064cbd688a9115607dc0b584bf13620d4456c90270a420e9a17fc0ed00361d12159cbcf23fe2d12155d10b054f404c7ab40ed854e0e7407642a785660a9c076801506de0ccc8e382ff16022d441a083750f9a20bc8a985110b022e2c24782aa85ff471c00a88252b1a5c542718872856703b400a8b2b01da0dbc19986ef054e1aec159827106be558c265952f2e82106c1cf801505fe146452042ff8c8a00542bf88231082003c994963316490ace00a82b3002a28f44318a44854f1aec076836f05fe14bc0ab82a706650bfe076836f0666227400a82ff14810c0e4c38a4c85ff0054159c5190afe20a43e78f5116350aaebb88b7e849b5bd452040ed8e7603b2097c9cf03ee2fa2076c0ed025e471c19940ed803603b465341459d563e642638faa81db32a435d812f01da15d40a28c170a5e1b5415583dd060608ba0a2c6cf01da17bc09785130d760ccc5d48145262e191447d824d163e063431784bf028e3f9c41188410cd109362979771110e0f84183825f015e2c7c0c681ab0f0a21046e08ca0828b0ce417f83e1028a2d1419e824d0ab5051629782b3005e06140a293270f1a03bc83b881d1fce051a1f0c52f110e0aca181c5012a69093629c924c837714446b840ed8036329c09780ed12f622ec0fb8889010a5b8a076c00f0d7604bc1998513003606ec0f683e101da1a44a879317231223ca076c12f0d760f84297839f0a2615d400d86032c5e03b4126830109a204ac88c88fb06050f86297802f02fd0c0e1f084fd2c2d093635d93170d9e448499440ed896a51640768e72837704bc04286bb0a5e06ec36a82ab04a106ee199824d06020c0c19c812f010a14bc37794f70a2615d4301853f0556081c890974d26125be401092e70e5e051420486250ab218fc1f080ad019a4be4b048581103a03bc0dd8ba88a7f0ccc12682ff28e9093609780850d7614bc19986ef0a7e1b541559309049914fe19986bb262e04bc367912125ce187c29f82a5040e4c24707453f86661aec98b86cf22424b9c30f861d025e14bc1cf932911f615d49788603010a14bc12f824726c6045c79280bf02b25dc409f91730a7e1102289c12f02ae006c29786bb0a2616846a882a786c2458c94a929106e20a9c152909b0daa041c47d825e8b4304bcbb085a087cf07fc0fe83e68b432c7c65481f713d90f9e1b8896287bb14bc36a82ab21365134117417d8a22163484d913707ce0f746f4817c8b1b14bc36a86812d0904be39d812e8ab718bcb128fe682d743b4b10412f82d6144c0978c8f08370d7c72843b7897a14843f5416b8036329c097816b076e2b245518a4914c229c40c681530d76106c557862f29b62afc25f8ac111b6051c2888fe7249a4a044118339019a210498b90070c8a58cc56144bf8c5e02ec24795868837063496c83470f1a493487c8ac5274e5dc456043b782d60edc5b580fd2216207c3c0841a876f2c7c28c857f103e156c83b9771194105ae35d816b0b1a12fc5578ac91492458c32281f713560edc56285a1091e160c56045a1a8663cfca4a4583892a120c2d08abe876f1aec1db44bf8b1a1aec09784bf189e34a46a98b6b2392458c88581370c8a208c6c488412ee218446be44bf8a3216340b586bb025e12fc8b186450b6e2d14586857f1042208c8b688410ebe52544de8495091e120c5b0858316c516de35d83b70ab512fe5aa910b0a5212fc40f86a90a4242b426c8d4b0722123c31688808b1b163453f45a1a31a2b0a2c6c16b0d760edc1d04583a31a2d921dbc6a9125d05ae53f85130bde1aec09783b702d634a46a98b6b2766458c88581370c8a208c6c488412ee2143c33443b78a261aec09783b70ab62d145868b5505c6458c47d862f1f09156e885881f0f0243e483b81470a7704dc8d845299a2230fc7108d4e876f144c2f786bb025e2c7c885881f076e42b483b8ca0876f442c4118841097e458c32283b6897f344461f885f1a910ff628c910b103e1e0413784cc825f1cec09743d7801e4b9a097c01b194e04bc1eb84bf0a4e1b1c28983fd155e2b24562827106be3f9ca97881f0daa18bc87c96a287fb149c36385190a5209c41af952f0daa1a0429d83fd16d514ee88584eb103e362483b81468a53353c5aa934f17bd149e3548b588a270bd419944cda42a051a1d0c3a1163d132e34d929e897f)) (q (ReplayFast.packedGroup 6 0xa0c04a83fd05b60b8c3998519002a442c40f8781082a10246aa42e3812a0ff4885881f0f0200541718c8f20ce5eb420742db87fa025416d83fd012a15e43a2846305c70b8c1d344638f56149c354824105690e9e00a8d892f5a353a171d10b103e43e43c08015026e48548e9961f1aa50a0e04a8015182e0ff4885882122da0a0c8bd8095002a0e9c0a682e3233632921d3c015012a0e9c14191d518fd0ff604a840a874f0254205828305b700542318c8e8507005404a8ca9012a160c1d385790e8a0d841b1802f002a14642bf881f20ee0a0c16d43a7812a005465480950b0600542bc802f0a3215fc40f874520ee168416d82830d7624ac89386bb22c624acb9f861f252a42ac12d85090012405c81985912312083c9ff4283805e14642bf881f21f2563c34083fd0a420e941d38529041e0ac436a867b05050b6e28782db0c7e3ef2294c521005e0e9426983a70c0a083c158859d05050ff600a83fd0a5116862bb8163002a1afc88b82d5076e0ff48f58d4e8b07005404a802f159229c40fb862f1356536c7c98abf0c7e12ac2c18f8e8b2f081c15a40958e7602522adc80d11be5cfa179c4c505e50e361c693d0828300540a0453f81e6165a112d4530449026601780988437059410d453da3863afa266c02f227d114e0179138856300bc15842b5805e0ad2157c02f055d0cd60178334866f00bc19b432f805e0cba198c02f06610fee0179440874300bc6f0439d89fe22821b2c07322cd08461458210868b00bc45f42ad805e0ab2196c02f1d9906263798188853f0a6c14f432b8036540213fc5a904fd0bbe00d94fe856f0d9497386d4812b1cfc04a4243805e04dc15a86a906a103b60178380812b0acc121809506aa0adc5458519221620a43b589f7016a126c0768105019a019494a850b05de424465942ef8d021aa42758350856f18bc0fb82b72216207c3c090f920ee3d5cb0f86ff073a28c215bc1f71349090e12182b713ee5edc64d42b7a216207c87c97ad03ee3d5c50c4243934a5edc0fb8aba81db02d424d92a8812b0acc017809501da0d5412185771bbe212ca2d882b2a69090e121910b103e43e464581f71eae2842121caab03ee26a2076c2b3012a00bc076824306fa0ecc4258c31289a51c437d872681db03b450381f71a3502562bb8015056e0d640b186bf05aa0edc1a883b7005e0a2c6ef8f7d0fd614ac36886d3012a3e5c3d68e2905de1ed43cb88fd1e5e413ca7742b383b6090e0178eea81db29ecbd68c8a805f006c01780ed065a1d520f9c34503e500be017873301d900be076802f002a0cac32d837522f61f348a995dc805f03b4017832d163d00be1d080ed065a0cac017824317be14f40c688c684875edc076832d05da00be22980ed065a0e840c984cd238600bc12191ff0e6635fc1598d8a84872fbc12182b3891e50c2017c0ed099a470c206814721e61334076832d032606ac057802f0e66470c206814707423f9c159881d17f24cd4695402f8a5e03b42b291c30656056c89586bf24420fec3878119005e177c12f42b381da470c20681471fce2074351852f0a2212e42b28193074215a419686e105fe1f0c15983f52256488443594131c491336076832d14fe118e885901508290e86076832b065a0e84647445381da0cb446e43a188a6064c1d080ed238609ac7f3881f0f022f5c076832d13d9114ebb083a0882b419c8bd84cc878b12e409b890910160f140b943a181da0cb41958c8f14fe45ec1d04409991e0bfc63f43dd99560e7e652979d19450d1e1ff84a12b32037c7b84327903a207c88d87812eea1c7a17fd27f24010bc66938015169d019e0338e2685a3056c88b42c180fa381a0c5cdb714b103b600d818b199e0b04076801b03163342160c18b05820b4216ccbf5002a2bfa160c3270316006c64c82c10316006c16c42e197b24ea455442d9ac42216ca598bb285830b0417f42d180361d52160d0d903160b6400d818b08a6062c160818b00360b4459486d900363d5c0c988651f8256f43c389af145e453c1f084ec85a3076c168818b05b10b467ab885b223648041bd818b01da006c64482d1225e0b7c1a842d180362a246448137246219640688eac83e725141ba418b83e6062c26f8b2a83170b440c5832703e603b41cf853906a214441708b931ada30446a3834702a6251c24d849514765b846cf42e1831614e416881f3073e0d44288832705c22fa49a18d1a85c30a949988b0085a307cc0768cd3031607cc0ab81d7235a0d441938c9b1656055c0eb97b7059e0744066979d13ee038466242a5a3fe2ed20c5c1f3064e03b40c582a5064e0b445ae8be91576442c0c6881f0f0256742048d5c85a30b4452a8b012dfe0b82168c19323fe29ac1f0910b103e1e0483381a909da30020c5c1f3064e03b40c582a597262ba46b683e10a324c740c99067035213b46d3418b83e60c9c0c58c9b2f56322a0c5c35902c61afc16882a503e60c9c1bf913103a244bc0c580cd29c6446409582df015e18fc1a884151fce207c3c081ab14aa39744e241f385e203b400d853f07ba118c076801b0e8a0c9c36c82ab0ab6587c1a888650d52454c0f943dd85e203b400d83dd0a7f44ac1bf8744882b0d6405f8ede87bb118c36c93310a7e0bfc1ee97ad14790f761ee81930d525eb4ade84148a7f0bc417f835906fe) (q (ReplayFast.packedGroup 6 0x15e400a813d0202533c39986bb224e0f9c8b186c9019a19141d7906108ce17a4446801509364de440e87f508aa360c3f68d78827b060c135810101e6073c2bc9127027a073c39982e2827b1aec09e410182020cc20c1c18322f615e404a81cf0122060c27c81570aee00541c586bb2c36449c8b186c9019a191423383af1192287a0c1c101039e00540c187331955060e04a8091039e15e400a84f907161aecb0d912713e6288c20b89ff027b00bc4954103916a1a9c15a41018812073c00a8ca5039e00540c18103020231b409e95ea820309ac04a81cf002a060c08180b709223f9c414876b07a2055c8ea8c7f0d6e040494a8339064d040e0d481cf020506a60c181a9081a051c1ae90070a22126c1cf435d839e0054651840d028e060c079826b0e320d7463f86b707290d760e78015236e03341ee41a98e3206a404a838b0d42135a0d4c1a90816073c00a80f30af25aac25b80f3018e02d472c41bb8b3e169432a8468835300540e7840b035209ac04a83d10aca1ba40cf835d0376055c1cf88b7236e4a5432283390bca1adc63f439f8afe20a43b58101819a04021aec5792d5506a62048579081603cc25a81cf002a06a41358719012a055c2bb86590a663814297839f0d7e0d74499439f839e00540dd826b012a055c1cf80cd18fe4a5435b833907c50e7e00a839e8817060c204d17b07a31c641c541838e32073c04a801504d6060c0e7801513da09ac04a81cf2ec603341e843e3ac1214cc2f243d1802a0f721cac5110af25e743258483019a179419c84e88307060c4f64331839e107a171c015194a31b420b8ca884d700540e78091191d04c609895cc84231aa4bdf977120a20ad20d4d43d2c610246171840f0e6602420bec81f26f102460be80910d765edc0e78193012a055c00a89ff14461a5c13590ad2a3628741f18a1e82fb024435d8733002a073cb178581103e43e40c9817d1f020bd40e783310b02208480c881f21f2025429781570aee00540c2805d03521b241d782110d0244f46ba8d7d0a2e0f441c890cc8423591c1088cee8353160440f87810326073c0d488212032025400a81bb04d604f467b8ced2d0a1634263923282fb0054b108a228123024439986bb032602540ab87f704d6073c00a89ed039e02540ab8577002a126c0be8ca8812302540ab86bb0fee1ccc1ca82f50aee024434081cf002a58bc0dd857d103e43e42044091a13614bc15a86d5048a02421cac0950f560e5404a81cf002a58bc2c0881f21f20d8c399801508160e12207c2e3081e0e2c8bd8193039e0054231826b027a31b2207c2e30716116404a81cf2386064c00a826b1fce207440f911b0f022f5c2074459812a11641c54463835243cc13544598a5e1a8c435922128a60ad2207ca2524022822048c52f21360ad415880350122004c14484c10d72567a205c681081344f4654438b839e11d21aac6a305690b8e04a852f2382025216dc65f1f41073e86c8095802a02540e782db22160b8c28c835485c715e40d3809503de44340e782db002a0b8a16dc0950815073e16d80958e761cfc1c58095039e103c63c910b103e1e04204440f8716069c4fb438b83ee0e2a204c1350d090e2e0e7910b103e43e43c081a7012a0e2c50281350b6a12148e986fd0d020d44b23862d14610e2e0e7838b090a0d440d385b50d02591c885881f21f21cdc4f8438b834e02544f34205897a254a0e7c73b0e7e2a2c10281cf082e0d449bc881f21f21fb454690bd0d020e2a1dbc3b705a9073e4d281a7834e103c2048095039e007c00a86bb08b2146409a910b1e76207440f88210fea1e0487c916d268a34440cf873322c634a432285b5090a46148e986811a4a14dc37e84bd0c5a34842b084d32332347ca568d22834f069c204891d039d1166204840a834f073c2078409002a1ccc0d3813522163cec40f91e91aa5069e0e7873306c6058c2078409012a00545648aaf0dba069c562852108b203840e98ff32e4615144bc44598aee058c0e786c708120054207873315921b740d38ac50a4212f40c98ac307c62b048568c12882b04641f4440f812a116c204c73b039d0ff678b8eff05723c1a1f1c8f909ba09ba1e0c483092a2b321d3c48f09062b521aac82122da0d5216dc09508b5081604a8a78839f081416d910b104245b428c81cf012a00546368355a68a31fa13ec565202e13f48cc4205839e0b6c23a910b103a1fd400a8355236e4434066811101c21964475827d09064ebc1e082051c0a35fc1fa94d486ab02540e782db002a31b4171cf3b191d0b6e00a8a7f039f1cfc0ed809505b61464885881d104245b4171819f06aa09b43f081cf019a0e9c9a280cd18f60f0463943a7a216207c87c881d191a0f047ab8d3c85c70b6c141809505c6442c410916d0a324d1440f90f918d644746878db7274e44f41a88b9719fd0b8e885881f0f02025463491b518f90b6e0ed82db033e0d543f081cf019a2a34542864b0906116216dc1db066a380a141c1db06b2443419a8380812b0b6c171873322f63f4c141809508160054655910b104245b440f901d103a14643518569002a31fc652814d0d6e04dc48483c502e60e44b288c9e85c70b6c1418095002a0b8c7e982f5005e0d8400b973f0d7624ac8b183e7252a187c27d825b003a0adc35484e507c50b8e04a847485b7) (ReplayFast.packedGroup 6 0x3fe0b0968481a714848ae40cf81660e942b08335019e034c0c680ff1ada25bc4b88a190c5e144c675934b157a049c0f085ed1e2659843dc40ff8166033c06983352ee203fc09890ad025d04c62b081271476343c0f08e1c825f588443291530af632d207fc0b32ee242b407f839515d2343c24a949c81ff5884bd688652b562b4a069c09117d63044b10886522a642b42bd8bfc819f033c05991ff01a642b464840d3a3fe15ec40f90f91eae326a067c0b30122033c5f48f5710ca454c2bd90ad17c1033e067809101a603fc0f089c881ff033c06980b30ac2049c19a80912c8e42b48d7868106da4e4c61a813c81a7024419897ad14b1033ebb880b38e7e02c61a880b1263e0d440588417064d02c61c38c790e760f141a88511070e0d740d4813b025e0d4c1c3802906a206341cf815b089a14442bf8821103e43e43c0881d223603bc25c85691222243463d8c710db224b41ff80b1019a034c06781b3258e13c435a86b3261e060c09883850c522162058c5110afe20740c6856909721b643e1839f0936207c3c080b322364a042778151029e4a8c30680ff01621db207fd75701fd0f16014838706ba063439d8c7300da31ea1aec35d070f1cec1a88511070e0f140488bb519164d0c66943c5827601a409743878e760e1a1cfc49b0a2215fc40f87e9016e18b498883c4870f0e1c1cf43c58a2215fc40f90f9016e18b42108a27102d0e7e04883510a2215fc40f90f91eae2eda1cad1ff1b3d0e2e8ff873b19a504be097838786a200a4288857f103e1e0444f42d1856a514c84d412f80520d44288857f103e1e0409741b9976e05969c9816482770d44288802902763f9c0c581b914f20d442888579012200a407981e91fce48fc0c5873b151a4d0c53d41b986a21444014813b1fce062c39d8a8d23fe29f20c5c82122da207c3c0881d01de063409b814925065cccbb7413b827602445d1873b0af2024401480f303d248fc5da835101221444014857f005e207488d857901e607a41c08339176e05969748ba482770d44048818b174d04be079809117ae04ba014c73f06a204ec0c68165005225dc4fb402982ca00a44f3416582760d4498f81650e760d4409d80290a2206a636d8c7a82cb0d4409d802912be3f9c40f95672b8904f60488bc92b6a2efa09dc73f06a200a41938091082e2e8a090c271055a00761a984cd057e0074a474045805e3c72014c351024200a439d89f9027a14447f38045268627a2034c35305a100a6014812106a201a439d97b90a223f9c0229343082101a6014812100d20d440178fe7103a078409d818d02ca06a4926416586a23f9c022873b191904ee88d80ef031a06a4496406986a200a47f38121008a0d447f3881f0f021cec0349603151901a67f3881f0f0214449a1960314f5011640e80ef0e7600bc1388353266641a435f831b03720ab488b80cd116a059447382bf0446166c3eb402982420d44048813b0052011439f8bb4808b0784297973b0e7602441c58bb703c2192461485110d6e1b6404888d9001e00840768339271650042418bab2a262eba014c395024204ec39d828b06a2024452c8ba5176e442c40f901d121220848b681370a2205340b98029239213ac2dd881d223612e42b486b7078a202c02280690eb61d743f8868d0b1619cc4828386872b0d44288857f103e43e43c080910a7629621c5c091174904ee39d83510a220244138835305a21cfc2bf881f21f20ab409d838b14d504ee1a98271124e114c35f906926661d3409d438b9eae29b21aec09117450cc60488a6b1e762f22193c0911769048639d812085c7070c5fe413d81222722090c351024204f419382e3031a0cc467589770e7e35b2198c3510a224d0c39f83510662257c4fe9353142d0cc668d935319a90b8e09e812106a214440488bbb17d64d4c1714327827a04841a883271fce207c3c0960314f90c9e0488fe7103e407452f8bbb256e0b8e39f8be8827b04841a8813d05c63f9c8ff881d0d2e03bc50292d912be3382171c13d02420d4404882e30d2e272a171c3510a2202441718bcb21ba1cfc60842e38e7e1b840f083510a2202444af82e326a62ee435b8ec728025b7c5df42e3979247e45ed413d82420d4409e91ff0d2e0fdc54f413d86a2024434b8ba282430d4409e812113d61cfc0f0973b18523274288826b1fce4d0c40e88212032446c0f0852f18fa5a6ca7881c324860b8c6488c9b182a003c02e91a525f2101c24a85f30db20f52171c1e10a5e5a6c0e19243192230543a78c9484d702445d341218e7e04f41a8826b024205ac51d41218a5e0d4428881e118521924b9d81211fce207407792d922560a9e2458d4682430d44288809111fe3044480826f18063dc41538c0525f2128409042a78a220cfa135c13d06a202448ff8fe7103a446c4e481e104d61b840c98351097215a4153881d1042446c3e1901907ea30a4b9d86e123fe144404882e30ae614bcb4d924329e2528c1528b9500ba4be42f9849507a90a9e1a882a705c700bc0489518854f02448ff85110afa1254152c1c3175509ae8ff802f01222ebc43b81a986720e0209ec73f06a206a464d8351027a06a6048816b1fce207c3c081a901220a920d4cc112c062ba20c1c6870c5504f62898351012b0a9c7f3409184d6067c0c180f3012a055c04881cf0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac35480b281a701345958069009a09b40ad8c791516442c09a881f0f024c3c5da406780ce0d4c13884cd038641a2033c6bf02b601342bc80d321324fcc73b820d21be40a445a852101620a9c52a8b1516ea0ba403340d382b60134034826d01a60dfc0948b3f14aa0db458a412998f2117c0e740d3809a04a406980b282532cfc0be8b1481a70134034826d04062f246178a9d031a1e7488586cf103e034c3c085610251080e0be81cf9742392453b417d84063b420adc06903c20d4c29c838080d31cfc0348121809a2caa034c73f009a0c9c0c688c713ed013603486f705061cec37b8121009a05f2090c35302b609c426690690242070e82582ac812b02545a041b5a31217046cd41a992be01a637b804d01620d44034816b163901a637b806921b201341a880b1253209a2034c73b0dee15e403481e9009a056c91f817d81625142034c73b009a0d447f388231082207c87c815b0a221bdc05885790a5e01a4123862f060a38b45af85ef0db22164435415b809a0d4437b80b11fce207c87c96651631054605a858e82974ffc8529396825f10541f741278552054208ed04709a9033e84c8264817711849cb40a78ac25702030c5190a2e292a026c04d02c643641ac81cf0aee033c39d86f70c5e05f405d8681014e1b6436e8b5f2b1e09b403040bb86b21afc0b182d50aee148436a80d314ea39e42a18561225e48c41ec863f06fe4ffa053c4bd009a058c2bb852106b21afc16a88512e465d04bd990d9039e033c3528699014e16b40ed826d214e44c2053c6810df201864329153059d0136067873b035201840c6804d0c5e070c25f934b014e563cb2b86812c8e2b62053c18d0ad2216c43280ef22a615fc2bd858109c613742708473036a0aac06682fb025e2b62030c04d0e7606a405d8681023a563a026c73b0352052c37b806d06a60134ac78681070901360c684bf03ee1bdc03683530d7e056c16a8521097a21948a9857b0b02120c8d7818503c2013409380a700c1052e39d81a90e7607dc317814b0af6207c87c9657176d052e15289c880c3063425f81f70dee01b41a9815b2c860184ba0856910b6219407791530f0e15fc2bd85810356138c26e84e108e6120c0da91af019a0784093857305f6052ca4f4127945242b451640bb8c5e1cec0698561024e300c25f80bb091e1072093cf5710ca454c885812714c90bee88d86d925461f0c32282fa85570e9c85683c08387063425f862f0e76070c2b080d30d021bfc4329153221615ec8568a94838733fc1558a9683530e1c31785210d7e12f4596815b2cae21948a9857b1642070c91b81a8870f18bc596965710ca454c8858a40835306a42c0436d85d23b5a167d37922162682067c6bf097a1aa429380cf0aee0d640b182d50e9a0ad2067c6f7019e0b3a0b7c51b02dd0b3e39d806d28a1090e167824286bb40743c0976f2bfa24221a6c18d259a4ea21a0c0b10e76018a198d2e919110b8e52b885d148906e629f81b885832d040488d0c854f2cfc0588d0a84df0534871426b8776403a134cfe7103e407458c92b71481091e4dd89b313864cc44e3424381320e0211fccd1069a2eca115c2cf044f1c9403685f48423024403141bb88d611b41dd90a8837312244fa41b397262c0452a964b16a106a6241849b1381060e3328f9082fb1afc1db41618a461aa4108814f2abe142c848412fa15a2b4a02bc12f00ae1cec0b040578af2024402b81e9031a03b419c917682cb02ac820847082a30f4c26c4057825e1cec0b28151025e0b0405986a900da1cec076813d05621aa40cb8521005e09e413b805702fa091c1248073279a17fc973907d2cb60954190417d8d521484104964709b20ea49528089049d015e1d086a90a4205f402b86890da9015e36685e7044e015c02c86c882fb1aa42908209048208fcb2384d9284248f40b0818d0a3205f441f8cbf1d1e331a0bec519031a32147478c8282cb0ce40c6917702c105460a880b282c31f4c54641518d5214840a7d793056904f64738111037504ee34f9120825f01b405980cf86a609c41668453097a1aa4293874d055d01b639d80cf00da326a093c48f0b02218440f406d819e3274067826b00da1a4c64940cf824e47fc0678cd2824f0c9c067c06d019e049c0c98f8123fe32fa093c06d019e04bc8ff80b30276049c09e81e104ce1e4443f8cfe827b1e44518413b80da033c09791ff0a322264153412fa3fe04bc09d81270f22257c518413b8a323cec1378cfe825f47fc05985210d524fec29381270a320d0412184d9007a4a9482341278f222b62067c06d019e064c7c080911759033e0368127025e033c0488bb7012247e40b2971917a5033e093812f1e76033c35f80b30a42024409d851704de2eb209dc09102760b8c4ed413b82b602cc25e80911756070c91b89d528de275a097c0911782272c5e5826f0f76145c28c8bb9177e070c52d412781660244093812f019e099c0f089d513b61eec4e6412f8122442c40e911b0371049e05986a90a424fec29380cf0a320d0412184d90b8e414401e9093041d033e048879114c901b639d8127193602cc85680b30a42049c09780cf193a063436c806d192209a464a8517040a08ac11941319da60a3c76a4127824e0e2c097c091174e02445da8127819e02cc0be90f9172e44f2067c73b019d) (ReplayFast.packedGroup 6 0x252053c1e100be0e0204ac021215a308c11c8b99107e30da03fc00f18c6319c5d0804d00da063461e907d058e59ec29a864b091e1b5c62e820518b101de03f874301660252014c74301520d4c19c873b00422c1401480770166318c8a483308053003c0f08021015212f4291864901d630a483e80290c7e029c2b080b11836265a014cc29005203ae1fd82a48163003c2b0831103c2148c324907d005203aca168dd080530dec01440a9804202a431f941f0456008405840a9804202a40268e6481531d0c19a802103c2089c0ab80a9272e07e461480288163013460f4077962e02c4632402980fe00843a1802900ee003c0f085230bda158408e93fe8053078407981230052058426782cb272d048e3a180958042307a03fc021160901de0598c1e80931664ad94021804208a40f08c29041e171c03b8235010e411c2e88f470b9a164c04a838106721d0c03f812308e60454024888304b2096c1ab873f0a5e22d428386b1201e055465880d10be63e920aac35101661444a19881d22362cb4391951528c5048e00781e1012a08a40108c29041e1d0c2e38077046a021c03890470b9a07e4297973b116a4694283917f012e0e3c7c74097801e025a03fc72f0de901de01082291852083c2e38591012a240c3d6402183c20254010939727fe027c12d85930b3608a42978649044608bc6cd817e804308a40f0873f231200841178e6904410086007863f2312455c0da85c10c0a14bc2d38187095601dc03f81550246008204ac229065a025411781e1048e14e410f4095801e00bc0f08229065a0a4c15f873f0062091c19a873b0d9e44dcb238155012a3dc412f821d860e0a520f8c01b28ed071e28484fb247106e614580628263003c282850100a241f481d8020818758246b9847f1b01020e04188790261020e7428e87051a3a02033c2cd043a3912018c067066a020c8ab86190b2a1b3c47d803106fe017c01780c3009a558c0319647225607c41a840c3805e030c84c938905b643340058351050a0bcc75e40678106455c30c803100be00bc0dc9099219a019a0dcc37f2231060629786d482734f04886828506e1020e0dc803106fe017c017873b0106071c04a4083801e1cec19a81b906f60dfc8c4859500be00bc15f86270302020c84c93890b9a0b6c005902b219a597c1a881f1009a0a141928ebd033e04e40d982e3147907c600d8b91171e204c529408383020cd400d8083009a2ca2041c00f00620dec0dc8e550e760dfc8c4859500be00bc15f80c30b921c4cb2f902b0c2e1584a87808303e22492061c0c3059e0a7414d8e9283031cec0dc803106fe017c01781c7030108e6ad68f5683e308a4110822e838f158429080cf223106e602f93510c324a2431d873b074a0cd41838295012b0d440c0802f00360a9c04a8b3c806300bc9aa805f087a10dc1bf81b92512455c02f840d1dde3b447788ee9038e3abc7d382990061071e14f80311de506e6017805f087a10fc2ca85932d7e185402f837f066a37240179355087a43341a881b9211a0c2414a834106f60dfc017801b167a013459783b31dce0ae477441b99bca48ac6e34067805e006c0338c76830302cc04c40318b7e00c411c83c70f3607c2041d3c5110a071c7f6405f8e7e0d641a8818100be0e141bf82d3005e0a4c84c82e900360cd4303804d05f60e54041817f0116383406381b9096e0b54183830107f90e5609c82dd1d490d6602f838506fe0b4c01782932132006c26d8359066a181c02682fb05ba0004183838b9d4a3bec14b8f0a86b3136c26c852301050b561ac8f6f05aa131c74f435984c6128a0c0c37f005e0a4c1058009041a164c0c0838480bf0a4c017805f1c960d62194c3291ec60a3c74f43299cfe098c1478e4e80bf1cec007837f070a0a4c0178e7d2f3200d40048ee1057e002c598832901060b4c00d8607009a0bec16e82e910720dec0a6936f0d9e093c02f93c50c5e06ca1b6c8391eee0a3c1b64387805e23b21c2c37f05d23c2439f833506fe0b4c14982e9005e0e1473e8ffb1d1a0c1c1478f00870b0dfc16982e91e460a74746436d9cfe3a82169c2e9005e1cfc9ef8e6a85270ba410182e905260b4c1bf836d015e00bc39f93df070a386433f812a870b00bc00d8a9b14862a5c54e848f083a12fa169c29305d200bc39f93df05a50db6095867f02fd0bee318862f1a6d0a4e17d829306b30ba4193c37f02550a4e1838292860b0a74a7a42fb8e7e0cd2174c73f0c7d0b6e017975b27110b5e51982d70906121c51742d7946628b424d8da085ab3dac72642cfa73a3ce20fdc6c703f607fc1b1816305ad0afe15f801511610afe1528920855707f40fc9398854b0a941bf81fd0256169c2cc873f0c750a9615285a703fa07e42cc863b272d0a9648781fd03f24e5c0fc81ff0e0e16ca141c59127c109b62a193c884d3116c58c4265a7da082c01c8882843f383410f424780e205fa101c37f1c81073e1ae878c81cf04e407341c385fa54ac15a417d85d614442bf88290f9e20ca0adc2dd277904f66bd801516f904d6241848f196d04a63aa812181222c62069c7d5182d01a60348f9d1f4619847d2406980d219943318fa880d30b6c7cf404d8e7e01340368120809b1cec026406781662c62026c73f00d20d4c03380d301da013409e82be809b034c138804d055e)) (q (ReplayFast.packedGroup 6 0x110c2e684010c75002e00581db0026128407083ff202e037c0dd84bb05c208c42848be68027002c159800b03b64264701800b0e8600b400981db06f60cd49e280cd219a00a41a8402d8e7e002a009c00b0362040439f807e8017042c39e80950216004c01e941500720be4005856503f2039c016802f0e1e0844222844908e60fd40378061170a2dcc06e8a53167a0ec417384512be61ff2030c21100c220a43e781f1017a292c3d88b34817b084440e88290fea1f3ca56864b034101be0da8b6916ca2d841a49405286500b60fc80130016039c04a810b007a00e417c802d002a04040618ac71b1e35cc6c0864b00de1f8c626406f802a081c0dc8cf4805b042c0098095007a505401c82f9012e00b40da8b6916da2d945b094332f3a0ec440e80cd0fea446c0bb93dd168a46dc33a402d839217bc0858013007a00e417c9415012a051404b81f90016039c0e5802d017a1a8c06a881d10521fd488d87cf00de05f427d94c682fb08045878b7716de2dc4175817d21ee0ddc5a387af16ad08062f98b11162e0ec4325925b21ee4f740669297161501be0378a4a81cf14bc14d40bd84020be404b80bd14ae293c528864b01cd080659a85f3160d02f605e88290f9e1ec2016c03d00720be404b8da3040e080459d8a51005a1ec2100c097286620a43e780e70342192c0f8ca4f0f622ce20d0c2c10f62295a073d433104245b440f901d103a1fd42b2866b0c4e11243ba83f50e2e1a040d084c901ce571c52540e7a95a0f2c52780e71671072e0858013007a50540e4809517122dcc2f98b131b46081c52982a7167a0b9c75b41c98216004c01e803905f2505404a8145012e002c0fc810b0aca505417c866f0cda189c06e87750e2e1a0435186d1053607243258b39149e444c5c141c98582295c8898b8c828b025c41d87f5223605145b48b91170a2dcc87b83b12dca139c5ad80cd236e0bc20a2c84522a650cc2bd8b7081ab025c1039761017a2944a198a52817b025c0308097170a2dcc58980dd0fc5025e04b8b8508fe2dca04bc49509062dba04ac10b002600f4a0a803905f200d40058009000e15940fc84ab206e480c1668097059e0fb431385cd07ea17bc2fb8603101e025410683af0c12132c06a83430179035600a8101036a35445638d8f05e212e428a80d4817b02f41ba87cb0f9a21048a986690cde03747f38483170503765c8864b1709004e0858013095614ac0a286a301ba411c044903e81bb12ac0a286a303f203745bd93f6828b426413a820a821711f43a240bd96aa2da45b694cd16c90186030857c805b0184b1c401385c60724a0a856503f2004c6ed80dd0426082c9ca85910b26171c329802d0e0a042c20180bd0891042e0168da301ba15946ed823902161124222854d0aaa0514088825b1ff5069e7b78fab04c6397a0a2c473042215dc14f8339063a0cbc8db81a7028a2cec5c496fd14a1051616a8144834f23ac0da8b690a22069a085c32f033e01a408587b6805b159401640dd8aca00bc351802d8e2e483413687750216045c05e82390395004e171941503e21c1c38181f927121734107863504ce0374009842b0dee10340169388834f069c5a2939116d900b61458f9729de00b20dac33d0202361a016cf8d0b7641ac1cc9073005a38f2009c5650aee004c2ac819d03360f3a06ec4f309820ae2009c28b0c6a159437b857701ba01cc15881b50026156427a82a52c45004e06e8013033e0a243388e232a3a10347cb94ef0d1e421c42787d91d5a41cc7cd41b5836a0efc10d41c98aca07e40ee84ad0b1242ec27984f709f644a414985cd0e06083c10084f5059e53540e4807304360d9a100d38909f644a40fc90bb0aaa072c06e83cf0402498c1b3429383ba12b42b2858909f6006c0fc8445088209b415785551cfa0aa40e5925301ba0a4a171d04f10921d14350964685c302f40ce963685b700e401a811e85a7426422042cf8aee3fac118c1f9079e0a4c11842cd8aa6150c01c8231807a110a0a7c2311ea5049e29086a9029e0ac415a8603024d0b2e80e87e68593136411f42c78f4a03040c3809f06410ae61eb82b784ce1b52157c55f0e2d0a9e3fd8b3c848709c4157423fa9de0d4204cc0bf2175023e5218a9d151e2a7c04893d880c71d0c010808f15ce36d45c88d6b00c654a4b0f83e106662192047c7430132018c07280211512023c64c40e580fe02663a18b2880ff1d0c66880990e8603943a18021048630345ec8f57047e01fc42d424383b6090a072d0231765003e00780e4854b003c15b42a3801e0d1a14fc00f0d2907d600781f48537003ca684295801e0e72149c00f1ee10a36007836484cf003c8b5425f801e4f32123c00f0d5508e600792728457003c1644227801e4c12110c00f1215087e00782a2840b003cb2d41e1801e0c3a0dac00f068906a6007861a830f003c83e4155801e17ea091c00f265103ae00786e68163003c8a140a9801e40aa053c00f10350256007863680af0134b258b4900ae336203fc0ef22364ba417040778c7e159cb00888280532ca4596979d16490086706873f0042078439d802900ee1d0c29190d7014e42b403f8b0f162a2c5c5898aeb0a2e125436c81a90afa447c584407f83c201dc39d807f04ce018a03fc0210e7601dc3a180eb1852078429186490052435c03f80a70352) (q (ReplayFast.packedGroup 6 0x17a490940618852018205dc23501a50266396956a80fb006c19b402f85e62c9a00dc0bb0e1e1c2c11e870b0e221c3c39f807d0176026438281a700720dcc00d8039065e00bc15f857703123f74b00883104da0a7a00dc7110e7e01f4382802f057e006c0f681eb022608ac84d40bb8176015c3858077058102ee39f870b00ae0874197407d8e7e0cbc385807d013309d402b407d9ed20c1c38287110e16015c04c8dcb1b8a0a5c6e94077860e0e1a024c0cf1e4500b6024802d03f200bc35d8361033e24ac00b973f03a60aa430f84fb05490126399802f050e02ec2ca918922ae01240f08897049201cc03e80e105b900b639981f9040e0884104802f0e7215dc8dc802d05aa49f4091905109821bac34d904d00ed0b76928836302c6029a16ac73303f2081c11087390c8a1d540488b2b0f1e2c92169cca7059f024458f423d80ae08f473842cd8e625ac436042c185823ca20d3c05f00ae069c41c423b8e7e0cd4183823a847b0c142b540e3847a038a160c2c1053a0a3c7bd42c19d5e0a4475141a7834e0a7473f8e9e81330c041838098832b02dc68485310726065215ccf7d05223dca15bc1f903fa4e5a159c4370c7d0abe28780150c1d0a4e14982ad02410a9e37496cc82eb1b0c0ba429ba08e111214ac12105271d04a9c414f9c52053c7be428d9f1a38a47c885b11ea507d60fa82878c3e184c9cb42859d823b0c2098e3e850301d41e7427d9bbe00bc84c409584fa426404a427f848251f204ac09504fb00bc6ef409589fe13cc04a84f309fa09f41f741e783d612bc0f3427d8c06437a13acddd1b8e0a746f7426d86c2002a134c48f093626fa05cc3f316fa02e44e141a5830e028c0d881a484af4e24169423d847a0e0a11cc2390476095c9cc87070c7e10dc7c7891b0d9e08547c8426384b241744cb863d0e06423212bc2b504ae048212cc70d087e18fa12bc31504771cfc0188239864e4e5a119c315024108c639893172d6d081604583aa817b02ac10280bc844f278c62b849313c9086e39f93508183031c060843f013a3f74109c703132d08460558313019702acb5b80cb04ad083607980c0841710dc063420582f200249c441cf831a073c9d4420388ee45ba090c2690baa080c0908ba284071cec63d82050406279a102c73b18f6126c026967b18d1080e0108a79009a592c6344197832e0812100c197056d00ae290802a83eb09649cb41c9805e07220b7c14d02dd07c60fd9042832f065c15f41cb8a060a520e4d04504e241e20d8c12d056106ae052903129c5042e0c3832280bf00bc085870b00be1394b3485a32f32002473e80570e2606aa02fc70b005e4264866805f066d06ae12d836c821706ac08585d10c4e06c402b802f1cfa0ca482c909900361cfc0269681219a181a085d799006a3b8482b979900120d6c3138ee100ae0904820810a836b37ac6f68558836306ac1bf8ee883571c2c19b41a18b2a4334b2f4189833e0cba0bec3610ab505de13882ac828b1afc0c041418156111a04cc30d013104e6b4e811e8217042c7c28f77051e3aaa085c10b02720a3c756865f1d5104e67c1865f1f0d042e7bc865f1ee9040e6558c7f175220fc65440938786024a080d42310d5039e65c89f3092211ec6d440e3928608ec79640df802a051c6c340dd8ae655ca06cc4330849035624784931441030e0618015012d033e14e8480812b00d445a8212811f1ccc3fc407f802a2d4a030d05d0b96190202bc01b00ae00bc63b4057805e01fc636873b012a0184026873f005e0354010808f0a32033c5978cdf19c2063436c857f046656f440f868100ae1e04276930e819f013439f802f01aa0084047809500c20364059818d01ba343c885881f0f0243e483b81ab19fe02bc2b096470a42033c34095510405037604a8061009a1cfc01780d50042592c04740d9809a1cfc01780d50042023c04a80612c962d0206ac73f005e036406a8b3e81b3036404a80610e7e00bc0c680dd140a45a450140dd812a01840c6802f016a06ac3bf80ef1fca31ea06cc04d005e31a206ac73f0c5e00c473540bda132112204ac091005e2c6203fc36f005e09a2030c02f174500b6005872f005a02f404a80d5005201fc7f980e700c2368cb9f80d90e5a1ca404880dd105a0a04143905b01c609fc25082da81bb5cfc95a833b01ba3eda04ac095066d02f694891b901564a5405e8501002e535419b402d80161cbc39681f9005e00b4948861f23724a5400b84fb05521b5408185e1044d00b6017800b0e5e036406f80e70202184c014802d0cae1784a9b410183f2002c397802f01ce081c06c82392e7e1cb4030809100fe029c82d833b1f15039e005872f01b2037c03081f901ce01fc4418ff328f607d414140e7a08e02442e680290e0e083c2b2978b29de2c9a06fc1f9006a08e485d828d0226083c2e6888280b708e402d83ce81b3036417040dd8282292459982dd16890356399800a817b46dc94a8ff30a120a1480b80e2812b1c3c005872f005a038c2b2802f003e15dc1979099033e02547f991b7252a0a142808371013306244ca4095a52204e408491de80ff01fc084888280ff07e404c888280df12b42ae801280c3002c0fc806f006a0184232875480df1cbc85d806183ba1d52016c3ff0942037c00585650dc609f40ce82ce8053173483f4013888a) (ReplayFast.packedGroup 6 0x31c07e83270862413c0aa8182826302e401c90991cfa031c45c807c819f02e401c81f90dde0b1a05cc73b0e86018c0ff828f008a188439f804d20ea08240fc82670de20f5c00e80b900ae07a429780590896033c0bd824e8173015c0ef81d700c607fc9ea828f0356015c0ef8063008a1bc40ff828f009a0074103820903ae4f5439f81f9053e4a5427d850b0262191422581a9049e1f0436a80290cb21d2c354900708e60d4405c80911fce208c420949529f22dfa05cc6070172396a098c05703be016403181ff051e0134104873f2cc10166026820900c607e402280a903fe0a3c2ab81ab0c42096c135873f062d011602681b903fe018c14782070e7e07e419682f3008a068c0c38255208205e417f8131049e014c02c816504bd04c6026806303f21cfc0ff828f05e6068c0228207030e41040bc82ff062615442a589950d9a1b4c12f83bd080a04c4286425f8182518a12ac25f00ea07a2100c44926021dcc61381e883ff1cfc03c41cb89660b5a03cc04d0552018c13b81f90e76018411d81ff0412081c0e581270a4200ac36a82010a0e095430f83cf00f2093c0298165062f0304a3182fe83970134154806100c608ec18b81ff040e08240fc8351064e0bf41d590910c06072c133842d0c3e01a20ffd047209a01f2000c00103fd0cce00085c28663000431941838002060a0f0c00103c108660008218844300041104175800205d215cc00105710ade00082b6842b000410a41f5800207d2146c0010519053e000814e850b0004142432f80021aba0d5c0010355042e000810a858f0004163426580020992155c0010555052e000814a865b00049e3417d800205f207bc00101ed0ca600087ac81eb000407a4327800253ba192c00120f10c8e0008992802f000400b432180025d0a18fc0012e7d0c76000892a863700048004319800222ba18ac00127a507c600081f0862700048d5431180023762187c0011bed0c360008df4861700046f9430980023e32183c0011e1d0c160008df08603000438b42ff80023e5217dc0011f150be60008dba85ef00046de42f380020c7a178c0011ea50bae0008f2e85cf0004729429d800238a2147c001063506e60008380809b01341a8873f051e000484c84e529dd0136173873f053a013409080c1171e1cec0dc429d80020a3c7be90590242000407c829d1d4d0a3e0008f7d01a204841478ea685cf426486682e885c7000483a86150c2e37846ef855885c3000475342dd80023df216bc2d704f50a4e00080fd0c620a320b5c0011bbd01b60008f9080c7018c39f816b00da0304667416b80c61cfc0608b2a81a300047b940c18c5e03f2031c73f0526173417482dd0c021cecbb8835100c61444036804d163a05ac5a882ff1725018e00082e905ba1cec01c82b320ea185c2e6802900c603040688dfd1bf604b216ec5cd2cc2018417482dd0e76000403682d51f16018c7298f731ece0bdc50a42dd800201842e6966105aa3e2c49d8b1c85270004030829285b300047b342d586fa015a160c3550581066e261819b04c50b261ff964e858300049cb800102421c1c18a42bf80020ab421b9396855b00049cc429790aa50fa14ac2ad00020a52148c0011e090a1e0008dce850353dc14041f7800200e4948939681e300049cb4051814a03c432c80510131062e66184791975052600086d30d9e0b2207ec0011f2503e60008f9681bf1ce411f80df0122291c3aa40df8e721ccc00082ed03de05f406f82d903ee03f206fc01505da037c56481f7158d037e17681ef0292063405a80150dde0a1c06f8515026e5dbc0c5834d0efe1e0c3c2833901de45b44208f8925060764322910b01f252546c640df802a361c6c4830b01bd0a1e00080b50dde15d429083d91c8509ee0008f8e83b7076c02b4275800237842d5426d800239ea128c0011e2109060008e16830b05640258184847f00040f68eea847b00049ff423b8002220a10ec0090439043e8229099021e112404f94fc8473159405e423383d6002c0f742218b32169c31c82b6818b10c401d80c4843b21f412d42198cbe3e520ffd07920890786114824128a63dcc7be8f531d4e0864714418383063e3a0c4c8a50096093a060d3190ae611ac27e80c0825b00e42e680c081070884005407780023782030c73f00920624823808305d201dc03097712126413a030c0010092020c0c49047007a0ba4217843903fe41d42ca86151bc2377c030812d0512068c0c3803d0f165dc482780790c0609ea0c4c08300920ba403b807d01c71584326408385d2012403b93892f4e426403ec001047d01de33c82a90e0e59a484c90cc8093000400d804927324ffc02fc619122501260008eeb009200041749397013e032401d80c72952006c367807c8093006c0008049272e37846ef809f00ee0c6418b805f04b501f60008f911f1e02bc3a1802103b6044c714825107da0f340718b0f18a629cc5cc902f0a3205b4a1c405f8c3e017a03bc001009251fc9cb405f884e1b3c03440498092428c11c40498092006c383837d00025b14944405780023baa024c2390aae152c2a88545062e5cd2018c6ef2d99006e15a8233000301f400d803100fa0dfc02b80010476020a000c05700be062403b800100923b920d3c035271106261c581891d220a3c781418985220a7474240cf8152)))) (q (q (ReplayFast.packedGroup 6 0x43a2415980020daa0a4c001194104c60008ca6825f000453f410b80022ea2084c001195502e624680b8820708b412580b280335a7415640098c32096cb4e800900320e8a076d0ab01e1039684c827d074210a2070c0011945021e04380c281bb19dc33e82b081af0cc41f680c281a7000406b836905f5032e00081028133157444d408f845e02ca016c02d015501e6000876f0ead003e00780aa802f005c00087390ea9007e000815f191d005e0078001059d003e0008739001e005c047801501862c743aa8b250a2e0cfa007c00f01c2005c39c808f0dee007c8fe844f044201e4016852f043d00b60008015005901e600086f7002a02640ea802d963a2c6c1268754803f005c04786f7001e007c3278079000200b203cc0e102c60d8c0e981d1033a097413d8117094208ec15685cd0c71007e00780e1002e023c37b8473003e058c0fd8363089e074c1c6864f033a0b6c12e81f5055a02fc31f401f8002023c00b8473001e1bdc00a833b00f2007c04cc0e11e5605748fe8221074501e60008739002e003c00a81d500f247f41818b1d16365bd43aa40798002005c016c0150676007e39782fa802f007c007808f00f21bdc1b086bb262e0c7c30f801729c240cc141825b215605c48c48009005a083c11e407986c24a5428486f7202e18fc060401f8d760c72007c015136a026406980010e72003c0f78056801f0d8c0fd81630d7615d429787ab003e09cc03c805301963e242a786ed22e62144058800f0b2e088a065c6bb0a5e1eac03c81630aea41840b5850c80f30d8c0fd81630aea1dbc227855122e601e4065975f0bb9007e3d58363058a14bc0b186bb0aea030c00f8419059a1264286917308ba09ea069c1f10131033e00082ec81330aec39c80151652030c40a88290f9e0264000801506760dd204cc00101861ce440a88290ed61f3c28b86bb002a0d848939317019a5c541bc961125ea15d45208b1b0a5e055c15e83110131032e2ba872f013203741c640c38e8e000464f40bd800207ba05dc1370efe06ba05cc137032902ce00080d2815b09ec14e83c9061102ae00082d2815300cc01a823c812f0004a3c4083800231fa03cc15920d9017e00080c2805700043aa4007800201342e8802b041e50a4003805f04761c1c8c486cf044602ea02fc04d0056411c02f85650e0e018e055844880bf01342e8802b041e00249a886cf20820122026c2ad00be08f2015c0010ba200ac1d082a9040e013411d8707251200a43a286ed0d961b3c3688f8900c601e202cc00100b101f6000823e80f300043a2823b231205ac155807d00f20d8c9298189079e02b40e2805680fb08ec8c4816b0556265c03c836324a606740c483ce80f3015c00081eb03da3f5c3d0406380020aac18f810b261201660f58056809b000401583a1009a01643a286cb02d608440658319208208c202cc04d015600ac1d086a9040e0aac383870102d61564065819f030e080402b404d800200ac15487090e8a4d44367804d06261cbc02c406180022c7a02cd351009101368dc804981fa011610c806c8057426401580450ac202f2022d099005608e410e9394805708ec38381a0804312c4088847080030b543a18063009200ac0ff828f0e7e4d44000401d8cbe01b2000c743009200ac026800100c607fc1898325003a112482385d30ee6413c39d86a90f16065c022401d80920074823874300c600ac0ff8325051e0134000802100ae01648ed9069266646cc46581490f5204bc03088f100f9016602b874300c60ba401583890092007482381ff064a0a3c000873b00b2018408c811100f201f4840829280fb11c41a740798152112c0b3406185d21d0c0318049005607fc147874b00d101663a18049009a171c03c820e803b1cec03082e9005600043a18049009a03b4031801d03fe0a3c02c844b049e04643a540618e86012401582e903fe018c147873b0d7a0162015c00100c242aca438057022e01a40248061013e096c2c98601290e00e4a4190ab1c62000402b811702121cfc3a180630e7602ac236801d03f2020c010860300fa00ac3288097036618bc7ed402b81661aa4015407d8e8600040728cd1199e322441f8b2880c3018439d80490002015c08b807d2f4a180437a806880fb1cec03082d50e86018c18a828f00920aa405c95fb038601f205cc74300c60b54147827904ee0aa418a800100ae045c0fc82a30cb201a42e3947d0da60f5c0cb968680c31d0c0318061026102a60ed8001800201260248294800302a400085c7041e033c03cc7430d9e02e2000c165015205e40bd90470e7e086c16a874300f2018c0008313089105ee0bd817902ca02a40d182350f5206ac4658165019e1cfc16a874300f2072473781ca835702a40b2817b03461b7c11a41a382f602a4823874325a6089c13d417b82f202a4067873f285217443a18079056105e60b280a92905059e11a892482cb02a439f82d50e86033c031828f0642411c18a864d00f904c616a828e819f1d0c02640b9807207fc15840a985aa02a43a18062815304c400e8209019e02e401c805703f20dcc36187a51d2a031c163828f062a153c2a480a900c241640b381652d9e457441581e882cf015c0f281df0b0e16140b382c90bc61964034416581721b0c14780610262007482c8351007207e416386f10de6) (q (ReplayFast.packedGroup 6 0x4d541d08039004a09642e682630aae07940c4822b2abe07aa013c0030032521c1608026808304d40c5403182ce00545c24027803a00640f280030566379c0f54025803a006401280d7015a030c30181e4804b000c00c873d0565007600c80cf003a0cbc06b80030b82009403b816b00ae07c413140258032007406b87a500061704067832f013615c4056816b00ae030caaa8263037e03a200ec00304160062001c0030032007401c80312631000e0128019003a01dc0b5800304fe076c0618047006203f402b8027086a1274254883102ea02f404e8fdd00f214b439596eb205a0112013c031018e0062012c0470062006421880c68007006400e80470062031c41886c3081a10c421a8fdd051a51f43018019008e10c414e8031019e0074206828d2f4a0a2ca3e80c300ca000c00a81e10552038c193903c800703f414e82f100860b6430582e1004a007402382b7003201acbd285c7029e010406e828b03520bfc10b80d10f3e0bd43b887a30006094a00ec0f1003242ac17f80fd003a077c02380190062031c14e80f105c2103407e82eb018a0c2416e8299004e1e643ec88a70d9e0c9a023c031019e00641978047018e4c640fb9613058501462a383a104ad011e0618031019e0cbc00c91cb015900c607e80190046011c0f38183006202fc028813f08760b7cbd280ec80a3008c02381ea8063011c0118030808f008c07e801903ca180c0c14041853a0b840b682dc8063030c00c829d04f602b41e6804700d9008e00c811700ad008601882a702b9006600c8021004603f431780410eea001c028899100de0d2c0b2406f804203f4317863100461fe40af8327028d01462b283008083008407e863103a10066011802101fa0064099803d8e7a0722011c02101fa08f411d8019208e008c01e84a507be0114922824e807b008411d80fd0032047c94881e68047008411e9099074205ac11d80fd0032414482785612b32008c256851d1092047c02881e68047008411e9051209e158400396cf00ae005e0e580170311008607d82ad007a008ca468023018600840ed402380de03ec01e8019095618fc38380f90dee0ab42e692cf0786008403680f305ce0a7413682ff0082175c0118265208e0a2c184894105c1008e2d7822900460e5c3b0406f807a01bc00c4021807a008407d82ad003212ac31f870d00ee03d40b5905d0c061b341ed806f023606f41f281c3016608940a74021807a0064010806f8222015a010c6d3003203ec072870d0236008415685cd02d601dc0ee81d5002e072c31e905d0156067c0e0885505f5008607d803d055a039438685cd003200841329047034a047435183270e6612b46668cc9176207cc81e4021823600f407d82ad01ca173400c85f90e660494037863d0c2e1cf401092eb031101be01e801901ca1c3420684ad085e001c26a806e824b184c32984a1259d039601e80190c7e1034256842f000e2644037c327173900f607d82ad007a01bc84c80e5024e413a072c06f01f600f41568603208d01be07d803d01ca0064092811f055a02b409c80c311f63ebc037815d101e3e2497581b28273006407280fb015a030c01e873d024a071c3018707055a099439982d100160622072c63f01ca04e40f5c0ad018506964ba86048273039401e80fb055a0f0c09c826505161e9c36780f9064e32e414286f712820c2209cc6030079039607d82ad213241443d382fc807b03ec15680d7213200f482882fd0f4e18fc01ec0d701f60ab42e6816b00ee10e401e80538aae084a01ec0fb055a00f40148332807b0064092811f01ae03ec15680e5037e426401e82ab0272014c38381a482730ab40f580d681f7006409c80a5003207ec219842f0956030c07d935103fe1efc187830b07960bda0ffc2f9060a0f2c18640fb803203ec0fd816b03fe057430c843303d301dc0f441ff8866074a0fdc63f1e8a06be38681d281f712b439e863e81eb1704255863c814b18648ab87030b8218f42b2807702d6265200cc0cf01f60064052816b01ea07d403b8057035e1c0c0f880d8835f033c05280fb03ea03d4b4e82ad0b9a015c155802902ba462422b81af1f1107d6239832a814b033c00c80f501f608ec05280570b0e001c0fa815d035e033c07a823b252202940188f8883eb1594153830080330064067908303a1006606780f5003205ac31f80cf01f6173423980f51e8a01dc31e870d20ba134419581f1837e01f20f7c24104a20f2c18341db853a076c03641ed817a015a0f5c24f208d03ee14e827b01f60b9a0f4c2110645046e08d82a1019d079e13d866105fd07960f28057022602cca3e832883cb015c059811303bf0b7414e823705d5076e1e5830883af09ec0a1c06d078e0c22068c2f105fe085c3cf87712dd2050c068882d064d074e156807702d61efa0bcc3b5018505c629280c281ab03540bc849b02e102c605882a483a320dc0a4400180020a5a06fc00101bd072e0008232825300040944175800205d20e4c001055d071600084de838700040f340d58002035209ec001027906e600088ea8367000447441af800224a20d5c0012a89068e00081ec8343000449141978002247a0cac0011241062600081ea830f0004695417b800235e20bcc0011af505c60008a1c82cf00046c04165800236320b1c0011595057e0008b6a82bb) (ReplayFast.packedGroup 6 0x2a42228027041e0ad40bb86812a2e007a013c5910b821734a27802681b7131403994130b9e040206cc41701ab0004021403f802a04c424780150262160400a80ab0216207c3c0803e812300ac0b4809100b1034e069829b0479034e06382ad0c320214063822f00fa5192063c5cd2851024e2398499018e121c00e404b8096024a068c17100461622062c3ff0189033e03f80fc80df0ebc03740c9807602fc72b40c782f211ba062c17908d5030e07981a2817b03cc05e406380c6033a02fc05f019d021e04380ce817f12b406740b18942033a056c4a7019d02a608c80ce8147045406740a183ba033a04fc113019d01c603880ce80f701ec067409d81b6033a04dc10d019d025600082e280270004009400983fa0022047c56f039d00362a1800c80830244020408b80025982014c00100510226000907e810b00048ab4081800218ea03fc0010c7d01f6000918880eb000447d407387860eaa037c3f1018501ae1f480c280cf0e6c06140638956030a02fc0890185016e29580c280a701fc0c340518342005445940458dba06b2020c045002a042c020808300a200040654051802a04840ad812f0a46054c39986bb00860b940a48051262e0ce499380ef215a20742bd80c280a315d400a85230e66010c17281490ac21bbc25e91d7074a000c06f809d20fe41040784045802a042c0208083008a010c8e1812f2c961ccc084404582c2005402085790dee032c09d86ef0216020c0ca812f0312477419c80450166148435486bb1f120a949fe907f0c3e04aa022c015025e442c410916d103e1fa48ee8339032a05bc06190ad03a21aa47c48261209a048c1c8862d04060072020c04122f606342bc815d002a15e40228121269604bc0db81a3235d010600a810a8073030c25780ce804b021406740238952030a00cc18301f9002e08f80ce8003002c0298001003208f401190470ba6000c054853d0409008e00080190476010403180030002006411e94530152002c06780410046083c012806f011607b49a08039065500960008019047a000c184945300da002c061873d078e12dc13d40238002006411e85d10002020400cc003000202a4005814b0e7a010400087330006002ca29802306020c6c37280f9003205140698e9505120ae4158812880331cf4020800100460c0400c800b017a04aa011c003000202a435193948003000401287d080031c1c3818023000209ec15685cd000600d410781a702d601dc005804100a206c482e85591e4e0ffc39e81ed0116017a028c73d0046000413d82ad0b9a000c01a820f0556002c0208051079e07b402d853d01160ee2028c023055a17340018035041e002c03a81ec8003008c15685cd000600d410781a702d601dc155800b00820004381870700a206c41e7807503ea07b2028d05d01b23c9a000c70302d601dc005800101b2067439e807c8003008c15685cd02d601dc012800b00824b3c793861720ba028c0ce90850e6a0002012c00300821ba402881a70b9a0e84012816b23ae42c431e402580a217340018035041e069c01182ab004a002c029c73d03d901460d78023a90e000c019800b0082008c1608437087a10ac028812d28a6025406185510a9e37946f483c70369008e00580c6801f01e4156400b801e01e400580a1035d003e02b8067001e01040e9800a801f002c2e6800f013e000a007c05700461cf400585cd0556015c020807702d6014c0018035285201cc007805900d6417431e406b837a026a007c73d001e0162029c0c30016173429e809d209e0cc2005c0a1001602b411e806b011d002e050823d0016015c06190510612014c03c806c815b0284040c0810475014e1e3805280df147c26a400b814208ec11e8057008201bc180831b0aa61b8c3ba877b021e1dcc00584ad209e470c0c4406f847608f415b80ad0c4601bc099800680df015c211806f2132411c003869d048e02242c28155211502b611e804108921dcc03740a180ce015a04fc089285102760429428801f003c005409b837e0704053408f8d464fca040c0411e360c02037d04f0d5a4262035c0890005016e06780d509260054134813c8073121c2498039002a05ea020c5630aca01ac17e805b010201040a180c28083159402d800300de15042af8057021a4a3c020408180d601e6a29800280df158c2b2806b05fa016c239855f019e01bc06181ed0e1214b403c945307d60ed419380e680f3033c03780c308e60bf40f6852d07d2141c0c0406f892e123409e406b8e12006a033c1130005016e02d80af0e1a08f42b1856505fa016c13d80030e12019c08c805680cf0544193871480b7159417380c70e1a016c33f800280b709ec08b812a80a709ec011c119004501161af97410089011e09b93a9069a1e3405782ca808b1b1cab18271099a187c033952f0162106a021c1c5165500ee0f180ce800300040ac82fa8073124c2438b78804f0924047402581020a02010c2ad047a5cd482286190e06258200ecb25002a038200cc09f0041005e3288015037100362a7854900a5000e00c8003002e00ec21e85cb075a0034064809d014218fc4ba80eb04e9005e00e80030032009412c802703f200e49aa85cd0742015c08b80d702d609fc1318557013a580402181d50336016c84480168087000c00e801900ae045c01381f902d6))) (q (ReplayFast.packedGroup 5 0x28c9228102805f425c0ae4005800a00ba01cc005164d00c62e58080804f0304021402380b601aa010c4950061007e2f9806c803b0184002c0050332009a002c027000a007424c832a803b00f40018005016a009c2ae80d100460bbc1738487020e031400e401583ce03f2002c03d004e157405f8005007215c400080030086027c31780fd04f611fc02f80b3018e05ac02680210486034a002c027007200ec00a812f00aa014c0028027002a042c00e903d015a04dc00f80cd0399007e0138045004e04dc00a80050216063408490b50db245a400f8083007e0ce404781490aba0ffc023403f84e2133419281ba8073009c01f80bf002a0524013803f007202b40138739008100fe01e8099004d0016002803e808300740138015021253ac022403f807e00f6013803d019d00fe01380a1017e0262002c00500aa021a002c04f03a2010401f8027002a01ec02881970106053402981090d6e01142b68515026e02dc25c862d0db2488c341868700ca14dc0c7819101761d4c88d880b0fde4a8c2ed916d0c8e00140ec40658db215b428a84b92ede0d743bf877910da1f743e181d907f24a8a029c739004d0106027804100a60054097903d01720522029c0530d024f5c0134053807e01040298055aa4e009a029c015025e40f409b8015025e020c81e806504dd013e0278071004e1264177404f807e010402a8043004e1ce4037808d010e005400180b500ba024436c8163009e014a048c01518c204dc097408d80ce5302043c015207901be03780150d5240f2037c681004e008c0b8803f002a12e439c86cf00f604dc47b85150ffe20243ac80830212053435b856d02e6202c02e806e80f7010400a812e80e3009c39e803f0082009c2ae80d10132127c0218027002a04bc041801d0e720054046810880ab1cf401340458e7a010a020d70d004d00fe0138739007e1cf40218fd3003e064c00a81ab1f8100fe7e9801f004e1cf40218739007e0054050812f021215b402080bf0089010600a81090ada010c013864301320102022c1492a4e011481e4041a07a01140a4403f80aa009e0488015026202ac085812f007e0524013903d0082148c00f91ff021201c4399804280e3010400f80ff0a2e019c8664027802a0244097852f002a04c4055810b0006024409780d50dee009c0658071018602a4043849504f501c60c680d902423f9c40e80ef002a020c96c801f249a1bbc00a8083050e0ce41d086bb030a0a443628ed8804f00540558003012204bc013809721a9009e06a8015026202ac01f814900060244097802701864352013c0d90242021c012807100f6036c02b807b004a) (q (ReplayFast.packedGroup 4 0x415f888b047a05ac219861903d2057424f8016800b000400480bf02ba004c00580090162018c05f8005001a0afc01d842f03de009402c817d0fa100360058009001a018a002c00b0012018c002800d803e02ca002c01b0086004c00480bf000a08243178ef500520164006817d255600b2002c0270242006c0218009017e11cc21790cd005600e4002901e8037004c012817e802700240548002801717bc0048063017e11cc00080430c5e19bc4229153281e00aa004c03f002600242ae80450b960224004855d1136002cb13809b0005002e19980090aba00fc44d8585008a00c40648571002600f436786cd0042002c01b9413097a012c122801a8043172ca4593d700e500260048040802700fc2228009007a00841568013012a1574020403181420262009c54500250026004803f007a000c0188445047a011495085d30ac201ca018c021055a1734014800d1f11008630c80850062075a004c03f007a1cbc39c802100060ccc00a945300120ab2010c02104f501160a0823a808300040ae403d807e0104199803f008200f403e88970052184c06282ad013a096a01ec03f088a08f411d8069208e4a4401e40418002010c31780fd0b82022c007403f80ae027c001402188fe008201ec05f0015005e00b865905fd00ee11e80f10092) (ReplayFast.packedGroup 3 0x10086000c03f80c08007001c00180190012001c0028003087a035c019843f00fa075c03b816b04f601b410a800d02f240e4394800a801b000c003802280173f7410640098006001c00c8007000a002401482ad252203da004c003000e0cca001c009000e002c052800321560052001c00b014a001424c8007088a019ca0980028017003c005807901e1002e00280750006041c049400984f6001e0018009006a07e4002800928a607d402e847300ae030c05e8157000e02bc10681070022029c19c8105003a1d9c3e58374800f0004003802e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35468 : (runProg 6 (evenMask 217) (s35468,get4 s35468 0) p35468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h24 h30 h46 h56 h64 h74 h78 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4829,Z883,Z883⟩,⟨(R u109 Z1924 109),Z5290,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z6657,Z2670,Z2670⟩⟩,⟨⟨Z181,Z3984,Z181,Z181⟩,⟨Z1301,(R (R Z4970 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2056,(R (R Z5523 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2946,(R (R Z7173 u16 16) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4252,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1494,(R Z5071 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2234 107),Z5632,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3185 128),(R Z7349 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z613 u74 74),Z4588,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5171 u78 78),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5769,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R (R (R Z7646 u24 24) u88 88) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u87 87),Z4863,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1969 u46 46),(R (R Z5338 u23 23) u87 87),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u113 Z2725 113),Z6788,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u30 30),Z4991,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2079,(R (R Z5543 u23 23) u87 87),Z2079,Z2079⟩,⟨(R u124 Z2984 124),(R Z7223 u74 74),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4382 u23 23) u87 87),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1516,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5664,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3235 u64 64),(R Z7392 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4733 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,Z5206,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z5818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R (R Z7675 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1019,Z1019⟩,⟨Z1990,Z5365,Z1990,Z1990⟩,⟨(R Z2785 u86 86),(R (R (R Z6920 u16 16) u24 24) u88 88),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4157 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1367,Z5013,Z1367,Z1367⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5566 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7258 u30 30) u74 74),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨Z1578,(R Z5126 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2315 109),Z5696,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3306 128),(R (R Z7444 u30 30) u92 92),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z753,(R Z4761 u78 78),Z753,Z753⟩,⟨Z1833,Z5239,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6108 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3609,(R Z7744 u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,⟨(R u22 Z1102 22),Z4927,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2032,Z5407,Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R Z7005 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨Z1419,Z5045,Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z5597,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1614,(R Z5148 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z5736,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R Z7531 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z820,Z4787,Z820,Z820⟩,⟨Z1876,Z5259,Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R (R (R Z6460 u24 24) u30 30) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4839,Z924,Z924⟩,⟨(R u109 Z1936 109),Z5301,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2687 49),(R Z6714 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,⟨Z1306,(R (R Z4974 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2060,(R (R Z5527 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2964,(R (R (R Z7179 u16 16) u30 30) u74 74),Z2964,Z2964⟩⟩,⟨⟨Z381,Z4292,Z381,Z381⟩,⟨Z1498,(R Z5076 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2239 107),Z5642,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3196 128),(R (R Z7358 u16 16) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4618,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2483,Z5777,Z2483,Z2483⟩,⟨Z3458,(R (R (R Z7650 u24 24) u88 88) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4869,Z989,Z989⟩,⟨Z1975,Z5342,Z1975,Z1975⟩,⟨(R u56 Z2736 56),(R (R (R Z6820 u24 24) u30 30) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1342,Z4997,Z1342,Z1342⟩,⟨Z2086,(R (R Z5549 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u124 Z2988 124),(R (R (R Z7233 u24 24) u74 74) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4392 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1549,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1549,Z1549⟩,⟨(R u107 Z2275 107),Z5670,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3239 128),(R (R Z7411 u24 24) u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4739,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1780,(R (R Z5225 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z5838,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,(R (R Z7682 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4911 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1994,Z5372,Z1994,Z1994⟩,⟨(R u56 Z2792 56),(R (R Z6934 u24 24) u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4168 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1403,Z5019,Z1403,Z1403⟩,⟨(R Z2176 u46 46),(R (R Z5572 u23 23) u87 87),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3045 107),(R Z7272 u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4465,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1585,(R Z5130 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z5708,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z7453 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z764,(R (R Z4770 u23 23) u87 87),Z764,Z764⟩,⟨Z1850,Z5245,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R (R (R Z6248 u16 16) u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,(R Z7776 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z1255,Z4931,Z1255,Z1255⟩,⟨Z2043,(R (R Z5509 u23 23) u87 87),Z2043,Z2043⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7037 u16 16) u74 74),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z348,Z4216,Z348,Z348⟩,⟨Z1427,Z5056,Z1427,Z1427⟩,⟨(R u43 Z2221 43),Z5606,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3141 109),(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z565,Z4534,Z565,Z565⟩,⟨Z1621,(R Z5152 u78 78),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5745,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3397,(R (R Z7570 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z4814 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1884,Z5266,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,Z4848,Z933,Z933⟩,⟨Z1953,Z5312,Z1953,Z1953⟩,⟨(R u49 Z2700 49),(R Z6758 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z190,Z4048,Z190,Z190⟩,⟨Z1311,Z4980,Z1311,Z1311⟩,⟨Z2064,(R (R Z5533 u23 23) u87 87),Z2064,Z2064⟩,⟨(R Z2970 u60 60),(R (R Z7186 u16 16) u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z388,(R (R Z4371 u23 23) u87 87),Z388,Z388⟩,⟨Z1505,(R Z5081 u78 78),Z1505,Z1505⟩,⟨(R u43 Z2243 43),Z5653,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3200 128),(R (R Z7365 u16 16) u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4648,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1731,(R Z5186 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z5788,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R (R (R Z7655 u24 24) u30 30) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z4882,Z997,Z997⟩,⟨Z1982,Z5351,Z1982,Z1982⟩,⟨(R u56 (R u22 Z2750 22) 56),(R Z6843 u92 92),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨Z249,(R (R (R Z4134 u23 23) u78 78) u87 87),Z249,Z249⟩,⟨(R (R Z1356 u74 74) u92 92),Z5003,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2096 u120 120),(R (R Z5554 u23 23) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2999,(R (R Z7238 u74 74) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z466,(R (R Z4403 u23 23) u87 87),Z466,Z466⟩,⟨(R Z1568 u78 78),(R Z5116 u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2303 45),Z5678,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,(R (R Z7426 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z724,Z4750,Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z5229 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z5856,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,(R Z7695 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4915 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2017,Z5381,Z2017,Z2017⟩,⟨Z2830,(R (R (R Z6972 u24 24) u88 88) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z304,(R Z4186 u78 78),Z304,Z304⟩,⟨(R Z1409 u92 92),Z5027,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2195,(R (R Z5580 u23 23) u87 87),Z2195,Z2195⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4472,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1598 u23 23),(R Z5136 u78 78),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2324 109),Z5712,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z775,Z4774,Z775,Z775⟩,⟨Z1859,Z5249,Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R Z6284 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,(R Z7784 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,⟨Z1281,Z4942,Z1281,Z1281⟩,⟨Z2048,(R (R Z5513 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2893,(R Z7061 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z352 u87 87),Z4224,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1436 u60 60),(R Z5061 u78 78),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2225 43),Z5610,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4552,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5159 u78 78),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5755,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3413,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4818 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,Z5270,Z1888,Z1888⟩,⟨(R u56 Z2640 56),(R Z6574 u30 30),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z4858,Z960,Z960⟩,⟨(R Z1964 u46 46),(R (R Z5332 u23 23) u87 87),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2714 113),(R Z6775 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4072,Z194,Z194⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨(R u56 Z2068 56),(R (R Z5537 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2975 124),(R (R Z7193 u30 30) u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z397,(R (R Z4375 u23 23) u87 87),Z397,Z397⟩,⟨Z1510,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1510,Z1510⟩,⟨(R u43 Z2249 43),Z5658,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,(R Z7373 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z634 45),Z4704,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,Z5199,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z5795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R (R Z7669 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4897,Z1004,Z1004⟩,⟨Z1986,Z5357,Z1986,Z1986⟩,⟨(R Z2781 u120 120),Z6870,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4144 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1361,Z5007,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5560 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7251 u74 74) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z475,(R (R Z4419 u23 23) u87 87),Z475,Z475⟩,⟨Z1572,(R Z5120 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z5686,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7432 u24 24) u88 88),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4756 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),Z5235,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z5965 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R (R Z7735 u30 30) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z4923 u23 23) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2022,Z5395,Z2022,Z2022⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z6976 u24 24) u88 88),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z328,(R (R Z4198 u23 23) u87 87),Z328,Z328⟩,⟨Z1414,Z5035,Z1414,Z1414⟩,⟨(R Z2205 u74 74),Z5590,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u45 Z3108 45),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z547 107),Z4484,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1604,(R Z5142 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z5724,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7513 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z810,Z4782,Z810,Z810⟩,⟨Z1867,Z5253,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6366 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,Z7819,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z177,Z3926,Z177,Z177⟩,⟨Z1287,(R (R Z4966 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u56 Z2052 56),(R (R Z5519 u23 23) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R Z7066 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R Z1489 u30 30),(R Z5065 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2229 107),Z5623,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7341 u16 16) u24 24) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4572,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5165 u78 78),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2435,Z5761,Z2435,Z2435⟩,⟨Z3433,(R (R Z7640 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4825 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1898 45),Z5276,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2663 124),(R Z6585 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z894 22),Z4836,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 Z1925 109),Z5291,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2674 124),Z6660,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z182,(R (R Z3996 u23 23) u87 87),Z182,Z182⟩,⟨Z1302,(R (R Z4971 u23 23) u87 87),Z1302,Z1302⟩,⟨(R u56 Z2057 56),(R (R Z5524 u23 23) u87 87),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2952,(R (R (R (R Z7176 u16 16) u24 24) u74 74) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4260 u23 23) u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1495,(R Z5072 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2236 107),Z5636,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3186 128),(R Z7351 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4600,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1678,(R Z5172 u78 78),Z1678,Z1678⟩,⟨(R u128 Z2477 128),Z5772,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3454,(R (R (R Z7647 u24 24) u88 88) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),Z4866,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1970,(R (R Z5339 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1333 u30 30),Z4992,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2080,(R (R Z5544 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u124 Z2985 124),(R (R (R Z7227 u24 24) u74 74) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4383 u23 23) u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1517,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1517,Z1517⟩,⟨(R u107 Z2272 107),Z5665,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3236 u64 64),(R Z7393 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4734,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R Z5222 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z5822,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,(R (R Z7678 u24 24) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z4908 u78 78),Z1025,Z1025⟩,⟨Z1991,Z5367,Z1991,Z1991⟩,⟨(R (R Z2786 u86 86) u120 120),(R (R Z6923 u16 16) u30 30),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4159 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1371,Z5014,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5567 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7259 u30 30) u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨Z1579,(R Z5127 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2316 109),Z5697,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7445 u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z755,(R Z4763 u78 78),Z755,Z755⟩,⟨Z1837,Z5240,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6156,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,(R Z7754 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,⟨(R u22 Z1105 22),Z4928,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2035,Z5410,Z2035,Z2035⟩,⟨(R u56 Z2846 56),(R Z7006 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z341,Z4207,Z341,Z341⟩,⟨Z1421,Z5046,Z1421,Z1421⟩,⟨(R u43 Z2214 43),Z5600,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3134 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,(R Z5149 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2361 109),Z5738,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R (R Z7567 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z821,Z4791,Z821,Z821⟩,⟨Z1879,Z5260,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u86 86),Z4841,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1939,Z5302,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z6715 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,Z4012,Z187,Z187⟩,⟨Z1307,(R (R Z4977 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u56 Z2061 56),(R (R Z5530 u23 23) u87 87),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,(R (R Z7180 u16 16) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z383,Z4312,Z383,Z383⟩,⟨Z1499,(R Z5077 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2240 107),Z5645,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3197 128),(R (R Z7360 u16 16) u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z5778,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,(R (R (R Z7652 u24 24) u30 30) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z4871,Z991,Z991⟩,⟨Z1979,Z5346,Z1979,Z1979⟩,⟨(R u56 Z2745 56),(R (R Z6823 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,Z5000,Z1351,Z1351⟩,⟨Z2088,(R (R Z5550 u23 23) u87 87),Z2088,Z2088⟩,⟨Z2990,(R (R (R Z7234 u24 24) u74 74) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z429,(R (R Z4396 u23 23) u87 87),Z429,Z429⟩,⟨Z1552,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1552,Z1552⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5671,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3241 128),(R (R Z7423 u24 24) u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4741,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1781,(R (R Z5226 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z5845,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,(R (R Z7683 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R Z4912 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,Z5374,Z1995,Z1995⟩,⟨(R u56 Z2795 56),(R (R Z6959 u24 24) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4172 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1404,Z5020,Z1404,Z1404⟩,⟨(R Z2177 u46 46),(R (R Z5575 u23 23) u87 87),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7275 u74 74),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4466,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1588,(R Z5131 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z5709,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,(R Z7456 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z772,Z4771,Z772,Z772⟩,⟨Z1853,Z5246,Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z6252 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3617,(R Z7777 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨Z1258,Z4935,Z1258,Z1258⟩,⟨Z2044,(R (R Z5510 u23 23) u87 87),Z2044,Z2044⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7054 u16 16),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z4218,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1430,(R Z5057 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2222 43),Z5607,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z573,Z4536,Z573,Z573⟩,⟨(R Z1622 u87 87),(R Z5155 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5746,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,(R (R Z7571 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4815 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,Z5267,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u86 86),Z4849,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1956,(R (R Z5328 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,(R Z4052 u78 78),Z191,Z191⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨(R u56 Z2065 56),(R (R Z5534 u23 23) u87 87),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2971,(R (R (R Z7190 u24 24) u74 74) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z390,(R (R Z4372 u23 23) u87 87),Z390,Z390⟩,⟨Z1506,(R Z5083 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z5654,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3202,(R (R Z7366 u16 16) u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u45 Z628 45),Z4676,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1742,(R Z5192 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z5789,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R (R Z7656 u24 24) u30 30) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z4884,Z998,Z998⟩,⟨Z1983,Z5352,Z1983,Z1983⟩,⟨(R u22 Z2754 22),(R Z6849 u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z258,(R (R (R Z4135 u23 23) u78 78) u87 87),Z258,Z258⟩,⟨(R (R Z1357 u74 74) u92 92),Z5004,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2099 u120 120),(R (R Z5557 u23 23) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3011 43),(R (R Z7239 u30 30) u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z470,(R (R Z4404 u23 23) u87 87),Z470,Z470⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z5117 u78 78),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 Z2306 45),Z5679,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7428 u24 24) u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z741,(R Z4751 u78 78),Z741,Z741⟩,⟨Z1807,(R (R Z5230 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z5862,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3581,(R Z7697 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),(R Z4916 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2018,Z5385,Z2018,Z2018⟩,⟨(R Z2834 u120 120),(R (R (R Z6973 u24 24) u30 30) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z305,(R Z4188 u78 78),Z305,Z305⟩,⟨(R Z1410 u92 92),Z5028,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,(R (R Z5586 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7296 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4474,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1599,(R Z5137 u78 78),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z5715,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R (R (R Z7503 u24 24) u30 30) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z776,Z4775,Z776,Z776⟩,⟨Z1860,Z5250,Z1860,Z1860⟩,⟨(R u113 Z2558 113),(R Z6288 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,(R Z7787 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,⟨Z1283,Z4943,Z1283,Z1283⟩,⟨Z2049,(R (R Z5514 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u49 Z2898 49),(R Z7062 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z353,Z4229,Z353,Z353⟩,⟨(R Z1437 u60 60),(R Z5062 u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2226 107),Z5611,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4556,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5160 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5756,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3417,(R (R (R Z7634 u24 24) u30 30) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4820 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z5271,Z1889,Z1889⟩,⟨(R u56 Z2647 56),(R Z6576 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z4859,Z970,Z970⟩,⟨(R Z1965 u46 46),(R (R Z5333 u23 23) u87 87),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2718 113),(R Z6776 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨(R u56 Z2069 56),(R (R Z5540 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2976 124),(R Z7200 u74 74),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4376 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1513,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1513,Z1513⟩,⟨(R u43 Z2251 43),Z5661,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3229,(R Z7380 u16 16),Z3229,Z3229⟩⟩,⟨⟨(R u109 Z657 109),Z4708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z5200,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z5796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R (R Z7670 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4903,Z1005,Z1005⟩,⟨Z1987,Z5358,Z1987,Z1987⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6885 u16 16),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4150 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1362,Z5010,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5561 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7254 u74 74) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z477,(R (R Z4420 u23 23) u87 87),Z477,Z477⟩,⟨Z1573,(R Z5121 u78 78),Z1573,Z1573⟩,⟨(R (R u45 Z2312 45) u46 46),Z5688,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7434 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4757 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),Z5236,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z5994 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R (R Z7736 u30 30) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R (R Z1091 u86 86) u87 87),Z4924,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2025,Z5396,Z2025,Z2025⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z6978 u24 24) u88 88),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z330,(R (R Z4200 u23 23) u87 87),Z330,Z330⟩,⟨Z1415,Z5036,Z1415,Z1415⟩,⟨(R Z2206 u74 74),Z5592,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u45 Z3113 45),(R (R Z7311 u16 16) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z548 107),Z4492,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1608,(R Z5143 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z5727,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R (R Z7522 u30 30) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4783,Z811,Z811⟩,⟨Z1869,Z5256,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z178,Z3976,Z178,Z178⟩,⟨Z1292,(R (R Z4967 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2053,(R (R Z5520 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u113 Z2934 113),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4246,Z366,Z366⟩,⟨(R Z1490 u30 30),(R Z5066 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2230 107),Z5624,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7343 u16 16) u92 92),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z596,Z4582,Z596,Z596⟩,⟨(R u128 Z1655 128),(R Z5166 u78 78),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5763,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3434,(R (R Z7641 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),Z5277,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,(R Z6590 u30 30),Z2664,Z2664⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z4837,Z907,Z907⟩,⟨(R u109 Z1930 109),Z5297,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u120 120),Z6662,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z184,Z4004,Z184,Z184⟩,⟨Z1304,(R (R Z4972 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2058,(R (R Z5525 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2953,(R (R Z7177 u16 16) u74 74),Z2953,Z2953⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4280,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1496,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1496,Z1496⟩,⟨(R u107 Z2237 107),Z5638,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3188 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4604,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2480 128),Z5773,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3455,(R (R (R Z7648 u24 24) u88 88) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨Z1972,Z5340,Z1972,Z1972⟩,⟨Z2731,Z6801,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1338,Z4993,Z1338,Z1338⟩,⟨Z2082,(R (R Z5545 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u124 Z2986 124),(R (R (R (R Z7228 u24 24) u74 74) u88 88) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4384 u23 23) u87 87),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1518,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2273 107),Z5666,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,(R (R Z7399 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4737 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1774,(R (R Z5223 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z5830,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,(R (R Z7679 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R Z4909 u78 78),Z1031,Z1031⟩,⟨Z1992,Z5368,Z1992,Z1992⟩,⟨Z2787,(R Z6924 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u86 86),(R Z4160 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨Z2155,(R (R Z5570 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R (R Z7261 u30 30) u74 74),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1582,(R Z5128 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z5700,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7448 u92 92),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z758,(R Z4766 u78 78),Z758,Z758⟩,⟨Z1841,Z5241,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R (R Z6172 u16 16) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,(R Z7771 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨(R u22 Z1114 22),Z4929,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,Z5411,Z2038,Z2038⟩,⟨(R u56 Z2852 56),Z7023,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z344,Z4208,Z344,Z344⟩,⟨Z1424,Z5049,Z1424,Z1424⟩,⟨(R u43 Z2217 43),Z5602,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3137 109),(R Z7328 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1619 u87 87),(R Z5150 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2363 109),Z5741,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R (R (R Z7568 u24 24) u88 88) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z822,Z4794,Z822,Z822⟩,⟨Z1880,Z5262,Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u86 86),Z4844,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1943,Z5305,Z1943,Z1943⟩,⟨(R u49 Z2693 49),(R Z6732 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z188,Z4032,Z188,Z188⟩,⟨Z1309,(R (R Z4978 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2062,(R (R Z5531 u23 23) u87 87),Z2062,Z2062⟩,⟨(R Z2968 u60 60),(R (R Z7184 u16 16) u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z384,(R (R Z4369 u23 23) u87 87),Z384,Z384⟩,⟨Z1500,(R Z5078 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2241 107),Z5646,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3198 128),(R (R Z7362 u16 16) u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4632,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2503 49),Z5781,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3462,(R (R (R Z7653 u24 24) u30 30) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,Z4876,Z992,Z992⟩,⟨Z1980,Z5347,Z1980,Z1980⟩,⟨(R u56 Z2748 56),(R (R Z6824 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨(R (R Z1354 u74 74) u92 92),Z5001,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2090,(R (R Z5551 u23 23) u87 87),Z2090,Z2090⟩,⟨Z2991,(R (R (R Z7235 u24 24) u74 74) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4400 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1558,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1558,Z1558⟩,⟨(R u107 Z2277 107),Z5672,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3242 128),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4743,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1782,(R (R Z5227 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z5852,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3566,(R (R Z7688 u30 30) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),(R Z4913 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,Z5377,Z1996,Z1996⟩,⟨Z2804,Z6964,Z2804,Z2804⟩⟩,⟨⟨Z300,(R Z4182 u78 78),Z300,Z300⟩,⟨(R Z1407 u92 92),Z5022,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2178 u46 46),(R (R Z5576 u23 23) u87 87),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7279 u74 74),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4467,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,(R Z5132 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z5710,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z7457 u30 30),Z3324,Z3324⟩⟩,⟨⟨Z773,Z4772,Z773,Z773⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z6257 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3618,(R Z7782 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,Z3882,Z166,Z166⟩,⟨Z1276,Z4936,Z1276,Z1276⟩,⟨Z2046,(R (R Z5511 u23 23) u87 87),Z2046,Z2046⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7056 u16 16) u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),Z4220,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1434,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1434,Z1434⟩,⟨(R u43 Z2223 43),Z5608,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨(R Z1624 u87 87),(R Z5156 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5752,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3403,(R (R Z7574 u24 24) u88 88),Z3403,Z3403⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4816 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,Z5268,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4854,Z936,Z936⟩,⟨Z1959,(R (R Z5329 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z192,Z4056,Z192,Z192⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨(R u56 Z2066 56),(R (R Z5535 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2972 u60 60),(R Z7191 u74 74),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z392,(R (R Z4373 u23 23) u87 87),Z392,Z392⟩,⟨Z1507,(R Z5086 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2246 43),Z5655,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3204,(R (R Z7367 u16 16) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u45 Z631 45),Z4688,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1754,(R (R Z5194 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z5791,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R (R Z7657 u24 24) u30 30) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z4887,Z999,Z999⟩,⟨Z1984,Z5353,Z1984,Z1984⟩,⟨Z2768,(R Z6850 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5005,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2100 u120 120),(R (R Z5558 u23 23) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3016 43),(R Z7246 u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z471,(R (R Z4414 u23 23) u87 87),Z471,Z471⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z5118 u78 78),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 Z2309 45),Z5682,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3293 128),(R (R Z7429 u24 24) u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5233 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z5868,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3582,(R Z7703 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1088,(R Z4919 u78 78),Z1088,Z1088⟩,⟨Z2020,Z5389,Z2020,Z2020⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6974 u24 24) u88 88),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z307,Z4190,Z307,Z307⟩,⟨(R Z1411 u92 92),Z5029,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2203 u74 74),Z5587,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7297 u16 16) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4476,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1601,(R Z5138 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z5716,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R (R Z7506 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z808,Z4776,Z808,Z808⟩,⟨Z1862,Z5251,Z1862,Z1862⟩,⟨Z2575,(R (R Z6354 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3633,(R Z7788 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,⟨Z1284,Z4946,Z1284,Z1284⟩,⟨Z2050,(R (R Z5515 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z7064 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4231,Z354,Z354⟩,⟨Z1466,(R Z5063 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z5612,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3153,(R (R (R Z7339 u16 16) u24 24) u88 88),Z3153,Z3153⟩⟩,⟨⟨(R Z588 u16 16),Z4560,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5163 u78 78),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5759,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3418,(R (R Z7638 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4821 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z5272,Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z6582 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z4860,Z971,Z971⟩,⟨(R Z1967 u46 46),(R (R Z5334 u23 23) u87 87),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2719 113),(R (R Z6781 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1323,Z4989,Z1323,Z1323⟩,⟨Z2076,(R (R Z5541 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2979,(R (R Z7206 u30 30) u74 74),Z2979,Z2979⟩⟩,⟨⟨Z401,(R (R Z4380 u23 23) u87 87),Z401,Z401⟩,⟨Z1514,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1514,Z1514⟩,⟨(R u107 Z2269 107),Z5662,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),(R Z7384 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4730,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,Z5202,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z5797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R (R Z7673 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R Z4904 u78 78),Z1009,Z1009⟩,⟨Z1988,Z5361,Z1988,Z1988⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z6905 u24 24) u74 74) u88 88),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z277,(R Z4152 u78 78),Z277,Z277⟩,⟨Z1365,Z5011,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5564 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7255 u74 74) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨Z1575,(R Z5122 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z5691,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7435 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z751,(R Z4758 u78 78),Z751,Z751⟩,⟨(R u107 Z1828 107),Z5237,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R Z5996 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R (R Z7737 u30 30) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R Z1093 u86 86),Z4925,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2028,Z5401,Z2028,Z2028⟩,⟨(R Z2839 u87 87),(R (R Z6979 u24 24) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z331,Z4204,Z331,Z331⟩,⟨Z1416,Z5040,Z1416,Z1416⟩,⟨(R u43 Z2210 43),Z5593,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3115 45),(R Z7314 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4496,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1610,(R Z5146 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z5730,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z7526 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z812,(R (R Z4785 u23 23) u87 87),Z812,Z812⟩,⟨Z1873,Z5257,Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩,⟨⟨⟨Z179,(R Z3980 u78 78),Z179,Z179⟩,⟨Z1293,(R (R Z4968 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2054,(R (R Z5521 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z7159,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4248,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1492,(R Z5067 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2232 107),Z5630,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7344 u16 16) u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨(R u128 Z1661 128),(R Z5167 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5766,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3439,(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,Z5284,Z1913,Z1913⟩,⟨(R u124 Z2668 124),(R Z6592 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,Z4838,Z923,Z923⟩,⟨(R u109 Z1931 109),Z5298,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,⟨Z1305,(R (R Z4973 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u56 Z2059 56),(R (R Z5526 u23 23) u87 87),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2963,(R (R (R Z7178 u16 16) u74 74) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z380,Z4284,Z380,Z380⟩,⟨Z1497,(R Z5075 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2238 107),Z5641,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3195 128),(R (R Z7356 u16 16) u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4616,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u128 Z2481 128),Z5774,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3456,(R (R (R Z7649 u24 24) u88 88) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z4868,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1973,Z5341,Z1973,Z1973⟩,⟨Z2734,(R (R (R Z6819 u24 24) u88 88) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1340,Z4996,Z1340,Z1340⟩,⟨Z2084,(R (R Z5546 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u124 Z2987 124),(R (R (R (R Z7229 u24 24) u30 30) u74 74) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4388 u23 23) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1546,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1546,Z1546⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5667,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 Z3238 128),Z7406,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4738,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1775,(R (R Z5224 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z5837,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3553,(R (R Z7680 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4910 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1993,Z5371,Z1993,Z1993⟩,⟨(R u56 Z2789 56),(R Z6928 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4166 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1385,Z5016,Z1385,Z1385⟩,⟨Z2175,(R (R Z5571 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u107 Z3044 107),(R (R Z7263 u30 30) u74 74),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4464,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1584,(R Z5129 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z5707,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z7451 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z761,(R Z4767 u78 78),Z761,Z761⟩,⟨Z1849,Z5242,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R Z7773 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1254,Z4930,Z1254,Z1254⟩,⟨Z2041,Z5417,Z2041,Z2041⟩,⟨(R (R u56 Z2861 56) u64 64),Z7024,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z4212,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1425,Z5050,Z1425,Z1425⟩,⟨(R u43 Z2218 43),Z5603,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3139 109),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z559,Z4524,Z559,Z559⟩,⟨(R Z1620 u87 87),(R Z5151 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2381 u78 78),Z5742,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3395,(R (R (R Z7569 u24 24) u30 30) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z4813 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1882,Z5263,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u86 86),Z4847,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1950,Z5306,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R (R Z6748 u16 16) u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4044,Z189,Z189⟩,⟨Z1310,Z4979,Z1310,Z1310⟩,⟨(R u56 Z2063 56),(R (R Z5532 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2969 u60 60),(R (R Z7185 u16 16) u74 74),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z386,(R (R Z4370 u23 23) u87 87),Z386,Z386⟩,⟨Z1504,(R Z5079 u78 78),Z1504,Z1504⟩,⟨Z2242,Z5652,Z2242,Z2242⟩,⟨(R u128 Z3199 128),(R (R Z7363 u16 16) u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4644,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z5782,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (R (R Z7654 u24 24) u30 30) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4878,Z993,Z993⟩,⟨Z1981,Z5350,Z1981,Z1981⟩,⟨(R u56 (R u22 Z2749 22) 56),(R (R Z6839 u30 30) u92 92),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z247,(R Z4128 u78 78),Z247,Z247⟩,⟨(R Z1355 u92 92),Z5002,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2093,(R (R Z5553 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2997,(R (R (R Z7236 u24 24) u74 74) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4401 u23 23) u87 87),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1566 u78 78) u86 86),(R Z5115 u78 78),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5675,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 Z3246 128),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4746,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1784,(R (R Z5228 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7693 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4914 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2006,Z5380,Z2006,Z2006⟩,⟨Z2827,(R (R Z6971 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z302,(R Z4184 u78 78),Z302,Z302⟩,⟨(R Z1408 u92 92),Z5023,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2180 u46 46),(R (R Z5579 u23 23) u87 87),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7280 u74 74),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4468,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1593 u23 23),(R Z5133 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2323 109),Z5711,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R Z7459 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z774,Z4773,Z774,Z774⟩,⟨Z1858,Z5248,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R Z7783 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z167,Z3883,Z167,Z167⟩,⟨Z1278,(R (R Z4938 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2047,(R (R Z5512 u23 23) u87 87),Z2047,Z2047⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7058 u16 16) u92 92),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z4222,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1435 u60 60),(R Z5060 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2224 43),Z5609,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z585,Z4550,Z585,Z585⟩,⟨Z1625,(R Z5158 u78 78),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5754,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3412,(R (R Z7576 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z829 u78 78),(R (R Z4817 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,Z5269,Z1887,Z1887⟩,⟨Z2628,(R (R Z6486 u24 24) u88 88),Z2628,Z2628⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4857,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R (R Z5330 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z193,(R (R Z4068 u23 23) u87 87),Z193,Z193⟩,⟨Z1317,Z4983,Z1317,Z1317⟩,⟨Z2067,(R (R Z5536 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u124 Z2973 124),(R (R Z7192 u74 74) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z394,(R (R Z4374 u23 23) u87 87),Z394,Z394⟩,⟨Z1509,(R Z5087 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z5656,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3209,(R Z7371 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u45 Z633 45),Z4692,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1755,Z5196,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z5794,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R (R (R Z7658 u24 24) u30 30) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4888,Z1003,Z1003⟩,⟨Z1985,Z5354,Z1985,Z1985⟩,⟨Z2777,(R Z6851 u30 30),Z2777,Z2777⟩⟩,⟨⟨Z262,(R Z4142 u78 78),Z262,Z262⟩,⟨Z1360,Z5006,Z1360,Z1360⟩,⟨(R Z2101 u120 120),(R (R Z5559 u23 23) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3018 43),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z472,(R (R Z4416 u23 23) u87 87),Z472,Z472⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5119 u78 78),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2310 45),Z5685,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3294 128),(R (R Z7430 u24 24) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4755 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5234 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z5890 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3583,(R (R Z7733 u30 30) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4920 u78 78),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2021,Z5392,Z2021,Z2021⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6975 u24 24) u88 88),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z309,Z4192,Z309,Z309⟩,⟨Z1412,Z5034,Z1412,Z1412⟩,⟨(R Z2204 u74 74),Z5588,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z3105,(R (R Z7298 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z545 107),Z4480,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1602,(R Z5139 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z5723,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3337,(R (R Z7507 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z809,Z4777,Z809,Z809⟩,⟨Z1863,Z5252,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3637,(R Z7791 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z176,Z3906,Z176,Z176⟩,⟨Z1286,Z4950,Z1286,Z1286⟩,⟨Z2051,(R (R Z5516 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u113 Z2924 113),(R Z7065 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z357,Z4232,Z357,Z357⟩,⟨Z1477,(R Z5064 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z5615,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R (R (R Z7340 u16 16) u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z590 u16 16),Z4568,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5164 u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5760,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R (R Z7639 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4824 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),Z5275,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z6584 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u87 87),Z4861,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1968 u46 46),(R (R Z5335 u23 23) u87 87),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u113 Z2720 113),(R Z6784 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z4990,Z1327,Z1327⟩,⟨Z2077,(R (R Z5542 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2982,(R (R (R Z7215 u24 24) u74 74) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4381 u23 23) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1515,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1515,Z1515⟩,⟨(R u107 Z2270 107),Z5663,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),(R Z7385 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4732,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,Z5203,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R (R Z7674 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3828,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1018,(R Z4905 u78 78),Z1018,Z1018⟩,⟨Z1989,Z5363,Z1989,Z1989⟩,⟨(R (R Z2784 u86 86) u120 120),(R (R Z6908 u30 30) u74 74),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z286,(R Z4156 u78 78),Z286,Z286⟩,⟨Z1366,Z5012,Z1366,Z1366⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5565 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7257 u30 30) u74 74),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z480,Z4428,Z480,Z480⟩,⟨Z1576,(R Z5125 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2314 109),Z5693,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7442,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z752,(R Z4760 u78 78),Z752,Z752⟩,⟨(R u107 Z1830 107),Z5238,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z6086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3596,(R (R Z7739 u30 30) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨(R u22 Z1101 22),Z4926,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2029,Z5406,Z2029,Z2029⟩,⟨(R u56 Z2841 56),(R (R Z6980 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z333,Z4205,Z333,Z333⟩,⟨Z1418,Z5042,Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5596,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R Z7316 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1611,(R Z5147 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2358 109),Z5731,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,(R Z7527 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z813,Z4786,Z813,Z813⟩,⟨Z1875,Z5258,Z1875,Z1875⟩,⟨(R u49 Z2591 49),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩⟩,⟨⟨⟨Z180,Z3982,Z180,Z180⟩,⟨Z1296,(R (R Z4969 u23 23) u87 87),Z1296,Z1296⟩,⟨(R u56 Z2055 56),(R (R Z5522 u23 23) u87 87),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,Z7160,Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4250,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1493,(R Z5068 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2233 107),Z5631,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7347 u16 16),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4586,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u128 Z1667 128),(R Z5170 u78 78),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5767,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3451,(R (R (R Z7644 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4828,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z5285,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),Z6630,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35468 ok35468)
