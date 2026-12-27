import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s41250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 140748494602276) (lf 57349)) (node (lf 8191075032088930599054) (lf 123155503644696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 1004384089891045384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1062965523690389572) (lf 1597603) (lf 1597603))) (node (node (lf 40134926082057) (lf 3457357) (lf 1071986461069115440) (lf 40134926082057)) (node (lf 57727649128485) (lf 102266661453876) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 122606285078542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 747672310303211528) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 837768498751226002) (lf 1144001175226744862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 134155385176180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 747685508603494414) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087250813074) (lf 116561319460904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565532881048) (lf 1080976072298594380) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 1062972119015325738) (lf 1827019) (lf 1827019)) (node (lf 1711434936395595868) (lf 828755800662409258) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1204363) (lf 3457321) (lf 91264834207782) (lf 1204363)) (node (lf 1008894837821472912) (lf 810731499434704920) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 122604673810440) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1071984262045827155) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803498022609030) (lf 3359067) (lf 882806687403638840) (lf 900803498022609030)) (node (lf 10994736881380117200906) (lf 16107044918) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 1062965520066510862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218401956012) (lf 828737102388068360) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9371900839435329765406) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 1044951123033391140) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 738678309751390228) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546503) (lf 7822104113566684741648) (lf 10671546503) (lf 10671546503)) (node (lf 532539) (lf 8855392017465150701620) (lf 532539) (lf 532539)) (node (lf 761933) (lf 127558314950704) (lf 761933) (lf 761933)) (node (lf 141304358904001) (lf 882803394237464626) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 1153022671085568042) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 105563719991326) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1044945627757707400) (lf 1004384090159480844) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 630578717843881992) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3342691) (lf 127550328799294) (lf 11476885643)) (node (lf 129753983303820) (lf 139650862661696) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412305) (lf 116008409350164) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 1071931485487497224) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 1597494) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476296319140) (lf 918836583665713192) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973385241) (lf 950360687585460262) (lf 5973385241) (lf 5973385241)) (node (lf 134705476960436) (lf 828743700665794580) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094446217) (lf 711647908646338576) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592305) (lf 9371810782835944980538) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 1062965522482430002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 129753110380606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 127550328651824) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 14227767336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 950367282910494732) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582820) (lf 87970057535496) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 774698310208405636) (lf 3457393) (lf 140753461166160) (lf 774698310208405636)) (node (lf 62126769446929) (lf 123159530176596) (lf 62126769446929) (lf 62126769446929)) (node (lf 942163) (lf 122606956314666) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 87970326118412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 954875276826345512) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 140751649685542) (lf 1007709) (lf 1007709)) (node (lf 1693417238545760312) (lf 1098968479770247204) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671579283) (lf 7600923328666862616592) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1098994319904112696) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 1099008062188847212) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 828752496758816804) (lf 155655)) (node (lf 999886538786652302) (lf 7822131139562495524888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217785703672605851654) (lf 1004392885984198664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 127550328823888) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209028) (lf 3440975) (lf 828760192132251698) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 113261777895476) (lf 31339370061833) (lf 31339370061833)) (node (lf 990904631520952460) (lf 1004393985898496014) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194661) (lf 7231889363602151653384) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 864777994169139230) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 1004393987374891044) (lf 974937) (lf 974937)) (node (lf 140753663541484) (lf 87970460188686) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 98966985687092) (lf 1237015) (lf 1237015)) (node (lf 3959840811) (lf 1144030865128407124) (lf 3959840811) (lf 3959840811)) (node (lf 2056403) (lf 1099000916034355242) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 97867272699952) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3244331) (lf 828753596270444582) (lf 1597587)) (node (lf 1008911880453030032) (lf 864774695634255896) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135164195684672269221896) (lf 1044951121154342920) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1071986467847127148) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812045835) (lf 3490139) (lf 1062950674377605176) (lf 1812045835)) (node (lf 102815948431499) (lf 112162668904506) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 1098994317085540366) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826572574827) (lf 8707691939896383438856) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175837705) (lf 107213927677976) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 954862082686615592) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 1071972720797663268) (lf 2023635) (lf 2023635)) (node (lf 958565) (lf 87970862841876) (lf 958565) (lf 958565))) (node (node (lf 10330428896601853558792) (lf 11543904272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244535) (lf 1008908577555300406) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160135106764) (lf 130856849883184) (lf 123160135106764) (lf 123160135106764)) (node (lf 141304291786944) (lf 1071954578587369522) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 1044928579018293290) (lf 10000375941)) (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 950350790235832332) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 639585917098639368) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206973497100812292) (lf 3195245) (lf 17180524606) (lf 1206973497100812292)) (node (lf 16040419495) (lf 123158724870216) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 1044951121959649300) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735759) (lf 1153051256106614792) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87970662154376) (lf 12885426211) (lf 87970662154376) (lf 87970662154376)) (node (lf 34638441930803) (lf 1144016568389681192) (lf 34638441930803) (lf 34638441930803)) (node (lf 729161) (lf 950367284655325222) (lf 729161) (lf 729161)) (node (lf 8523800679) (lf 1153055654958497812) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428072601) (lf 864770297587630096) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197695649) (lf 7600959383852160712768) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345474209) (lf 116010825269304) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 107762877595716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1044942872669356080) (lf 13355786375)) (node (lf 26940786663461) (lf 12081004596) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1044951121422778380) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957033566408) (lf 1062937482117349384) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918828891648401540) (lf 3252619) (lf 1153051262549065832) (lf 918828891648401540)) (node (lf 1369155863667154960) (lf 139653010145376) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1728659) (lf 122607493185586) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 76971183046668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836929063844724740) (lf 15033983072) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543157) (lf 1008919572671741992) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 950357389318963242) (lf 680011) (lf 680011)) (node (lf 1007675) (lf 801732003874881574) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 7822320286348798918672) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 8855446071655795523656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 122608700391486) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 140753864228980) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1153022670682914852) (lf 1138821)) (node (lf 106113677910161) (lf 864774695634141208) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503843527) (lf 1004396184519131144) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 129757338239056) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3375445) (lf 9003074055346641010738) (lf 84122371432581)) (node (lf 89464347826474012186542088) (lf 139650057355316) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1062970472097415308) (lf 950357387439915022) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 882780298319101960) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 3557187621) (lf 7084387480700872769566) (lf 3557187621) (lf 3557187621)) (node (lf 679959) (lf 1004400584444756004) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 78070694674446) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 900825483422752832) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1080962874132054068) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 122607894986800) (lf 2056347) (lf 2056347)) (node (lf 141304358985967) (lf 10738073648) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 1044926379995037734) (lf 2483101701)) (node (lf 417827) (lf 7822320290746845429784) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1071972718918615048) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 140753327775852) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3440993) (lf 8781695115361749106744) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 131953878499386) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 950350790772703252) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 882780298319216648) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389073414974177288) (lf 1597480) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 105557411676200) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 140751649669156) (lf 1826967) (lf 1826967)) (node (lf 7852564565) (lf 738671708118220820) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573028832560988168) (lf 105562780467216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956087) (lf 1144019866924613686) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 17181696048) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 101165807829048) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3244349) (lf 140749434142768) (lf 13221666949)) (node (lf 1026919682631049378) (lf 1409064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302214667) (lf 116007872364556) (lf 5302214667) (lf 5302214667)) (node (lf 7584161865) (lf 6789068426640514777096) (lf 7584161865) (lf 7584161865))) (node (node (lf 1207006482650996740) (lf 3342701) (lf 1098986069003206724) (lf 1207006482650996740)) (node (lf 15973302438) (lf 116561923440716) (lf 15973302438) (lf 15973302438)) (node (lf 62128917192777) (lf 1071972719723921428) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 6789041407241773760524) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422740499) (lf 13422362659) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 954868679756480552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 1044951123167608870) (lf 14564368585) (lf 14564368585)) (node (lf 139654554599654) (lf 801730904363253796) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 7969822190145161576596) (lf 1008885487810969616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17181450400) (lf 7600977398250670227520) (lf 17181450400) (lf 17181450400)) (node (lf 9445746397716005191840) (lf 101160640446520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 129753110380624) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 129749620490288) (lf 11208417415)) (node (lf 31339370061863) (lf 13423181896) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827885064449117683724) (lf 1071972719187050508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 6125057697579801018376) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 63225878470707) (lf 837756396002148382) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762089264516544363790356) (lf 14966587454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 7231952416195958210572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108257235091) (lf 918841536971112478) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543145) (lf 1080980466318344232) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 122606955511850) (lf 614427) (lf 614427)) (node (lf 17114816699) (lf 91270203179046) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 8265096221399022469198) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 127558314950718) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 8560036937906308562980) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1153049058962374692) (lf 1138823)) (node (lf 123705863905425) (lf 1143997876691861528) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 1004400582565707784) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 17180549200) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3359063) (lf 1062950674377457720) (lf 684626317392527492)) (node (lf 1342104577679573002) (lf 13690830902) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 61028197556295) (lf 122605076463630) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057627309) (lf 1098953083654111240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7600770206283894702214) (lf 107212047712272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639461) (lf 8855337962174994251806) (lf 3825639461) (lf 3825639461)) (node (lf 974871) (lf 950367284521107492) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 1153022669206519822) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 137451504222362) (lf 7822284277342989189172) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321741) (lf 116011630624816) (lf 6510321741) (lf 6510321741)) (node (lf 1153061709118554334) (lf 134151156957232) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 1153019372550635562) (lf 4630618117)) (node (lf 1466531) (lf 11544018974) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 140751649439752) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 140753864646772) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3539297) (lf 1153052358839484472) (lf 13624254603)) (node (lf 130303739076749) (lf 113262583201856) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 116008409235476) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 140746615668744) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 123151745204264) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002143725928598) (lf 116009617195046) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 140747420860436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715631349911) (lf 116557896908816) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705567) (lf 1144037459110920246) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 950367285460631602) (lf 2089183) (lf 2089183)) (node (lf 3227907) (lf 140749837697080) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1062950674377408560) (lf 1006706695)) (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893197963) (lf 950360685840629772) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 765699906710355976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743109) (lf 3342703) (lf 1071984262045827152) (lf 95117487743109)) (node (lf 130853293572238) (lf 116562057658446) (lf 130853293572238) (lf 130853293572238)) (node (lf 101553901350691461298454544) (lf 122606553661476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 87970325856268) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 13825761358) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 918844280247222312) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 1071972720931880998) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338862825528) (lf 90170691551268) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 8855365002464456196160) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1044957721445335096) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 1062977066146562152) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134925950981) (lf 3457353) (lf 1062977062656868400) (lf 40134925950981)) (node (lf 57728185999399) (lf 15033794656) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 140751649472524) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816485367955) (lf 927828389891735582) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 129756533358700) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 1044912086343876620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 105557411561507) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703129) (lf 139649520484406) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 122606955659306) (lf 1810643) (lf 1810643)) (node (lf 1007733) (lf 1098969579281874982) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 950336496316022792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 134155384815678) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 90165322580004) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 6789203550022498926628) (lf 90117)) (node (lf 999887088878043286) (lf 131951596797976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172895966150788) (lf 116009215262728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1062972120760156228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 140753326932016) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 105565196386356) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 950349690858405902) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 8560036922513145774088) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089973376486105250) (lf 918828892587393054) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 9003002017000365523092) (lf 17181179987) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 87970460073998) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230218758660702340) (lf 13087637558) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 1144026467081896012) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 1071972721200316458) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 93469226287146) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3522857) (lf 1044926379994775590) (lf 1335435)) (node (lf 1008911880453079192) (lf 7084360455804573614104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 950367282642059272) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1099005866588143720) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803498022609028) (lf 3391835) (lf 8707746009480191049784) (lf 900803498022609028)) (node (lf 12550774955) (lf 17046683702) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929432590) (lf 1062972117136277518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 7231952413996934955016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 10939990040) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557072917) (lf 9371954882630858309662) (lf 3557072917) (lf 3557072917)) (node (lf 2023641) (lf 1044957720103157796) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 747685509006147604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 9371630615761105649680) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 9371900851529957670964) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 129756532932656) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 97867272945714) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 140748897370154) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 109961766567966) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262138234951729288) (lf 116009215295500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3309929) (lf 129749620490302) (lf 13624500363)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434513) (lf 950367283447365652) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 1098953083654373384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724123619464) (lf 12482723875) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098979476296319124) (lf 927843783054671912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288969) (lf 1004403883113906214) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 9002839851673342902292) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 810727101253877776) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356228145) (lf 8855337977568157040698) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 1071972721737187378) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 130852622024766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 134148203724848) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 15033172008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1004410478438940684) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 882793497022201864) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918813498284261508) (lf 3482023) (lf 140753863868496) (lf 918813498284261508)) (node (lf 1369129474381381648) (lf 131955623329876) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1745107) (lf 14161281072) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 1044923083876270092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655849) (lf 1008918473160097832) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 140752454991910) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 140748495519780) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 8265006115321614434320) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 140753327358060) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 8560118002699601379364) (lf 155659)) (node (lf 88521357598865) (lf 810731499300388888) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893181639) (lf 950350789967396872) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 127557509644368) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 3457359) (lf 9002839868166017318962) (lf 84122371432583)) (node (lf 57728186064937) (lf 116560312827956) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062962225558880396) (lf 950352989393338382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 765686708812726280) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 954849988058726430) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 950352990869733412) (lf 729111) (lf 729111)) (node (lf 140753663541480) (lf 87970460336142) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910035) (lf 954870335466537012) (lf 1677910035) (lf 1677910035)) (node (lf 8254873643) (lf 1144037462198173792) (lf 8254873643) (lf 8254873643)) (node (lf 1728667) (lf 116010422517808) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 101165807632432) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 303139) (lf 954846689523843096) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 1044957718224109576) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 1071986468652433516) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3318163) (lf 1098979471933440056) (lf 2885787659)) (node (lf 129205167038635) (lf 113262180548666) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071978770998050958) (lf 116009215361044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856929871) (lf 8781478916191355863048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 1080962874132037672) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728663) (lf 1071979317867429924) (lf 1728663) (lf 1728663)) (node (lf 958549) (lf 1044923084413141012) (lf 958549) (lf 958549))) (node (node (lf 10330573011789929414664) (lf 98965710602256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 1144016568389681206) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 134154579509296) (lf 1826911) (lf 1826911)) (node (lf 141304291655872) (lf 1098976176351641650) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 140748897517610) (lf 11074117765)) (node (lf 125906229502117) (lf 123155906297886) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1004393985764278284) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 6789041405042750504968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 3244397) (lf 1099009158747635774) (lf 9887797105876965343236)) (node (lf 16040419471) (lf 131954818023496) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 1044957719029415956) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1153055654153191432) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 900825483422728232) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 1004410480183771174) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 747687708834709540) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007049) (lf 918813493921382416) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953518240) (lf 7822320312737077985344) (lf 12953518240) (lf 12953518240)) (node (lf 141302345441441) (lf 122607895035960) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 1098986071956291652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 1098986069003108400) (lf 10134610055)) (node (lf 31338833174565) (lf 1409078) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1044957718492545036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1071944681372106760) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3375481) (lf 1153052362060709992) (lf 1171471)) (node (lf 11216124835161333628944) (lf 139654083887216) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1744981) (lf 101165807853624) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1044912086343614476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 16107724912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 1080977167783411752) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 950360687853895722) (lf 1007699) (lf 1007699)) (node (lf 8523833403) (lf 828753601639153702) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402512576650) (lf 86871619387416) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115943859833552900) (lf 8265069198701746569292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 14160625726) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 747687701318516772) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1044925280483409956) (lf 1204357)) (node (lf 123705863954577) (lf 900803493189976088) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893165191) (lf 116007603929096) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 130856044576848) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499205) (lf 3391829) (lf 882806686598283320) (lf 110510650499205)) (node (lf 89464347826477860678582280) (lf 12482723894) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 950360685974847502) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 74772159791112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187605) (lf 9371783745845017919518) (lf 3557187605) (lf 3557187605)) (node (lf 778311) (lf 1004403882979688484) (lf 778311) (lf 778311)) (node (lf 7986896947) (lf 140747018207246) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080563219) (lf 918844288233209928) (lf 2080563219) (lf 2080563219)) (node (lf 102816283967642) (lf 1144013269854765108) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956932425629850) (lf 5570543664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 127554087092272) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 140748629082150) (lf 4630585349)) (node (lf 1351843) (lf 8265096191712208519192) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 1071979315988381704) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 140753327874156) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3473761) (lf 9003056044246666379320) (lf 9597722763)) (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1004393986301149204) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 74772159905800) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389090457605750796) (lf 1409187) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 112155286749224) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 140752454975524) (lf 2023623) (lf 2023623)) (node (lf 7852433461) (lf 8560027921910960783380) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560971784) (lf 109960827043856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 1008922871206674486) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 950360688390766642) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 1044936279357980728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3277117) (lf 101159230963760) (lf 13221798021)) (node (lf 1026915284114751620) (lf 12080021544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 122604942131212) (lf 13893214411) (lf 13893214411)) (node (lf 7584161833) (lf 666607517010395144) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743115) (lf 3162479) (lf 140750642348100) (lf 95117487743115)) (node (lf 130853293572238) (lf 123158993305676) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750363153) (lf 1098994317488193556) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 639588118269378572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 1008911876090232872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 1044957720237375526) (lf 14564368537) (lf 14564368537)) (node (lf 7986815033) (lf 828752502127525924) (lf 7986815033) (lf 7986815033))) (node (node (lf 7969822186296669536392) (lf 1080943082922639376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441873568) (lf 8265060184905422045248) (lf 140750441873568) (lf 140750441873568)) (node (lf 1153045214564941984) (lf 116010825416760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260685) (lf 130852622024784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 130849266335792) (lf 13356032135)) (node (lf 26940786663433) (lf 13691617356) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 1071979316256817164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 738665108900970504) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92484965266054652776169490) (lf 864777994169024542) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 14161281104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 828739302619283468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117110136283283) (lf 954870333990141982) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 1080987063388209192) (lf 4362543129) (lf 4362543129)) (node (lf 1007643) (lf 950367284923760682) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 1044926383753330726) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399830) (lf 10200989720) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 8855446074954330406990) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 129757338239038) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 1153012775078117412) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 9003074047650059616292) (lf 1204359)) (node (lf 123708011454617) (lf 94568200978456) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 950360685572194312) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 17181597776) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 1071957873766416440) (lf 7379382255801213173892)) (node (lf 1342130966965346338) (lf 13825065014) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 61028197523471) (lf 122605076611086) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 140746615554056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 107213927612432) (lf 1187857) (lf 1187857)) (node (lf 3825639445) (lf 7822338308443889827870) (lf 3825639445) (lf 3825639445)) (node (lf 103367511432038938879508502) (lf 1004410480049553444) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 882783597659455502) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 83572547584016) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 7822320306140008218676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 122608700391472) (lf 794717) (lf 794717)) (node (lf 1153061708850118878) (lf 17181179952) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 2483200005) (lf 3195187) (lf 828755794085740586) (lf 2483200005)) (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 140752454746120) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 140753864745076) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3162467) (lf 1153055657374416952) (lf 10403045515)) (node (lf 95119165653132) (lf 116561118134336) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843434569) (lf 122605479002132) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 882780299124572168) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 88520417992845) (lf 442403) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025301) (lf 139646432886824) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 122606686961702) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615604) (lf 6789203541226405904404) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672799) (lf 7527136375461634375738) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 1004410480989077554) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 107762877497406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 1098979471933243440) (lf 2617319431)) (node (lf 10846928731713944436742) (lf 13422362664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772246155) (lf 1004403881369075724) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404873) (lf 87970057420808) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112709673787525) (lf 3375473) (lf 140753058463824) (lf 112709673787525)) (node (lf 35737416572945) (lf 123159127523406) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553901350691461164236816) (lf 116009618112550) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9372026984762366017742) (lf 801728703997820940) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 954873077803057192) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627771322520) (lf 1071979318001647654) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693418338862694456) (lf 1044925284241702948) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2080595987) (lf 7527109330774125920272) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1062965522885083192) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 1099005863165591656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 1071984262045827120) (lf 22541666230281)) (node (lf 57727112241161) (lf 16107536496) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 140752454778892) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 1153011673687425032) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 133603213615283) (lf 954849988058611742) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 129757338665068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 140746884251660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 105564055535656) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886417588) (lf 918836590108311610) (lf 12886417588) (lf 12886417588)) (node (lf 1810635) (lf 1044951123436044330) (lf 1810635) (lf 1810635)) (node (lf 958573) (lf 140748629737510) (lf 958573) (lf 958573))) (node (node (lf 88521357615255) (lf 112160387203096) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172896167502018) (lf 1004379691844468744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 17181696062) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 1044925280483147812) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 9002812838871671652388) (lf 155653)) (node (lf 999887088878043278) (lf 139648178307096) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 122606285029384) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1098994320709419076) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 140753461166128) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 109963242962996) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629901) (lf 1004392886386851854) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 1153012773199069192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 3506557) (lf 10671497359) (lf 10671497359)) (node (lf 1089970077883973778) (lf 7822230222052832739358) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 17181696160) (lf 729171) (lf 729171)) (node (lf 1153054011731837160) (lf 801728704132038670) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 954862087049461892) (lf 109964250415176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341811) (lf 1144027566593523790) (lf 4228341811) (lf 4228341811)) (node (lf 1826971) (lf 1071979318270083114) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 1044928582776586282) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3162411) (lf 140748628820006) (lf 1597579)) (node (lf 1008911880453079184) (lf 7822230218754297856024) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874249) (lf 116007604191240) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1099005867393450088) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3440987) (lf 1153029269094957112) (lf 1138699)) (node (lf 11611234443) (lf 105565599039546) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 1071972719321268238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994217999302828) (lf 828737103596027912) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361898505) (lf 13087473688) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852171301) (lf 116559775957032) (lf 7852171301) (lf 7852171301)) (node (lf 1777815) (lf 1062965521542905892) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 87970862727188) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 86871082516496) (lf 31337759301653) (lf 31337759301653)) (node (lf 532533) (lf 864793387331960886) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 129757338239024) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 1044932980823097394) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 882798990822244394) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044953874296258696) (lf 122606285062156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911015) (lf 630578719991365640) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 130849266335806) (lf 7453250302387237781643)) (node (lf 129753983254668) (lf 113263120072776) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750395977) (lf 1004410478975811604) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 140746615816200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87970662170764) (lf 12483584058) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098977826827436180) (lf 954865381221548072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794713) (lf 116009617309734) (lf 794713) (lf 794713)) (node (lf 1040503) (lf 9003056024455457079316) (lf 1040503) (lf 1040503))) (node (node (lf 101715631349897) (lf 79168461406224) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543153) (lf 7822338323837052616762) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457348688) (lf 1098994319501459506) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 134151156957246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 17180377136) (lf 10134560903)) (node (lf 15503515783) (lf 16107044904) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162629) (lf 116007872626700) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 87970057682952) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401546) (lf 3539313) (lf 8781713156148537688168) (lf 918828891648401546)) (node (lf 1369155863667154984) (lf 139652204838996) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728707) (lf 14966587440) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 140748226920460) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46730922074117) (lf 15033172003) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655833) (lf 1080976068271767592) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 116009885630506) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 765703206855852070) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 8855301925681393827856) (lf 12550660251) (lf 12550660251)) (node (lf 46734412128261) (lf 8265069196502723313736) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 140751649833016) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1099009161700474990) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 83566507917336) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503794375) (lf 1004393985495842824) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 127550328922192) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 3539279) (lf 140749434241074) (lf 110510650499207)) (node (lf 57727649128457) (lf 123157382692916) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472097464460) (lf 1004396184921784334) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693645) (lf 8560054936911655288840) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639475) (lf 1008893184392478750) (lf 3825639475) (lf 3825639475)) (node (lf 680007) (lf 1004396186398179364) (lf 680007) (lf 680007)) (node (lf 140753663525096) (lf 140748226936846) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2080579607) (lf 116561319460918) (lf 2080579607) (lf 2080579607)) (node (lf 34638576115755) (lf 954862082686631988) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 122607492284464) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 10737926192) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1153022670817132582) (lf 1089541)) (node (lf 319523) (lf 7379562404179991855128) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 1062965519663857672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 1099008065611399276) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3375457) (lf 140749837041720) (lf 2885804043)) (node (lf 12550758539) (lf 116560715481146) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998018190) (lf 950349691261059092) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826572574823) (lf 9002839845076273135624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44533509398541) (lf 327715) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 1144013269854748712) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827015) (lf 1098994318561935396) (lf 1827015) (lf 1827015)) (node (lf 958517) (lf 6567779561946705330196) (lf 958517) (lf 958517))) (node (node (lf 10330573028832560988180) (lf 9664118800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956091) (lf 900825483422728246) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 134155384815664) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 101165807681592) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221601413) (lf 3178813) (lf 828760191729549360) (lf 13221601413)) (node (lf 125905692565637) (lf 131951999451166) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181279307) (lf 950352989259120652) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 639585919246123016) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482650996746) (lf 3260781) (lf 140753461166142) (lf 1207006482650996746)) (node (lf 16040386703) (lf 139651399532616) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 1062965520469164052) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 720654015100207116) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 918839882200645672) (lf 34638441930791) (lf 34638441930791)) (node (lf 729113) (lf 116009617457190) (lf 729113) (lf 729113)) (node (lf 17114783987) (lf 765702107344224292) (lf 17114783987) (lf 17114783987))) (node (node (lf 6789122479188201341064) (lf 927820693310341136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17181450424) (lf 8265042170506912530496) (lf 17181450424) (lf 17181450424)) (node (lf 1153045214564942040) (lf 950367285863284792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 140750643003460) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 140750642249776) (lf 11208351879)) (node (lf 22542605918217) (lf 12483657786) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1062965519932293132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1098966279136378888) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204103) (lf 3408249) (lf 1153055660595642472) (lf 17043571204103)) (node (lf 1466419) (lf 810734797835272222) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 116010826072120) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 140746883989516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10182981059645284720644) (lf 17046986878) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 1144027563506122792) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 1004403883382341674) (lf 679963) (lf 679963)) (node (lf 17114816755) (lf 91270203031590) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 10200875032) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8855365009061525962828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 14965932094) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8707908128071660404772) (lf 1335429)) (node (lf 123708011454623) (lf 954846689523728408) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 122604673695752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 130856849883216) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3473749) (lf 101160438972472) (lf 110511187370117)) (node (lf 89464347826477860678565896) (lf 12885426230) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523106831) (lf 1004403881503293454) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 1044909887320358920) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706439) (lf 10939924496) (lf 13892706439) (lf 13892706439)) (node (lf 7852171315) (lf 7379562407478526738462) (lf 7852171315) (lf 7852171315)) (node (lf 974919) (lf 116009483092004) (lf 974919) (lf 974919)) (node (lf 111830139851395719213236274) (lf 828740400922951694) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080563207) (lf 927851487487967304) (lf 2080563207) (lf 2080563207)) (node (lf 137451504287914) (lf 7527109350565335220276) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 14160478256) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 129753110380592) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 8707908129171172032550) (lf 1409392645)) (node (lf 1368227) (lf 9372026936926361485336) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1098994316682887176) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 1099009165123027054) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403029131) (lf 3490145) (lf 1153049060304551992) (lf 10403029131)) (node (lf 130303739125925) (lf 109964048269376) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 950352989795991572) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1044909887320473608) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605750792) (lf 1597612) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573461) (lf 113254932594728) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 950352991003951142) (lf 1630359) (lf 1630359)) (node (lf 134706483601589) (lf 9002749779680795328532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462613) (lf 112159850332176) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576148511) (lf 1144030862041055286) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 116010422616114) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 1062950677867495480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3309885) (lf 101160438923312) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 442408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 950357387305697292) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 738678308946083848) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787531) (lf 3211631) (lf 1153055658179723332) (lf 112709673787531)) (node (lf 15973302414) (lf 131955086458956) (lf 15973302414) (lf 15973302414)) (node (lf 62127843385361) (lf 1099000914557960212) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 1152999579327774732) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1080969471201902632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 1062965521677123622) (lf 15101272265) (lf 15101272265)) (node (lf 7852597305) (lf 90170691403812) (lf 7852597305) (lf 7852597305))) (node (node (lf 7969822190145161576584) (lf 1143993478645350416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 1153045214564909216) (lf 122607895183416) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 134151156957264) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 134148203872304) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 13825835086) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 1098994316951322636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 6789140484234552836104) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067841052682) (lf 3506553) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 92487031319406406334308386) (lf 900806791724859422) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134704738771141) (lf 14966587472) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 8707691942095406694412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 13086670888) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 1144037459110920232) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 1004410480452206634) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 1062940782262845478) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399822) (lf 102264782405656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 9371954912317672259668) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 130856044576830) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 828752495148138532) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1153055656032239652) (lf 1335431)) (node (lf 123708011454609) (lf 954857689203769368) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 1004403881100640264) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1062977069569114216) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3424599) (lf 1098979471933292600) (lf 900799099506311300)) (node (lf 1342130965958639626) (lf 14227767350) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465414) (lf 1044951121556996110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 6789203534629336137736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204085) (lf 8265060166213724373022) (lf 7852204085) (lf 7852204085)) (node (lf 1777875) (lf 116009483239460) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 1044913185855504398) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893319) (lf 684626310882066448) (lf 10268893319) (lf 10268893319)) (node (lf 1126002723126591642) (lf 7822347327737772490804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 14160625712) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 828760198708920370) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 828755795293700138) (lf 4630683653)) (node (lf 55528894308389) (lf 10603642910) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874296258756) (lf 1004380791624548364) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 5239505895649074839560) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3228003) (lf 107757508788286) (lf 11476787339)) (node (lf 129753983303844) (lf 123158187999296) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523123217) (lf 950357387842568212) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541540430) (lf 1044909887320621064) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 88520417992841) (lf 1335350) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 864793387331960872) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 950357389050527782) (lf 5973385289) (lf 5973385289)) (node (lf 134706416484532) (lf 9002812830075578630164) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 88520954912905) (lf 131951059927056) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 116010422763570) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 10738073662) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 140749836845104) (lf 4764803079)) (node (lf 10847144912192706764834) (lf 13690830888) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 116007872479244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 801728703729385480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552868493) (lf 3408241) (lf 1071986461069115472) (lf 112711552868493)) (node (lf 62126769446953) (lf 131955220676686) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 122606687879206) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 828750301762093068) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 14227767331) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1008916274136809512) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 1098994318696153126) (lf 761939) (lf 761939)) (node (lf 13872483031964266987576) (lf 1062939682751217700) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 2080595979) (lf 7379562399781945344016) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1062972119954849848) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 140753058922600) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1099005860212703280) (lf 40133852274697)) (node (lf 31339370061861) (lf 17047060606) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 950340894765252622) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 747672308155727880) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 133602810945683) (lf 1008893184392364062) (lf 133602810945683) (lf 133602810945683)) (node (lf 8117540287063797563540) (lf 130856044986478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1153049057351761932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810731505810817156) (lf 105557613084712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614552) (lf 1144016571477246010) (lf 12416614552) (lf 12416614552)) (node (lf 2056413) (lf 1044957720505810986) (lf 2056413) (lf 2056413)) (node (lf 958557) (lf 93469226172458) (lf 958557) (lf 958557))) (node (node (lf 88521357615247) (lf 113259898847256) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 639585919447449608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 116011630723140) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1062939679261065252) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 828752495550857252) (lf 90119)) (node (lf 999887088878010510) (lf 711652306692849688) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5302198343) (lf 950349690455752712) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869320014209030) (lf 3408207) (lf 140753863868464) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 112162266251316) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 950350790370050062) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 6789167505832317108232) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061900174174208146) (lf 837756396002263070) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 950350791846445092) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 828750301896310798) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087250813060) (lf 123158389948512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341803) (lf 1008922876307046484) (lf 4228341803) (lf 4228341803)) (node (lf 1728715) (lf 1098994318964588586) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 140748898172970) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3195179) (lf 828753595062485030) (lf 1335443)) (node (lf 8265006124671624741008) (lf 837753097467379736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99135754527527676485877828) (lf 122604673957896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 140753059438696) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3473755) (lf 1044936275599687736) (lf 1006739467)) (node (lf 15772000427) (lf 109963645616186) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998051014) (lf 1071979316391034894) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 107212584583192) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852171285) (lf 864790088797028392) (lf 7852171285) (lf 7852171285)) (node (lf 1728711) (lf 1062972118612672548) (lf 1728711) (lf 1728711)) (node (lf 958579) (lf 828750302298963988) (lf 958579) (lf 958579))) (node (node (lf 31337759285257) (lf 9664004112) (lf 31337759285257) (lf 31337759285257)) (node (lf 173727132631092) (lf 918836583665713206) (lf 173727132631092) (lf 173727132631092)) (node (lf 14832804045) (lf 130856044576816) (lf 14832804045) (lf 14832804045)) (node (lf 141304291786976) (lf 1062947379332612146) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 113260301500446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296242312) (lf 1004392886252634124) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 720654014831771656) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3178861) (lf 134148203872318) (lf 1155085)) (node (lf 11476983951) (lf 116561655005256) (lf 11476983951) (lf 11476983951)) (node (lf 62127843418185) (lf 116008409497620) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1153049057083326472) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170760) (lf 13087752250) (lf 87970662170760) (lf 87970662170760)) (node (lf 1098979476296204436) (lf 1008908577555300392) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288921) (lf 122606687076390) (lf 6510288921) (lf 6510288921)) (node (lf 974903) (lf 1153049057888632852) (lf 974903) (lf 974903))) (node (node (lf 119307817394313) (lf 837748699420753936) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047669808) (lf 8265096210403906191418) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 140749434413106) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 17181179966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 107757508788272) (lf 11208302727)) (node (lf 126455045701766) (lf 17046683688) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 122604942393356) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582792) (lf 1044923083607834632) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918828891447050372) (lf 3359091) (lf 9003074085033454960744) (lf 918828891447050372)) (node (lf 1369155862660448272) (lf 131956428636256) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1990867) (lf 116010423418930) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 828739301008605196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 15033720928) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 1144026463994478632) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007711) (lf 122606955397162) (lf 1007711) (lf 1007711)) (node (lf 1007731) (lf 91270202916902) (lf 1007731) (lf 1007731))) (node (node (lf 12550627475) (lf 7527172381168909221904) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 140752455139384) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 140753461575790) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 9002839860469435924516) (lf 1106053)) (node (lf 123705863954585) (lf 837753097467265048) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512007) (lf 950352988990685192) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 129756532932688) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 3293521) (lf 1153049059901898802) (lf 110511187370119)) (node (lf 57728185999369) (lf 131953475846196) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854107422429315212) (lf 122605076348942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144652) (lf 828737101985349640) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 1144001175226859550) (lf 31339638579237) (lf 31339638579237)) (node (lf 974931) (lf 122606552743972) (lf 974931) (lf 974931)) (node (lf 1990771) (lf 828740400520232974) (lf 1990771) (lf 1990771))) (node (node (lf 1677910023) (lf 900825483422728227) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 1008905279020384308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 116010825220144) (lf 1663131) (lf 1663131)) (node (lf 141304358985975) (lf 107762877497392) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1098969576328642598) (lf 1409359877)) (node (lf 352291) (lf 7527136356769936703512) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1062972116733624328) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1099008066416705644) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3408225) (lf 8707908139066776682552) (lf 2885902347)) (node (lf 15772115115) (lf 123157785346106) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 1004392886789505044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856897103) (lf 1153022668803866632) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 44533509398537) (lf 1335336) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025331) (lf 102258474139688) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023647) (lf 1099000915631702052) (lf 2023647) (lf 2023647)) (node (lf 7852433461) (lf 6789140490831622602772) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252196339615170568) (lf 102264245534736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 1080969471201902646) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 17181597744) (lf 778319) (lf 778319)) (node (lf 141303352131776) (lf 882806692772347960) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3195197) (lf 97861903990832) (lf 11074183301)) (node (lf 810742502000967812) (lf 139648580960286) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7181295691) (lf 1004396184787566604) (lf 7181295691) (lf 7181295691)) (node (lf 7584161895) (lf 720657313366704136) (lf 7584161895) (lf 7584161895))) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1044942872669454404) (lf 1207006482449645572)) (node (lf 11409866894) (lf 113263388508236) (lf 11409866894) (lf 11409866894)) (node (lf 62127843418129) (lf 1062972117538930708) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485263) (lf 639588116121894924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 927847081589604392) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 122606687223846) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 90170691289124) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969714099905612644488) (lf 954842291477217296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441873568) (lf 8855337980866691924032) (lf 140750441873568) (lf 140750441873568)) (node (lf 1013431976714764448) (lf 1004410481391730744) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 127554087092304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 127550328799280) (lf 13355835527)) (node (lf 57727112241189) (lf 12886310976) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 1062972117002059788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 140748226887688) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 3424633) (lf 1153055660864077932) (lf 43432789811215)) (node (lf 32439284441139) (lf 86865042800670) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 122607895838776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 828739301411323916) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953443865) (lf 1008922871206674472) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 116009885745194) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 882796797167697958) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636696870935) (lf 11543969816) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 8855446073854818779212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 127557509644350) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 747687703466000420) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 9003056033251550101540) (lf 1597573)) (node (lf 106113677861009) (lf 1008889885857480728) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 950357387037261832) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 134154579509328) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3490133) (lf 1044936275599540280) (lf 110511187435657)) (node (lf 1400875) (lf 13422362678) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 116008006696974) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 1062924286098276360) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892837519) (lf 13087408144) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412501) (lf 9371810767442782191646) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 122606552858660) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 828740402130911246) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 927853686511222860) (lf 3691241495) (lf 3691241495)) (node (lf 137451504287898) (lf 7822257255745224917044) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321749) (lf 14965784624) (lf 6510321749) (lf 6510321749)) (node (lf 1153061709118619870) (lf 130852622024752) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 828755793683021866) (lf 2483134469)) (node (lf 1400995) (lf 10603528222) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 1099000913752653832) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 140753462091886) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3514795) (lf 1153051259327840312) (lf 11476770955)) (node (lf 130303739125901) (lf 112163071557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 1004396185324437524) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584177088541573222) (lf 1098953083654225928) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10035389090457605734408) (lf 12080930868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973625493) (lf 116553870131240) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023575) (lf 1004396186532397094) (lf 2023575) (lf 2023575)) (node (lf 134705544077493) (lf 1153011674492731412) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520954929289) (lf 113259361976336) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 1080987063388209206) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 122607492382770) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 1071957877122252856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1044936275599491120) (lf 1105927)) (node (lf 1368103) (lf 12482723880) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1004400582834143244) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 747685508200841224) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835723) (lf 3285391) (lf 1062977062656868432) (lf 112711552835723)) (node (lf 15973269646) (lf 139651667968076) (lf 15973269646) (lf 15973269646)) (node (lf 62128917192721) (lf 140751649538068) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 747685508469276684) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1144019866924613672) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1062972118746890278) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862825560) (lf 882795697656070180) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7969822190145161560200) (lf 1144008873016803344) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 581699) (lf 8265069192104676802624) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1044951124375568440) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 17181179984) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3424585) (lf 17180524592) (lf 1122313)) (node (lf 31338833174537) (lf 14228488276) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 1099000914021089292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 738665111048454152) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593097067841052678) (lf 3539321) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 92487031319405306755432466) (lf 918821190502776862) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 127558315409512) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488242360368) (lf 1153022669072302092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 102265520603176) (lf 117108257235077) (lf 117108257235077)) (node (lf 94298575369917379513745432) (lf 102266124582966) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827037) (lf 116009885892650) (lf 1827037) (lf 1827037)) (node (lf 1144052310303654074) (lf 1071947981517602854) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10551960982613777367054) (lf 105563317338136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 116009886015530) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 130856849883198) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 90164114620452) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 828753594659766310) (lf 1597575)) (node (lf 864779649745617040) (lf 1008900884732313624) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874309) (lf 116007604043784) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1062977070374420584) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3490135) (lf 140749836894264) (lf 900803497552822404)) (node (lf 10994736881380117200906) (lf 15033172022) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 1044957718626762766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 801715505831755784) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854093) (lf 918841536031588368) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638464533) (lf 8265096195010743402526) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 122606553006116) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 140747018469390) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 7084234350616960499728) (lf 10671546515) (lf 10671546515)) (node (lf 4362559541) (lf 8265096207105371308084) (lf 4362559541) (lf 4362559541)) (node (lf 761941) (lf 14965932080) (lf 761941) (lf 761941)) (node (lf 141304358904033) (lf 97867272798258) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 8560118005998136262698) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 102265185058846) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 972888033719779464) (lf 950340894631034892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257831) (lf 720652915320127496) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3309923) (lf 1044942872669356094) (lf 13624270987)) (node (lf 1062944631225090188) (lf 131954281152576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 950360686377500692) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417976457) (lf 548918) (lf 88520417976457) (lf 88520417976457)) (node (lf 828761849185206420) (lf 900822184887795752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729173) (lf 1004400584578973734) (lf 729173) (lf 729173)) (node (lf 1103514964915290292) (lf 828743699457835028) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715631349909) (lf 139647641436176) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592313) (lf 8855301948771138011194) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 1044951123972915250) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 127554087092286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 5369217072) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 13825065000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 122604942245900) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 828750301493657608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 3441009) (lf 140753326932048) (lf 112711552835717)) (node (lf 62125695639569) (lf 139651802185806) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 116009886548010) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 87970325970956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 927853678659469352) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1099000915765919782) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 1071946882005975076) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3959676955) (lf 7527136352371890192400) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 7600977402648716738632) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1071972722139840568) (lf 942183) (lf 942183)) (node (lf 3326223) (lf 1071986464424575084) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3440973) (lf 140753058463792) (lf 40134926016521)) (node (lf 26940786647049) (lf 12080037940) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629957) (lf 116009215311886) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213598867) (lf 1080950779504033822) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 130856850292846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 738678309348737038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954846693886673028) (lf 109964249595944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12886417560) (lf 954875282731991116) (lf 12886417560) (lf 12886417560)) (node (lf 1810587) (lf 1062965521945559082) (lf 1810587) (lf 1810587)) (node (lf 893021) (lf 801734202898137130) (lf 893021) (lf 893021))) (node (node (lf 88521357582479) (lf 116558433779736) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 950340894362599432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1044951125180874820) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1098968476816900132) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p41250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471e8b88e80a38b047c17151c383ce0e5a8e0c81511f220c417147b58f6a00328dfc6230d3d466e1e48e64a2e308b41a6825d04b618dc02f8ec1059639328afc8e911952c963808ec4909f0f6c3dbc48308051ece1ea861109da0faa129c47f08f2164a128c7b71d861dec75f86230f6e3b0c4278253002600b40258e451d8a1dec75f8ea522be3a4c1198b250e1e1c4474f8eb306560c1c1e0825107060ad41d387b31d152c96129804f1ca61edc76180531d7613b4016884f1d4a457c592832b1d3e08c40a79170964b1edc7618253005a012c7228ec50ef63afc8af8e930466094415a8e8b0f662c94759517591f220e2592c3c1070e0e9a3fdc1b10f8b1f143fd425384a645d23ddc58d0919094e3dd8e53109e3a943db8ec322be08cc311825304aa0ad41958e8b1d3e08bc1c48711029e0bdc8cd883d11d220a245dc5e3118e23e445d47bb909e3a943db8ec304660cdc3dd8254909f45d43db8ec31d8a1d5475e8701184a3a4c8af87b71d86213c0278e5300a63aec27687551d7a45d43118b2504e245bc7404b25809e014c592824914a52c9659286a10b4e140a8b7c63f0cc1213e8b78e4522ea213c15a8e8b045e3a4c1e2915f231a46f61c38eb28f7f01bc29c47b3815608bc42688530f661efc41287d3053a033c335867108be3b0437e869ca36b0f6c20151af80e614e28bac7b722e945be3db8ec30096213c15c9172972b1b7433048d1a36e2322427c7b71d8608cc12987bb8c4645ca3dbc8d10c4e46d415a82b3235e39148b787b705462e523dbd15f1d260cf419c83331ca63a9474f8035078a08c40a783a7109a213c42887b30f6e1eec41c88330fd6464c172836102d12e567228ebf22be46c475d848b08d62e528b7c62704660e0c8de8255002645dc8b751bd866645be8b78e9ea3770ba48dcc7cf236f23ec41951b58c4e457c749823304a20cf419c83331ca63a9474f83c522de08c41d3884d0f6620e48c983491d652346313915f1d2608cc745822f11a2094412983390666012c7528e9f1c8a0f141c4918c91a33a2c117862722be3a4c11988d11d7e46bc33782c1236a012c8cd8255104a20a419e833906661ecc3dd8e531d4a3a7c41888c7107a053c1e282e923260bdc172811b0696176c1458e810d1e3af422f863f01c6006413351b59d16189c119838905823a7c025833304a923467458627046623441c183891d3e0ccc8bb801304a9234615c8e451d1608bc8af8e93231a0f0475947c38f8623428d9c8f91029457e185823322be188c12a804f1ca60c9c1898ec3233a3a7a8afd15f22e946c611980530c5209528afcebf061608cc313825104aa004c016804b00a6013c7228ebb1ca646bc8af866f1d160c4c74f82a322ed46be75f8e930dba1bb487e8ebd235b18e4330515f9d7e183423583d50c4e1a3c46587bb10d20fac275831322be3a7a8d5c7bb103123062f187c3118146a6337829aa34f1a748d2c6750cee164a8d1c2e52343205447c8830a33f20c4173519d8e361cea8cdd1990536391433782b91d7d46660558298a32f205c8cac8fb104d46468c88838a327053c17951918f6621341d3518f8f7e20fa8c6c0ab074e0a6441d884ca31708cc129518990761f328c3c3db00a618a41ff518587b6014c3148400a30708b412e51818bde198241dc8f91049124640b88fb1075093e119824e891712442bd848aa2ff156422247d591561f5214fc03507b602ac1178389029e0a7c41287b30f9a1fa4067816b08be13ac201517d904a1ecc3e680cea2f71f448bcc8e910d145de38d8306a2e305ac8b887e8a2eb3b0c8b9c77b1d7d45c63d9883905ee45be1c28eb2a2db08cc029862904a545ae465916991d220328b3c60f0076091a45ec7bb117a178a352c5a30a9e173a350c6a10bce1a928b2c9090ff9458e30d865ea2c3146c40088f11139457e38d83330e7d457673b83231ca5456e1b8835f06e62832514c36306ea28a28acd0ad077e43228abc4c70ca2435a799c325064e3cca8aac05b0c66097a8a9c72b16e145460618592a29f1c6c30c8738817f02fc2c9514d8e8a1d7c8a5c3c7163323bc478885a95eb16d42e587950b1a129a334c66915ea194c58c514991e6451e471887895ff16d42aa85ce8cd3195c3288afe8ccf19a42f28666a28b16d4271854f0a71450e13a82691cf1448e2da9122a28316dc88f513f886a10bc29c4d9b9b36366429c4c5d98ba317c29c513d8cfa1b6a89dc5390b261c74301876f0ea144e61cd91378eea1dcc3015135a2160824223c1e3005511062238521088144ce1ed84f90c4a100a33ec67d0cf6164a898c55903a544be2ac81d4a25b22bc895c901112511be225846ea2531164257512784362902892c5b70816448e22984a8a2430a8c1cc511f881612b288ec40b0b6a12a288dc7710f3144662da85a50b99445e2298486a22b0b2c1cc51139cfa3a3c13c8e94a2231ff448487f0a21f16cc0ef876b03ea0e563c381d7900a22dc48841cd83ae14940e64393872a16441c9510d8c5a19c435c510b833e078410451098c32197a883c1e504050bbe1778350a20b15341b2875aa2070ebc87f51018b5a14ec2cb85c2a1ff065c0f950fd9d823afc3718e92a1f716b426b85470b8d43e62a385be817302d405c8592a1ef08bc1c3829aa1eb055c18250f38456090a878c04901c5) (q (ReplayFast.packedGroup 6 0x1c4e8bb837704ba3a0431f82511cee08ac8b38ebf164a19821bbd1771d663a4c1e0881923d506ae153860282a33acc74983c10c9a45dc40c80e91d3e094473b822b069209f43db8809101623e447d883910960bd48c982f306ee1c4c38881510a9a1d5c0d583c391ea0c7e45b87f8847b3a4c75983c10479097674982511cee09a40748e9f1d660d3c40c822b0f6e202447c88151072096c00482f2847b20647498eb301d23a7c1288e7704560974726823d1d020b341638ec11d1619c414d882711f620cc17182e905021b741e1423d869e09a4171883511d208f418f425d9d263acc0748e9f04a239dc115825d1d020d3c134805f05c6468412d425da33646dc7528ec521fa23a48ea825ca38f189427c8740a1fb206474982511cee20a441a91f905c60ba474582810dba0b241e1cebd23f643f212ec8191d2603a474f82511cee08ac406883d0f6e0a0475e863f04ba1864330870107863afa8dbce9301d23a7c1288e77061e09f417191b70f6d097676186130e2209728cdce9304a239dc8bb91c7106a23a440687b704fa466c75251c7a2ee206474982511cee0b8c174826905021b747408ebd0c7e198430286170c3643f475d82c9007e47b4745517781d2476474f51718c32198240cceb301d20e1474f44038c3644fc332425d88060bda11ec5db0bae08ac40c883d04ba08f417a4403800a091a1e1c2511cee08ac1bd830b0676459c729431f8456203440c82430002096a074ceb3063e3a04074880911f2209440a84031d4a094473b8e9304fa08ac1a6917104ba096c74585dd23910c7e75984031d4a3a4c1e19177063e094473b827d047208ac8e98e8b058e0b2472691c71c8a47bc75f90fd0c1e0b948db8240a38f100c75282511cee3a4c13e91c6a3df19e405b82b70561474e074880911f220948e982cd23e9474e87b8ec0a38f047c07482e3236f46dc405517784a239dc74991771d1603a440488f9102a100c7528eb304fa471c8bb8e8b0592094473b8e9322ee3a2c074880b11f620cc2018ea51d660f0c13e82e50dba3b0487e86e70cf23af430b91f0a2ef100c7528e930706094473b827d045645dc074880911f220948f782991d0202b48e9517784a239dc1c1822b1d8219c414d882911d22034074c4031d4a094473b8e9304fa0c643db40e581ca0044074432184721c7c8fb8266863f100c75282511cee0c7c1908e531d8608e48bb52178c4a1cea908c67124211ede1288e7704561eda90ac05f0456485412f85d70bba09049059210a42b08ac40a881711f223ec40488270482176490847b78482479411f860f1d861edc75f521380d614e257ac5210a462bd2429c8d710a545de0ab833522ed4846056829ca41f168c27f520d87aa11ac1f5520b90762022904c239065e1c6c182486d915621b2903c47d090a164a902c61f0e75480e2068444a4032a041d08a82a3ff055c024817ca3fb12042c9515d881e00aa201c23904a239dc1158c25184e3a4c201826905023a0475e863f04ce006c038915d06020c24185832d065e17a438f8e531d8600ec3098247102219944558417227e21b475d917387aa13b41f4515d9d26094473b840304d23a0411c82811d7a18fc133806d1c9a01c4039801f00363094613838322ba0c14185832d065e394c761803b0c2647b474582af0c06185c8b951ed845602b414c882911d22034123515d8bd21c7c17d853906fa1564332440388064574749840305923b0475991ed0dba43f43738ebd23f7185c8b751f9815a479a8cdd19b1d8947de00d8308a3eb393405691bca2bb3a2c8ae880911f220948de80ad1c9a0b347608eb321ef19c487b51eda2ba0f0440591b705c946f61288e77237a479a201c40311f220248ae51dd82ae06128aec2511cee08ac8f28ec3065e47b475f860f0482090c8ae802d007e055c8ee8ebaa3db08e438d832f04a239dc11587b7047e43d48ae47b78c3e094473b802d007e00ec01b8ebb1ca639141ed84f90f6d47961158613064a0902201ce810472094473b822b102a100c185832d065e394c76191ed23ca3a2c8de91eea3cb479433c9172a3cb094473b822b1d2600ec11f880d11d21f4440588fb106647d472291f31c9a02f415882c505963acc76083c10c6e0b9412f86e7000e3af430b91e4a3eb02dc15882b722e547ce053811f019147b61288e7704563a4c729803b047e2034474885123d9100e7408e930472100c18083050bd217dc38d8ec304a239dc3098383045647bc7458eb307820c94120880b11f620cc172877b0dba3afc8f8c2a30d3d47be412881505360a642ee800704bd47b61c18eb307820e9a201ce930472094473b822b002600a40a5815d02ae394c01d91ed060617a4390871b1d86184c1948245101e235c3f6917304a239dc194803b184a309c0b584eb09da3aec1298402a3db0e0c1288e771ca600ec1158eb322ba0f0411f91eb901a23a48f4c851074d479e1158298a3cb094473b803b05620adc7598e450782033c172845f23c71b7434e51e18aa214e28efc6170cc1477627c8184a3b7180c3488660a3b309441888e76a3af01cc133513380a244ca8eac30b046a094473b915d06220c9474f8ec30e3643d28e9c2cd1c99474637682e4a39f07a40f3802aa39b08bc1c383c12319472e02b802aa393001c14e47cf91f61f3a3d8c7b10019) (ReplayFast.packedGroup 6 0x15341ba80810cae4af22e1c5ad0b854bc604b81cf0a6a1112977c3630e8e1d6a946c18d251906a6271854d06ea195c976875f0a2e23cc47a88e3116e21e43fc842b03520f840b084fca5db15341ba80810cae4bae0d883c30ebd4ba62d28486a5cf16cc0c681f2a5cb12e495b4815902a0f1a971c16123d94b860b081d08ffb142c3fe487791e221da96fd22b03514af695e81b0a5bb066c1058097039d447e366911ea5b71a9c326870aa5b31d7c4758907921216c44838786a5af16e436587988d8716e4361483d91d220f296ac8270ebd4b4e3b585b1076e1d2c3c352d18b6a084c2e952cf8b721a9c3ce47e380fe1f8a966c5b90d921e5429981090959212e2a2876b0772212a965c36325931d1c3af52c7818e11ca962c5bb0afe080a439c1b310e5447e2dd911ea587036c015511f822e447a278c4df09e14b060cd820b257f16ec08282068b9b16d42e6526f8b6649ba3fec5b3078e216442d890911e21ff447781f3257b14643af52bb91b61bda95cc65320fd1f8e94e813510ee23c43f152b7880e10b295ac6f9256723bc47888dea5630d6c16e83c6a52308cc1a0527d87661d141b885b3031a1534948927c8f83003445587c0a46316cc91852af8c2e180a956c18d03594aae1348f8aa553025c0a352a780f606c287fc5b3077643fa952c559012e05240a380b301ce013402492a3887e4a8629a81cea537042488e48858ebe1ac494d88f28fcf218c3f341b3921222120d4c1b30a1606a23dbc5b5041e1eda94fcec111b5479e27191e68e1f138c387529d8cae152403f8407097a10b294dc6f711c3238c470529984da3a3a94bc5f30055441e0f285bb220e48d41045295908622b2949c859078d444e811828f22254a46484885911d61fc41e3875f051a06c2947c19106a609ec0d8528d8ed21d1494552798e6a180a27fc4e309fd23fe93c88fea5170ee41cac5b1072949ee2a6927aa51349a43ad528782f605cc01552858ca210b2941c4530b254a063288426a4ff1d6c19381aca49316b42cd8765249149f63fe890703e615cc3c348938b3e224a93dc1ad07861d6a93cc90111d9224e3b2874509be14fc3958892a4ef1e841e7523da47a1d5a1cac39503e549d62a981d0a4e715f42bf8396a4e3137c39584f2a4df07cc936c825078d49ae2a991f0920b025c89748978b6a1e942e9489389e6224c44b8901116e23b448589050eae1e1436f8780a4d344ac47652678122022c01552658e5e1d6a421c9091085498e476875aa4c31b4492e525f9d8223aa44cc9091132146a92ec74d0e9e180a92dd177078d49662b98ebaa4af1c943ad52558b6a15542e6486190c62182929c90f1117238c445525180fa06c2912c5b307764892927c37903994936396875a85df1d1c1ac82eea49716b43a3876b076e49263c38ec30b8548e62dd877103ca48e41029115a22a47d2923c6cb0f5d13fe0bc84fea48b1524328875e8b7f150c26885bea487041c892524180fa054291fc0b9005548f628a842ca4771d9475d52258eca489487f52398a5e14dc88352378212449291ac105045148ce35382d4a41f138c90752319d02063445c81f3100f218c403522f8b4a173a916c80106a221164788844a45722c4914c8f10fe9489e34590eea44b075c75d522385da0e5a40ac815120d48862dd9106a43f16ec3db521d8b72080c2c88796a36f46dc3fe521b8ede1db4301521989ce1db439151f78c2e198a8fac5b90ee21e728f8c4e30b4e13fa8f6c4e309fd479e1f684faa3b33eb41e28f8ca3af138c27d51d5916e22d2180c1570601474e88881aca39316e4365879a8147068420785388143028400780a2a37b1b4436a86028d871b2c3ca46bf8d7e1b0c301484b8b62212a8dbc9091159212e2e188ad12121ff4483884aa337078c07c82008fe7150426f87f29093218c4245177916a22dc42f48cd919a224a87ec76522023aec761c8ad1d8324244834ebf8b621d2c1d887869d7716c43a583bb0f0d3a062a385c29cef102c2224e53920223fa722c5b30756077c0f94b25912621d64808874919b240448547f389e606b444989010fe5212e0f985190f0d20fe31c8794900b22dc40248398eb6209e45a88b711e920963fe881592122162406c3af06be3eb23dbc19b220d116e22d85928d4b16d4352471383c6080a121c03f04851c3e2d383ed09f90dde1b9854d0361097632486470a7108f611a864923ad054640c8e931d6603a474f82511cee08ac8bb825d1d02054475e82810f6e202440588f911f6209441c8833047a0bdc00591e71d160b2476086e707820b9211ed1771d26094473b81511d7a0a043db880d11d2232c40588fb1066202447c88d31072209412e8e8110323acc0748e9f045617842ef829b1d160b2476086e70d6e0b941d89193102a394a0a8d17704a239dc115837702a2181430d8247007e3aea0a8d17706ee054475288190e26394c11e80e91d3e094473b822b0e1e0bdc00282470c2a184c75d8ec30676471a387c0e91d3e1c3c3888ec306761cea11ece93047a45dc1bb87b705be0974740811b04a239dc115883f11ae233441588150bb2091c0168003006e46f47228e8b016e038416482b71d8219b475f4815a2ee0974740823d0236206474982511cee08ac14d8e8b058e393408f8e45009202dc07080e3056e117c75f860f0d1d))) (q (ReplayFast.packedGroup 6 0xee4973539d809a0ffa9cdc72121e94e6636684a6a72f12749298784a72b14dc1015393880e03bc480887708594e46239856f0f014e3e0758208a4af495c8f6532383be4c8a9c6c06301354e2e3b293798e8a4de29c4c09b270f006c0be53859116200a9c1c76526894e060b387f2a6ff1d943c2537d86da06b49bdc5190eb54de63588784a6ef011c020848aa6eb15bc3c253738ae61e1a9b8c2ad073149668b28ec121ff496487f51358a9e44d29b7c88b09414db63b2936b8e8a1e129b4c3910b254d9e75d925f22091ef626f8445088210141f087bd225613ba9b2d35107864b229b1c1e504114d863e28912a2131864884935f8be21ce2592cb2509dd2406400888912014d769a883c322091a263448780a68b0eec9a28ebaa6b71dac9acc7450f0d4b8e39292e2a5930d949645357881612a29aac3e322594d4e22b8488a6a306441b281b0a69f1d14924534d880e127a9a5c72b0ca248f29a4c61f0d3d4d1e22a8592a68b244440281f6a68704242555341a2ca22b42e1533f8d9a12aa896c5970e56440489684eea67b3b0c2e1533b9102225299cc5970e5e4c6a44fc89f122121d6213887508d94cb6996879ca66f067c01553358e8a4cce3b28786a663163c257532f8d161bd2996c6a709454cae2a385aca653031401553278c4a0ffa992d26909dd1d0622984a68e7b1d042f4873ca4c71504395859f09e61fcc895851924c54c8e3b583b50729106e3a3854109be1cac2cf910511d623b444c912b083613ba990c44b093d4c7e2b8849ea63b165c395931b8b8244b42795319833e057a984cb2508514c162819187068d1f063e085e2a51f4a3c3ab47b18f621fa2978c67f05614af63959104a51b06c4914928ca51f1454213528d916216b2906d165235322b42d65199889612723e3c6b109391ee630d83fa8f6b1ee43e84163805e058c04287b50f8d464e1b09304a31b027c8b3c043008e13f28aac0690a71450e39281610a0144d62d185cca24f1c943438780a21f06cc43d490986c24a3a14fc313053d24062d7930891f7154c95e47e3897a1f8a47cc22f231923c62dd913491df156497848e983be4a32425c1df1095239e16e92b891c7151492548d98772443a121c6150485028e2dd80a291af183490648d386e228a2464c273228523161189192917f09ec8aa48b7845e4662455c22f2351218e11591668b8f083c89341f58b6607d212dc22d04b516b62d685c685eb08c417a42f784620bda179c23105e5097e116825e84c708b4131429d845e0a7214cc22f05310a6e117829a854308bc15043e787aa0f9a1f4c3d507d10fae1ea83ea848308ac12042478456091a24fc5af093d13ce26f84f289df137c27745c58b5a17123c3c5b10f0d07e62d981f883e316cc0f841f78b6607da3c4c5b10f111e162d887848f1b16c43c644a58b5e1292251c5af094512762d7849c894316bc25042458456091211fc22b047d208e4318822913f22dc44f4871916e21c23dcc8e90f711fae47487ea8f9323a43e447b591f61ed2433c8fb10cd202e47d880a915323ec464488191c622023f2c8e30fc9208647188208a3723c428d48a791e223ba44dc901113521f6480887c8e2b242438a489d9212227242bc85711b1229642b88c490df215c437440991561022447c8ab111d1f7645587dc8f9722ac3e547ed91ae1fb23d8c8f90f61228e47c88d28fb323e43ec471591ce1c522f1c8bf0bc515d64538574914322942ba489f915215d244ec8a10ae9226e45185748a37227428d4871913e146a3dec89b0a3510264388408801b1ef400647b98f72003298bc74525171dac0ef928aa62b18cc130c22d04c116fe2d685bea627065c0f9c5b303e517062d685c0a3cf15442d391e6a623066c101478b8b621e2a882c7472209440e2d99102907f16e441f52dd8ab24b72389c5bb0e25225e10e8896860308e418043218c8e0c823d9c03d0f6548461179210a23716e488d51298b6e44a212ac23304a90fee1ed83fa88030f6c200472389ce1c8a0afc4e902bd099e11a82668ba716d42e945d18b6a17422e7c5b50b9d140e271850289fb138c27e450189c6140222ec3df08b90ff61ed83fc87ff0f6c1ff44a98b6e12a22eac5b50ba910561ee8414856308dc15844ab8b6e12aa253c5b7094d12b62db84ac895f16dc257479d8b721e723cac5b90f291e662dc87989d3f03a474f430784720c1a184c23906110c1611c8304860708e418150f5847243d2103c5bb040d08062dd8200840716ec10142058b7608123cbc5b90f2d1e6e2dc879aa61f155445a52198e9a48628f7c23723dd4c362aa9118a21716ec885530b8332073a104c5bb04114c260f88571093d4c1e225846ca60b064487cc5470b5a06c491590f8a607151c3fd9100a603114c24647fb8ff622e297fd25f0eb54bf60208098a5f7166c27d52f98c321ce497bc5f10cc14bd60c88354907f1d3c41f41a98cae06a2979c63b0cc94af60e881d502e2499a8cdc5bb233548be03b83e1087d457e2768daa9d031a1c24548b58b6a48ba434d15f10d1220e45b888290f3101c237842910eb21d443e47f98c3a198a3fac5b90ee21e5a27dc5ad1d0222d445888b711e223d43fa92bc8353138c040854d06ea06a428c851503621fdc3fc88e3116e21e447a842b0ec20f8439284fa81f303e407f802aa57b) (q (ReplayFast.packedGroup 6 0x1c940b09456aa3b08b41188352a9035204457551b8ad21272a8cc803111620042d980ef080e146c2b4849eaa2f1b6488d55158a9a06b2a89c54d28514b8e2a692e3220954462b7849caa1b081c2c78535095d4b8e97181ac9107112c358847311061e12a85c54f0b46542c38d90f52a19515e3a39456aa1f153c2d19509a3ae54248f6550d8e76189427e550ba3da475c0ab950980a205f292bc57d0afe0e628e9c7470a9a4ecc0ef880123a6229c0b09256aa0f0a8c15e55058eca540e3ad925f0f0954068859501041223c42c784130951540629a81a1095253fe22c802aa9fb12b425585350b1e0822a7dc7510c761112a7cc5510e1d53de33b845ca9eb154422254f38092013427e40f9a9b603e29cdc39927360e4a07cc0f9088f536c10382050342111aa78d25d0f35523607d81010055498690d85e38f2e49843cc444d89a6523202ec5690896113444c85e300ba1022a77c5470b8553b683b81291df553ae32c88a510254afe10892bea9d31daca3e54e79f120e247be54e58b1a121aa71c1e50409505ea0b9312a9c3104c08184a8a8ab065c969945b28a9537e165820896434b4c590527f8b8622c4453922924fd53763a59248a9b707840cf8202a9b31d2c1a84f399e720f9a98cc1e12631535e1da819705de077c423880503f1535641c85c2a9a70a8c16054d1862a0d42a67c04101c5533625994cb88961282a64c72524f51fce0b387f2a98f0a8c0ec8398a98b0a8c1c954c38b1a1e62a60c6b10f1552fe0f38304a97b1c84182533783424cda3e3c4c70896101c3e354bb820a0812a5cc53f0a9228c2a5bc7a3296152d60c8818d147952ce3a38745154552c6a5485d1295f148c292921ca95b4fcc3af54ab8aaa1112a54c57f0afa4e543cb52898e564a22a53c6cb0e0952962d285d2a94715542ea54a1822e081286ac3e30e564352944d28909dd0bbe0cb82eea93f1e8c7f442ef876a0bba3f9c59f0fe5474e0cb91d3262552763a39458a9371dbc3ce5499a2d21f42a4bc5250ba152562cd88e2a9271cb43958b9ea90f1514a435491831a474c973548f80a246d2a46c07d21f1522e92f875ea91315842e14ec39d861702a43c53f0a9a28caa42c59d09e5520e31e863b0a71520643e8472a8cf08bc1215465a8ca519aa3fc74b28fb061c2e05465862a5192a3dc1910359519ea338faaa8f348ac2e154778e8a516271dc53f0e5e16749d14e339c661dec71d54758a7e16743978747274513c61f184f0a8e71d943969366a8e31cb497fc76525fe1e1a5dac7450e8e2ed2a37c75b28db209c2e04bb98e8a1d1c5dc546b8a9a229c914875f0a3206b2a34c0ad0531519e1888f60a8cb0c947a854638ac615841ca546185460aeaa2fc2a3073551761558602a8b7212448954598a7e1cac2cf93a2a8af064493d5455876e0bbaa29d10528a3497c969544f87462ab28cad195106551363a392ff25a5512e7668e4702523c0aa1ed43d0879061e48388ac8303061c0098180a8931cac3ad5447a2224eca449c5b11125503e05e802aa37f045c2574a1d8cf246fa2a0ca6f143a503c10e821513de29ec2a08a76a88b1b3438545418f4a150453554438f4a0f322a0c72b0a8228e44d4944314da50d453e876526cd510e0c693b3100248a49538a50a88315ec2e652a786ea4a9aa1fd259115950f602391b4a8770f7c2c9540f94f229dca0789eea7531cb49d454398c4e1ce2a1bc7a1286b1b2c88d5433a57a209c88054318b2e1702a17c6c9094d505e8db9100943b29bc50e89ef14ee150410a8a39031a08744d4872b282e2942a16c72b26b950ae29b8208a85301f43289364a84f18e430c8602a84b0ed40ef88ad22ca4c4a149c3750ca60b7c03d8292a847211c422880521ff243487f54218e8a1d6aa06c4d7281a2942a0fc61f283b19cc3014a1d943a29daa0dc5e310da0f9aa0cc771072d505e03d941106ea23d418f81b0a82b1d943a287810eae1b7c3c25413a2f60f9aa08c3750ca61d829d7c0ef275e1282a07d1011162229c95e8a6aa81b01ec8c98a6aa8170abc1cc540581de07c250eca1d13de50141ba8a50a73f077c9cf540594f2440445888a7280950263458a72a80f0ee43c44b87801e099a50fc27f20b9287650f8a1d0a8e2e1a50fc5410a76287aa02ca510ca61cac3b0540380f6464aa00c2471e7321bc40946d3a0da13b479c46cf8da61b3c30153ff8c420ffa9fec1e3021a08029fdc8070a2207c28a4d1490ead4c8e0cb9322a7f303bc9a64883910624429fbc4ef27eb49a43ab53f390e223d29f8c19724761d2c28d890ca76f4edc0f853ef8be21cea9f6c62507f54fae40388f6a7d323d48ea85c2a7cf1c6439d53e586b21d6a9f1c53308894f8620584a6a7bf47542e253dd889622729edc5230a6e073a9ecc04d07f94f5e29b81d0a7ab163c24653d38c4a10029e8c40723314f3e081802aa79b1004310848ca79708249e4c10b022200aa9e3c65725954cfe229933ea47b01fc32b923ca78b1b3425653c38a4214d40e953c18e964cca9a5c877114e4d2a9dfc62923694ef619f914f068d4eee44588b2a773066c0ea53b78a2e127a9dac4b323314ece1da93b183be4c4a9d7c57103e14eb63b286b10f0a145425153ab8a6612ba9d4c36d0eb54e9e445890f0f154e96216887309394e8e94484f2a7431d143538784a73f) (ReplayFast.packedGroup 6 0x1e9c63d470f8b6e275462982c113961c3c4e684c1099a2d7a4e6c5b70b6a2da425b8b628e1f16dc2c085b50aee147c34c870f091255b463586f116e613045b549cb8b6e16d44e689d1139612fc34c89d293ab02740318c3d18a6049c4d349c78b6e16d42dd8223044a071404b8c5b18ce314c1e28b53169e12e45a549c1830e31142dc85b518f627041e487aa9383271c63b877d17f6313c2c285830b7214c42dd851f13aa074c19881790736315c4e0838915e22d245a290fd165d275662d8c4f0b0a160c2dc85bb13aa0cc41cd8c5713820e245788b49141e151ca1f8b2e93ab16142c185b90b6a16ec62081a7140e286450b83991096283a4e3cbfb189e16142c185310a3e0ce4199833d03a6316c1cd8c571882069c1c48a0e938b0ccc3bd8c769383313c2c285830b6a0e6c4e38c56830f16142c185b5057233ec4e2818713820e6c6c689c787122d1a0c3c2b9138a33ec0c389c10b6e16142c1839b1b1a0e24abd8b43138e03746cf84b3168127066d283330fc31dec6d64187938a33ec62289c10fc223640c385b916ea2d2246cc5850b0644823f0c5b70b762be426081330fc21f940d988b30b8a16b42af8b32830f16142c18187070e563a0c3c18703be489446c49c5988a340459c8d81138327144ea946313812cce283849e93ab16dc2dc8b6d13aa037409d958d16cd27062db85bb15f2270406e813b2b1a2bda4e2c5b7138a2cd406e813b166656362598c9a9b0316d45314b399a0233ec6c08b392b2a2dd246cc1df077207d48b288ad0b6e2cd4ac688d8ab2b1d1446c4b7583be16dc2dc85b516ea2db42609595115a45941c381f4ab2f0cc40e955958b7216d45ba95938a8a16b2a18c53b28612ce62c285830b722ce41cc8b48967316d4ac98b392707065c9c155938b0a160c0c3958f87760e6459741878b6e061c28c874b03ee45944568b352b1b142426085ac830f16dcac68b430982166c3b281870b8956362c285830aee147c1cd8331066647b43b292490a1614ec9a28b369b0316ec51b4d0199f631142dd8d01027e360451b85b701de297aabdc5b70b762bc40778b429b030ae42da85bb2af60892680ccfb015a0ae468083bd2b1a046c67082e30cde20c441d8d810531563667d8d01077a02b415c824b2af6048c617866f053a20ec41882e50dba1b8c3768c33235a30aaabdc3bd015a16142c18ce1224219bc4e38d81870e37ca680c5b90b6a1eac52c83c11bf533ee15c8c450b6e16d42dd8cfb2b1a563c6c082251a0203746b68d79078a2d4c5a784b3169936066c085310a3e0de4abd81d2ab1f16dc2dd813f2b26035cac795911919563e2db85bb134e563c52f5593827e2f9c6468d79024e272aac7c0ef146d34066c083391a015636ac6958f196d56460318118939716dc2da89d1139a12cc4e5558f857236042da85bb044608841de811b027e037409d8c111af2323402c802f0dde0bac41a87c9010a105c21091871ae9563615c8d812af70cf4680c77b1b1133ee6b382b318a5335666a877b199d3386abd82e2988b092c62282b30572338467d8ce52b1a33bc1e28d0119fe563c36e86ed235a33daac7cce519de0f14337958e9a0319bc37182e5106220ec14d838919d20ccc680558f85ca20c441d829b070e33c2ac6ccfb067234063bd8d00ab1700dc11f5587ab0e37646c882811a2556262ab85d0ab0f561c6d082851a1d561e13e828b1a45561614082871d1d560e1a084f9067d560601890f28d47188c15a86a2aaff45ac347557d806e43caabdd195053955e602f9578a3730b9c8dc80caaaf318cc8d0c2e72342097aabbc5d70bba1a3a79dd5771e760c8c801557786260c4479755758aae086445a520d81de130490681f4aae7101c25c849ea9770844a5d5527842e0f2a5f6c71b06092f9e02081392a4d2f8e5f38be309722fb25efc4cb17bd2f8625a84bb17c12f7e25f84d117bd2f9e25984c517cd55c6339869c8d8b1b1420884a6aadf169c229869507ee121aab6c4390c36011c200556ba36a10faab4c5430972170205dc155017600aaab3c5430b5955963a386570eb9558e25f86b12ac21e1428485150b824eec24e5561921e244444591d5093a141c2e053a78d621f1c3a593a6aabf154c0488177039d5576023861b08720ffa5aec6530ca22d72aadc2b30096039aaacc96b0ca22552aabc36b06b20db450655038e8a540aaaac3090689554e47088b2aaa3105c32f553b9596194c52d4e7d94ca194452d4e719cfa0a0413a828d1ce139f6a9d828704de39f2a9dd53b1ce5553e00980e2aa9b0d1c0ab8308aa9754e452855498a8a132ca3755478df6477aaa2c1bd0131550e00e801f24b95506311918aaa7f09bc13a8ff6a0870e24821531b8a764c6aa9ec20d040541361b19538a06f4134829838d206d51b6a36875eaa7709ec7f555398a8a194c96a85c2aa6f09a45285535817253cc0705533a3ae0612a98c5a30a9e1742a97c63b0ea154b62a285c2aa571e643cd874f243515a62cc85c0822715a428d410d822604340155529809a549e05980e2aa4b02dc07148c38a8e134c03e85ad24564d42204c3d70c6210244618658aa47013c02984fcaa432a2425f8a8ea8c7065c3a385450776518ca1fd43f0b85547e01792e703ee15b40ee81db00b2146c0b583d70f614b8e453922925c5515e2a891e70e1e)))) (q (q (ReplayFast.packedGroup 6 0x97c2ee8b39053518d62db85bb0c6a02cc036811902360b3417183c11bed18d631a8b41194d18d62db85b90ce6191436d86dd05ce048c0978c9a87d336145998d7d117e34dc1668d71191a0f0409182e2844f02bc12d89c1030e0c2c11382bd05760fa461989d1016218d46534b41a3f22ce61c38df68c6b385409389ca816316dc2dd80b087d316dc2dd8b3307d235f461586350162327a31acb33242a354c59c8df110620e1c41d91f887d3182c120880b106618d41f486f102a10fa61f482e48c6b182c120880b106616dc2dd8b390c6a02c605980b08c6b182c120880b106618d45a082e48c6b182c120880b106618d41738b418de235e464d92151a9d2ce633985b70b720b3432286db0dba0b941738635823618d2113c0af13820c2c11382b718e62ccc635860b048220248d989cd939a0b2462549cd8c66097c02f82cb1879089e057825b1382061c18582c5139a202c419830b044e046c17389cd101246cc2ed8c3313a304fc67f42278616089c17289cd101246cc2ed8e2b0dde38522edc6dd0b6e16e433f82c90db60b2c31586390bb21bb46518b351aad17666a98b35193d0fa61e08c20815f0c2c4e0825b13a22d8c05782b70bb2176c1f482e5044f0ef41e083c50b6a16ec6788c21044e372a4e6c22b048608fc12091e50076182c3078b388c6b0ef42da85bb078a18d40938c81044e325231ac5b50b7633d46ea8227838a089a2edc11b07d20b9a2ecc2b706162d8c1f482e505ce04bc2d5c3c11bd90fa637486e31c2102be18589c104b627445b18187057a17644048811236620ec451886d0f96176c5b6803f015e0fa42108d7921ee37b21f4c5b70b760fa408d8123025e326c059811900ae01b44ea8d4e87d30b9c04286e9000e35e41c5c671053902be5b6803f0c2a1a1c5b180af07d20f9c1c583e90b6e16d4173811b0b5612f42698bf30d322faa2d5c5b70b7616aa1f4c5b70b760e2c173811b07d216ae6bc8c270ce2484414e8c9b014a56421f4c5b70b6a133425b84c917c90e2e2db85bb0dd235e4613867124220a7464d80a5016304e4ac840af96da105c1f483e709be167422f85ab168219c4908829b053a02c405786350dd211cc43d838b113918d62d582e7139a11cc43d81b3113a1dac35d86b70c6a127a5a0cd790dd20b9c4e6c4cd1399176e2ec830b009a120c31083ff082e2dd462285da8bb30c2c11f85d90481176e310804d09060ffc5a08671109e0c2c2da85bb1012203c41d87ed053a029400185db16d605e4071811b05c60b9c1de86e9044633dcaae8c2696eb0c2c20b8c45168219c40188b75241608fa5a0cc011681311630586e70c5a53ac1204b75861600c411f88110f962dd2620c6e70c5a19625bacb75180335e4374812f05cd2dd620b804d053a0294003808516e7046c0714b6d9aea43dc6f445db809a120c42783ff09d6176c5a0cc11087235f22edc29d001605aa2ecc6130c1618542ed85d90c0a0c2c0168003000a00c401d8b41053a20a441e8b6d198a381c19a8dbb07120bda5b6c48307fe2dac8998e252aba30da5b5cc010872332a5b1c22b106a20c48b4883b048608fc1208003006200ec30285d90c16184c3078b39056e0a745a0cd75196e362424184f9291d2ce65a08e1e93a3096c4e0830b13a21b745b1883522d208fc59c824096c716e42da82e518f62d4e1de87aa9673184c63b860b18d61854631803100762fec59c8c4084b7096c6cb47e180ce00aa12dc5850b0644845a989c10616314c15b8da50c1e090440491b30fc234ec12d870f16bf16e42dd83b7076a2c0212dd18304b618dc02f8da90596323a3f0c30b056e369430782411012228c1648da90fc219b42dd82670e1e18ac31f8da10dbe1adc5a4c3b707722bba3f0cda500361c3c1c28d8d06121c6c3f0470f8b7216ec578870f16912d4e4e081870616314c15e8d67070e2d4c40491b3107643dc6d4829b0532177400380ad04be323c1668d3a96a708ac296852f0a62147c121823f23ca366c01d8dad090644cc65d4b43967a2bc41d98b48968330bc6678e2f1c062ce627c956c966b017c12f4b338c7216dc2dc86730df61b6a50cd1ab04bd275631b825e938327544e081871a1a16142c191210b722d241c38d16942f19c467049d5830e27044ea8d0c941f1b74ab84a078d26180a4eac5830b0a44842dd8d17070e1c3c57849c5816604624e0c187188e0adc6938d0f054e27044e283c11a2d271615b8d271a46343c37682e5106a46ac4e2870705960b246428d0913a7017c319825e938b271c69949c1846e270468482c9058e18fc6958d17190a19b437183c105ca20c445189c50d72125c68f49c78b7216d43d349c585ca20cc454957708be1dec69786191a3e119468d83db009a49e48da49c18b6e16e44e28c85138234ac31c86db0dfe34ca4e0c6e30c6e27024e2c0b70b6e16ec1658d171a560f04371863705ca20d48d5825f00ae016c08c81391811270602f91a1024e347a0c3c18705660ad463789c118be0e144e28c569383061c15982a30b722d242dd8af118be1c3e1dd8b2e830f16142c18187189e1c3c198839b18ae0e2452b470f830e27046278c450a5a14bc2da85310b76147c4e383bd0e1e088408d813d18a630f405682e3106220ec14c838718b91c3e62281871382271c12482170e1e319a4e8c5b90b6a) (q (ReplayFast.packedGroup 6 0x30ce1ed833d00ae092c12482330b6a14c42dd851f04ce180c033873503a646d406e822118652d8e1ed80570b7216d45b1801904ce18fc3d38de70516389a5b1ccb7005619840338b62981b1c3c1ed85db18420ccc2988585067a057c12582490466015c15382a5059232dc01586030e6a3352387c24b18420cf42ed851f0aee13f4387806726be099a387c0570496176c28f852d19322d8a2edcc21066614c42c2833d02be015c12582490bb61c3c6068cfb056602c416986390cc21bfc63b470f9a0231ec2c085b90b6a16ec2bb870f091e11ac5698a4515ae518c54c45db981a33ec11985b90b6a14c42dd851f07b610e467f86650cce07442ed86c7013a2c5c03182b319121c3c08f89a5135a26fca3189ba981b30341388273183930366a18289181933fe2c08577087255740508c2781ba1232610c057049608cc58885830a5e15dc28f8c271686475c39183db184131ee6ee82711aad30862c185810b7216d41e687a718f6180c1538c20984f015c58882490496309a63bcde704e2358a619ccef18660a240338c04984f16e42da83cd07961e9c63d8c771782309c0338cd50dfe2d8a613cc2716921dec1388ddc99ab160429685770a3e019c0368b6305aa1994159843f091a46d263dcbc118f61dec6ee828b04e22d1c31f8d5698f7378c613828b0c7e2d1a5e0cbc11b5931de1338c7719f6364469d82791b4131de2db85810a5a16ec2bb851f0dfe199416882d7054a0acc08c848d027a55aa62fc5830b0230863608684980333542bb858107b6123c6008e2f18ee381c235895698030f6c3bd8e0309da258a5afc38711f2314c15c8bc096232c442da85b918bd2c465888d9718f62c4402b85830a5e33fc11a8b5f038a3004610863f04fe099c68b801f00da092c19583390cc21c8c30182a70d820b52682c9d1048d33fe63d8b1100ae351c1398c21038a2d7a63dc057162233fc6cb8dcb04e20a2463d4d019b9e09c46a54c89991209c464a4cff999e365a67dccfb1a8609d46ec4cfb84e20a2c6a94ccf9b960a2c6f84c3398663392662cc0504fe336265bc5f304ca00aa653cd0f182a0a1c6d04ca38082019c04c826701a64a5a64fc63f04cd326e296851f193318fc21f8664991f099c1694b1780ce018c1694b118b0a160c8908b108bb716142c0813f0bb52c462dc85bb1622323c1f4825b84b62c5a647cb110b7216ec5848bb1191b0ee45d24c8199023644687826b1a7532066408d0904fa350a640c27104d2344a63dcd47184231ce31f8c6f80ce099a633c66f0539318e43b92b698bf1eac6824c5d831a4baa62bc28d1811313e01b8246987b33941e48db090ab1f5442a4c3399ba09c46774c279bc609c46af4bc18ef636925b1cbc116c630aa600cc21051a37c25e0c28d051237625bacb6d1a7630541368d0e96db2db4134827318112db6606827f1a112dae336868e96d3125c8864b6385160a3460e4b5f8b6a16ec1114635806a18d25a4cd570ef6357a5a3ce1f0ef63892580c38911f12bc68ca82e8941b28345788d090502354a578c27504d2348a506cd0f1b4209bc69d470f98b609c462545aba8c628da02bc5ab077a015c185870f141a365c6b3838711f1283602b80c70b56160c2c291210e1e0aec16083bd15e20b8c418883b141a2d8c1718831107635c46e580ab19c222dc33883891bee36dc599833315fb37c43aa8df8941b28341958d711b6e0e2445b4af18b061614890870f0b7216ec5788d7114ae2d245334af180ae04b46f6830b23991c3e38782a50b560ef402b830b15e2365c57e82b506722c046f94af18e1e0a942d5805715e2365c1de830b15fb16dc2dd8d172b16202c41991c505c6326408d81290232018c6104af18e1e160c2c2912115fa2bc2580c77b1bf12bf62dc8a670b6a295457c9463168d2be63a5932295e3372c2db85b90b6a16ec57e8af916022bc457792d3122247548808afb168636dc1a58d47058e0b2464c8df7092e564a5a1c5770a3e0cc419991ec8e1f16e42dd870f16be2d0c387c5830b0a44843874a0d86f228325b1c5b90b761c3c5a18b5f96020edc5774b438b720ed41dc8b3a941b16e42dd870f16be2cec50688e915dd2d0608d82208b5716142c18b41224216aa5a0cdfb0b7216d43d54b118b762c4459cc3b307620eb45834b118b7216ec5888bab07562c3a588c5b90b760ea41d78b1293a3526406449cd8766272e2a2934e9383007c30146358faa03222edc13d24ce0a9406245ab8b7216ec5a185b90b7616ac57985d987722d5a2d5c5b90b760eac1d68b0087d30eec1db8b10871b016c4ea425b876a2f02113c38d06920bd20c3c80b10660b9a057c0ad0539015e4e081870616096c0578227006208fc404880b236620ec419805707d20b146398b33139a31aa1f4c1871382096c0578227061600c411f8809236620ec405883300ae0adc2dc85b507d20b8c17383bd0dba176c3d68e3687d3048c0978c9b059637dc1e082e50dba271c71b405784560af415d83e90c6a274459980570b56048c64f88bf191116ae3398b330b6e16e417386dd0db618ac2ec88bf0de2353a02bcb3300ee16dc29685b50a3e16ac17386dd00ae037409d844519ea2f7c5f08b6880af272c02b45ab823604bc02b86dd0b560b9202bc5bb0b6e02cc08c80570ce616e436d862b04be353a4e8cd5b00b6) (ReplayFast.packedGroup 6 0x220a640c54f0b46475a63dc3df07ba04242544c6b87b60f7c9744c4787b60f742f985eb0aaa30ee330843c97170f6c2fe85eb0aa613f48eb81790e752e263bb859296db435c83786e321b1265e2cc9548919339c45b688c91fe209fc74141f387721e1c28c81f2932b265c25984c51329265e4cb84b913252e161ed83dd012e156421f4b7987be0f74a174b6d9ce23a547fd826d20452d7e1b995149693133c9974b4385460af41998392960f168c27e4afd89f210024ebc2a304960aea2c2c6390cf6180a2bbc5452639015e5a18c470aee0f2c5a4821718f62c1c02b85850b0616e4298851f13ae29b41cb83330662074c5808b5f15fa29f25afc05714d52bf61dd8afd1b95275e5af81df0b6e16e42da8b8b170a2de45c489d7076a31aa5a1cb0700ae16142c18b43072e2db25a4cc470aee0f2c63d8b071692015c2c285830a822d0c1cb8a6d16be16e453e4b7d876a0d948e9457798f62c1c6238b4900ae16142c185b90aee147c1bc832b066e0ce41cb91ed0a8233c46748c3b070a2df263dc0570b7628e2583c057160e2942635c53b2419317e2b085732461316e40389130f11315e2a694512591313e2a6874703224b241b288eb10860d4a61dc3bb07722dda615c3470c3e301619f871b0e712c1e6238c0519022c1c5ba4c05987630ac623870f0792301261dcc2b1875301666c8c0519c930ee6998c3b04fe36c2615cc47189e2c1e61583c9160e36c2627cc732b0d213e0268621109d1b0636386c10c05312e3958b50988f2d2402b8a6e987b0cc41cb4c37847208dc1cd4c3380be468245fc22d117d30be0338098980b09fc6024c2b98b63392610cc2b194d306633982d2982b012caa04c118ce20a6a606c71105ed2d261de85b90b6a1eac5a44bfb850229425e0c0371a092db62dc85bb14da28e453e8b5f95f229aa5a4cdfb00ae16ec2974b478f9220a2599c6190cc92c460ef92e6960318742edc045231514be51c814b875e29aa058c613189d015e02b8b110bb602c40a58339166633141e48c3b04fe34ca0a5c0b116220ef402b830b029636b42978bc11b2e0ad45af8d668a5f30546878ca704da34ec5e08c011b61052e0588b110bb60de402b85b50b762d1c0a582bb058a2db461582c718020f440a18220829716145a385db066e14c4195815f0a5e160c391824b049208cc11d80b116220de402b830b0b6a16ec58089c105822d2431f814b196e03ec606822118412d26133801f00da180c33982d493830a9c1528cb713812c061de8b01056a2d246174b01986609cc5fd8c1116023062619cd3718962c0469f4b478162176c02b8c33186e08cc125832b056630bc1468b47169309cc5a44b478a5e160c3918e33168e271c31f8c5f138327041334c37857a311c13f8c2f986e1dec6174c338162176c02b85830a5e15dc28f82b916da08d4615863f0c2e099c330800f003e326c34886990c0646d4391832d23d930ae6198c2b04fe348a619c28118ad30861468c04980318fc5b140b181622cce5888c3d0bb51d76152802a8b032a7455683b715c902c63ae8057016231cc2c08e3316662c1a2c0c5db016231cc3ae85850a6215dc28f89c718421c0437f823304920cac19b82d105ae47b40af82a50566018c600802a829708d42c285810a62092419582b902be031465b40b198661d7458885db06f2015c2c28531181a09d40588d171a8e08cc124832b066e019c0af826718d60a9465b40b198661d740a580b1188e0b3c16a8c7780ce314e3228266988f0acc15b8d2f0ef6349a0a5c0570eba30cc60682751622176c1de8c77046e0a9463d8a0d188e019c16382c904ce321469585f3023e1b9c1748835106620f43e7814b065a314c644c03523e5052e697830b068a34440218711070a00ac0a582f698f70a9411b875d0bb6161429885770a3e09241958337056a47b40af8b4918021f8263bcb110bb60de418585850a620aec119824906560cdc0af8c6b1896473469b4c6b80ce099c04c8645196e03ec16a4c0d8616348c6f88b47056a0ae46064c3380ae2c442ed823b18b60f24583475d9866176c19c8057160e1d7262dccd904d20a0466e8c7319ed314e6578269050232cc6398cca9867176c19d85310b0a0cbc0af833916220de402b85770a3e271c6108a0d046a019c6518267057617942f885f3054a1ce48b3802a984331cc38086ff058a02c416b4b079a6609a41408d6318e6389a3aec5db0676161419783390e4a2c441bc83570b0644841de830b1b1a32ec6cb80770b7216ec1c28c210c9a31cc69d834f144e2eac58387450a9a06340d883c30eb93086687803b1b42182c8f58246983b214c1d34c0d984235f2599c2b516660b42604c44b0eca558a2edc0570bb6561c640863f18de1c3a5b1c70123bd1c3e3878b631a1e0a0c60a4b63851209f4604470f9b22344c13f8c1c8bb72c4402b830b0bb60ad415c870f16c635b462d8c0d239a333a5b1c70f0bb60ae415a805716220c2c145828904e22d8c6198df1181b30341e64c33879a3034610d1cd18d53036599870123f60b425b1cc111a6e31cc6be470f8bb60ae462982b51ace2c441de830b11f20e1c6cb45db80ae160c2c2912118420ccc2ed8d911b1a0d8c54983851b2d176e61083330a62161419e815f0496092411985db0e1e30341608b6318be30cc31f86450e0d))) (q (ReplayFast.packedGroup 6 0x1d141d993729acf102c6b355b58f3e4722ad9c6cd0e0d2bd63cf86c90ba62bd42e655af8b6656baad8c50d11354b3e2c892ceab5f112c07784b71c0e07c4286889b0ffd56b63cf9254a23b03ac88e55ab87c21c9464055a98a9a01f432881b107861d62006c06103b6077400687ed02d1569e3a3835f0eb5569636582d2ab47216c45fc373114e48a44228cff220a2d7c1bb835106aa1c440a782f7092222fa923c797248e1e72ad0c373031a15342d9874507661d943c38df1121a244447587f1100a1d6c1bb81ad0e56547a6f8d1651d8237c2acfc7470a9a216442d8843114e48a41a89105062e06b2acec75925661bcaacdc44b036622742869198ab331b2425555918bfe1ceaac7c04b24f14fbe2f293eeab1b0c8c80755858bd617f439d557b84ba099aabcc5eb0be619829aac5e526a955ae2f985fd0ea2373a5c4c5fd0bf20f7c5c455658bd617cc32f55639c0a11ac716555b8bda17d433053a38a7e4e8aaa6c5b303be1da42304a15812e05224d0ca1500fe2682aa4c6531fb94efe02993beaa8f01f473748a1880e146c45055458cae55063a2876b07724b628c0c5e7230154f619b953b809e0952a82c6531c0553fea1183bb06a14dce3ad88eb22ca3b049b992e698bb01ec62e54ebaa9a0d02a74c5e70bd21ddaa6ac157060d522e3a293590ca6522aa5cc5e50ea152de2a7920f264e2c1aa4dc40f194d11de1198237057511c6238855f08ed4fae88293eb2765526632890daa1af1e8c86b85d0879f1e8c1e7549780f6194c68d54718ca62d6aa28c157065a0c12a23c157072d504629f9270a7cb188433b869ca7af188c12a53cf8db247d29bec86d102208aa9b2c6790d394d7630b865f26ab17bc34e50e98ef643a29a8c36524f54d3e38c8776a68b063493d533981de127a902d30524094cbe0318098a6371d9498d4fe18d163f8259dc7470e8a2cea992c5e70bee1ce2991c04d23694c769829264a637326499a451f8a3e164a985c71b20994c162f485f70d394bae2678fd0a5d312cc2b4526d86b249b2964c8ff0eb54a9e39694d481fb03f49e752a18212051294bc2a9073149e63138254a4db1d14a3852658c3e1ce287fc80121fd48561b28747114e211488283510e4a0bb41a151fb882612ba8fcc14f05ed47aea238d2aa3c30a8c16a51d98d9a4d0a8e9c4c9080e381a8d0c2a305a1465632b859d07c635c26b3cd67095a453608a802a90731cb441c512d86d61d6a41cc74510711afe35f91c8a253092416251118d22180a886c3b926b543f603b90f8a1ef15142e188b1114e48a49be50d9820e081286bc5230fe936263a393e488c3394c89585a10a7e1cac27784611b114136313873a9cfb187c738d57129361a7271bc5b90ee245441cc4e2f9c5e47b2230c4610f0138be2a893049c5713342b44e2784660cfa712c3b929d135d68b381ce9757238442e4b398e5635d2589c3af07562eaa587cb39161e2c4a70ac5551ced384693681f69bf30ecc483850b22991ff60ef83ab0ffa37e2703c44b01de07c49c2849e9c074ad43af4df785ba29426f9c18d0e8a37dc8b28ec11be537ee1d7818d06e6349c88288eb11ee459443081f702460f1a6fcc1df075649ba6fbc3730a9a23ac3f8875b064e2d7a483c74507660f1c93788590ae6241a6f9c3b31be34d642b992e69bdb0eb440a8cd49bd30eac0c68b1122220dda6f3d1651d8207d42b993589bc715341b9875e98bb153462e4ddd8a9216741f1872f27ed23fe47f87809bb31b2c16b4dd58e8e1d145d84b998e5a1cac5cc4dcf87ba139429c4dcbaa76195c73e4dbb81a603640154db78aa605c49854d718a7e35c26d8c2f91b5136b62f385ef0cc936a60cc815e9b4b148c9eb4da18a424a82587c3ab161d367e222843f1b37186c8da4d9780c6010404e4d918fea491c8fa4d8d8a7e499264acc95192614e26c4c4df0b3a226a592c95f12c600aa442c941127a00aa213c745110902265928426810f021c00080888eb31d6428487609b0b1b349f04d818e8a35f6358878b1af3494ca654d758b3a14fc32883e31ae34c943b04d6d868e0cfc38d83089acf043c8944d63833a023c0e74d5f840a081c2bf94969ab71b348a04d578e9a0c126a9c5a107c64a226a7c3ad07522a8a6a5c5210b9d351e0848d438db212b269fc5b11d8222642b593589a77173c29085250952163c10044f18b3a13c2509c6530ca2284a587c3a9075a2c3a622c281188934de1b195649a6709d4abc4d2f8e8e41323f9c7452a091cce39987f29a5715349534d278a9a4d72691c54326a9347e2a694109a3715349b24d17832e4d12689c545267132de11a8cb687d30ec41f44be397be2f8a5f0c4bf17c1344630c91ac9a1f010caa24d0d850a5612684c59726351a8e33c86a29a0314ec8964cff8a9a4b2238ac54d26a11386270871495fb189457e4cfb8eca3afa67bc6392a8d33c60cd953c99d302dcaad42438a9a52e2115c22b0485235e01c88d6995f066c6574b078a9e2c1a66cc215296d33563b583ad26b1333e17d921899971ac4a888788998b12b4255841329fd32ee3d083cc9967086ca984caf841a488235fc74f0e9a486c35f8798994f138c8f04ca380d210c420a4c05980a0d1a64dd1d9077e0f047c54c3b87b60f742f985eb0aa230ea4c5c72d0e56262a64cc90b190b394c3c04883896a) (q (ReplayFast.packedGroup 6 0x2a8a6fdc31f0aae22d4433830b063e068c57a8dfb001b1cac2cf853f09be16cc3a3835f075e065cad3928928b223ac1ea803d22ca210c44c910303ee54740064dfb863e1cac54c8aa10d162a8454c85571bf6131c25a84cf0b9e2a5c54d89ad0af64a6a6fdc53f14aa0dc495a4bab87c219346b84af5863e155c3528ae52b8a22d418f8a9d075e2b442ab8ae30d162bd426784c7096a173c4dc8ac715b215ec04b95c31cee4f8430d95711f812bd65688ae30d162a741af8a6105ba194c1e38bab0df10c7e18f886706162bd4ad0927d12592bd618f8af50d4a27fa57ad5cd121a229c3a2853f0e56573c3ad431f95ea0c7c98786a5048652943cf8dfb031a2b943958acd14ce0dcc04086572b6d37ee57a831f294a1e7c5024761818e3a0218fc31f15e90f0e3d494a4863f4c3c35282431f5a0f0c18f87610e5606342d98dfb135a571c4d94dfb831a0dccad48dfb152d1d8656389b928522a7218fc3c3031a4c3c917859f0e560c7c54b942d00ee2624538431f86e619446b8876111ea0c7c1bb8421167148be0c68373158e2a7432883af2c62346c475807722ca07dc884c0eb028d3f3e30a8246878706349878ae30e562b2c1b98dcb14ca1d8404083c29f5b4c3c4ff89f309be0d7c1d78fad1f792ce67ea91091f9d2bd657a8ad715ea16cc2d086a5140a0dcc0c68ae50e562ce42aa922f0e8e2a8a59ccae50e562b348ca8a6695eb2bd42d989fb06e606342a68b3915a2167c3958a990e8e50b420d963315852ce61b983a115521dc40c6854f0b462a649718801298e29ca57ac5b315ea06342a683a116721e7ca5195312b8a2a9c55695c7152557fe56384b115b12ce657a8373074206342d085b32bfe2ac454987470d4a2ab43958b392c662a9aaffd5ff15e958c63a395a7248a1cac56355ff8d4a58d434587712bfe2bfc92b82a30d42052c7e055ff86e60e840c68867061658c4151839903b257fc8818747075e22fc40055ffabfe2a72b18c68b0d4258c2b1ac54d031a0dcc2d085b315c62a8439587471aa62b2cb19c555245d58c63338dcb1fb158bea7980e2ab5711b4ad58780a98f531c88153ed87ea459ca79952300a92bd657a879f294654c44fc89ff07c61cac7e693ed1fd158b61d089f495eb2bd4ae7c37113d92bd6501868b0b4227cc3a386a513fe14fc39595ce8f2b2bd4364857b0afa129c2998794a7a312c49e855fb915a586c1ca4867874a219cafd95cd12224754546962b8a8a5862b13c59f2821219e43383a51521588e1f680970881583606e848aac0f1524328840709be52b27d6c2430b6627fc4fc8a0313e6167c3288747032e4a2420c94ac9a97114cacc498981ba0522433c3a110ce581a46ac5a51a961d02433d60d074a589cafd8a870f060ef46c88fc70e9a1e4c3d78fc310ce3f143958a8b1f8a3f1c3c985230ee2169c8eb83db07ee23541af875513123efc92e87012c4523561de837b1f59219e36e873d0e7613ac302869507ee189c30c8fc11f763d547df866d007e18b435b83eb10ce2352b14c5570b9d589e1d783a514fd58963bd8fd8908f1d1c0cb8846ac471154b0fc2af0d09211e1a8884723aa2014b0f5621ab4e23ac47a916523aa587e881961b8ac6170a9f3c73d0b1a15f49f383f72c3558762c6857d23ce0fb49f3961b8c3e121ab0cc59b0b85585e2cd946f8a8a51bab0ac16724c5584e3cf94a4ac230634399537b8a164deab07c3a11501485e27e921723d958361d285a12bf62a342a285c3115a22bc45888b922ca210c43e88a710c2583436e8a7f06be0ebc0cb91032b4e583c1e381f70ae21dec266811f08e5583e3a3835f075e065c1aa875f078e34cc0fb560d874a57ec1de87af14fe0ebc7e355fb8d4a57eab05c18d03e1517e176945eac130e84b03c3a51501581629b8d90ac071e7c2ea528f898e4a3ab00c79f152157fe54b8b39154157eeafd95fd874a2a2aafdc72b0e7a0e9453f83af1f8957e61519256abef0d7c1b48373144157d61b882db078d57ce2599320abe30dacaeb54718ca251c2646c3bb191957be3298651169557b61f195ea975b2eb41b18b4aab932ebc1b18b54a56b0b7432992b4a51f16741f18651251d2f0e22595c8967f2cfc3298bc2abd714fc2ce84ee976f194c5db549b833a526a95ad2b50ec157a6aea8592abcf374c6c781271925241e0cb8906abb303bc22595d88ffb0b7432983710ff9579631083faa51f152494755e38e5646526c6c8431b1957866d084a6abbf102c6cf4d8d91d63632aeec44b01de57229fbc53f27ed576e8d587d0a58f0af415d8687258d57660fb93852b914a3e27788952256451c476928eabaf194c3ac514ba2961d6aaeac7711c6e0e64341c68308b9574e25b846e9c230d7c1d7819701d63842ae8d1370b25573e964875b0ae623ac8b29102ab9b0ecc99a43ab81de112c2d085b303be0eac3b481f52b5e1ffc288889aab971cac98d55c9896e127a9fcc4c908964fe29fdc887111a4fec44d55c7883650b2ae2c79f2869483e2a7920eab871554205843eab83092c15e55bf82320b3a8aec3dd22b956f63c0856f08e94fce45f90fea72321f47299390a45f137c2a6922f0eb610149f955bb8e8a4932adcc54f29e652daa1ec40b0aaa50f470a522f8a9a1d6c47688f522560c7c277922f036156de3b083c387860dda9b9c3730a9a) (ReplayFast.packedGroup 6 0x252c54a85450b361d1c55a88ef15061cb41d183591b122a94a3788eb09723b0455c96470b6e114c36487710b2656643a081e903ce01bc29a955f005523be2cd854511de23ac47a8ec123aa591cab48ab90212352a296d4f902ee05e42964baf8d320b12296d1e72c4614b430c95908a5b154c2d384e329f20fb404b961d02e210fc296915d0172115ca8f44ef801a13bc55b47bda7ea49c2277d12d001a28bc2778dd50e5614fc3de9643251e2ebc3a395c91aa51ef639585a1152a025c29f84df0aae16cc0cb87470f7a56a4326963aac8737542779643001a2f3c3458bcf0e56199c5a586531fb64c747ec4dd5ac86003455d44efa25a28bc2ab85a12c860034b018abb0e5614fc6ea8ab507c613bc4488ec12c8f2a5491d8ac09bab155c2d080971ba956a604b875b0eae0d5c32689050a6a52aa6eac53f0e5637542d98a951582065c91d87bd121a1934ad44429880e12c421456458c361982b21c6a5225b44b4923563ba7ee23ac1f08899080a10fa896d12d001a28bc55b8abb2c764a8e54a80970e8e4a8c1b18a58945f28bc00689f6ac830b54b1fc06d04cd58f63a3836325a958d6310861f23ad58ce3968d88ac63099c16b512d945e003492389f7156e15142cd9619115a22c40d988a7225a2afc52c8d2f152944b62a288ef15061cb41d18aa514b244b46ea85150e8647d435386c9276a2ae2477c17914b22a5496593710c9a23bc55a52cd809205fa95ec88d100e07c259cc077256d28be51792cd001a4af445a94a5261e14842a787a92c621cac55f8ab50ca22ce425d8d47157158c645a854f15754af60068ab7001a58d4517800d2c624af43a38a94ac631a94517ca2f248d52b62a683650e8e52b2b09d4f90676479a966ca2f248e4b34b09930f031a00345608745156a4bb452c52cd945e491c006963115821e7c2e994a31fae2adc2be8ab509624b3455c5631801a58d40068a2f248e1d143528ab7257b15340c685b30b422aec3958d532c662ad2923c00d157928be00696352c621534b0c88b12452229c00685bd034628bc0c681ad02c22a5495e910528c62aec3928ac10b4e47b43b88523248d58c600681a32c622a92884c365166128be2cd800d13ee53bc4589229114e063451785450b66442455a8a950e8e0d9495e871519fe33ac55d80770c9a146c2a88405088958d61ba8a58a2130034b1a4a2f945e0d5c2cd8545001a27dc0c694ef1162229c91481b100ee442455d872b1a021d641f0864d088144262a28357001a27dc0c6859b29de22c491481b100ee15448848aa5152a4b8cafc8a6ea213166c00689f729de22b48b2818d03be44240f8563b9576348c55a56398cce3f74b1bc6510cae2d52517c00d145d58d62cd8a5909f627da517c357145e2ad2b18c1df13ee2a54ae3c3b5246128be2cd8a2f2b8e58b632b8a58ab8f15142cd84c50b8222c443b88a70ebe14542168a59010227da517ca2f09f62d32ad0d5a111e94a8e2ac859b0a8a5164944816107c24a8aadbc90d2b53229c3ab48cda66a2334b1355a1a3aa58aaab8c3f90911547e1f68488a42701bc90952318b3648c2a8ec0630055512629f9448a8231cac94753cd86e20d7c52a53c78a92354a9b8c549278d49be29f926ea5df14fc39592eea4df1cacad34db1a9124d624a1c1e71b61219e9e68488901b0ebc0cb926e863f4dc4015400d877a0c7c006878307661eac7e3400d863e50445749411101a068c18f88670616250c0bc8ae1001a2a7a4a1d411101a068c18f886706162a7c0068ae110ce0c7c4069411298e154c1de894314f1531e1d08aaea8232034433830b09222a8c433830b09221514b0c88af2256166ca63816102f2504454e449187421514b0c88b910c222c445388ad108645943a3835f0921531ea63831f077a547ca8e94c70a8a586445888a7063e0ef46c887430eb61cac54e551da98e0c7c1de951d2a3f0d5c6d28d90aa3b531c433830b07421514b0c88b910c222c445388ad10864594a8e874709230ebc0cb88472c42440c1aa875f078e07dc39381db00be18cc13a82f70922097aa8ec8670aa60c7c1de8a6b12873644afc8da512865312a63c3a1298e0d7c54954c78a8a586445c88611162229c456884315261d1c1d7819706aa1d7c1e3827514ad4ad6553865714ad250e19791ec901b0c7c4a18a9f077a0dfc4064943a56a281495a85452c3222b48b289430ee227cc1af83af108e440c17681d9072d4ad62a29619116222b442191651286219c18592b51546219c18585452c3222c4456916510864ad49148373255a058418f85452c3222c445383bd1b22148c3a1875b0e4a1cac54e91ed2bf229aa95ac545031a48a41b981b1255a16cc3a383af28664ad24a1d4c72c5a1514b0c88ad22ca22c4433830b07422a4ca198942a98f0e8418f8aaea8bf1fc41bb52b5aa3a547a4a1c18d24520ddc1b995150a9a16cc5498943256950a63058246a56b1d1c1d7951ea45f0e8452b4e8187422ac257ac68b15ad0c7e433830b063e068c57a87452b9a2434453922f0a7e1cac0068e80a45f155c3a286a50b9e15f42bf8a9d06be065c57c94ff14ee517c5564e818eb60dc452a4dfb95c60b745304af595ea0c7c0d1886706163a040068dfa9f5b155c45a4e8195ea1a9473bc3a1155937ee1d08a9295eb0c7c0d1886706162bd40068dfb2b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x5afc0e6817928c95afe10b8db706f2519649b85ff046617b411c873b28c936de5c28db6ad7b251c4a083b5125551b62a2946cad772a1c54c872d0e8e585a6dbc097042e36dcb5c80d9291a051aa40c5a129015ae610b8a14ad6f15143a3859b2c2e170439688b1151e294c4539646ad6b1cb4b0b4d7d94ce0eec52f8a651afa2972927c217012e493aa40c44b09661a2ca4085c4ad23084c57f4f619ec25a42a6fc1e50fea446c29b94de849f4f5c160824ead671d143a38b92ad633364106819b040616445468a7f0b36294cb58967b151d5ac62a2964711ea47542e084d7097e26ac0838a88ad5f151432885bf104e1d5a05dc1d503a2018c02180baad5b0114b55c61d04a95aa6b54907f0dca41dab54c6e90dce436a6bac55302ee35d2b53c19b257d499e07c926701b60522b52c1df032e0ed40fc553b867a54eab51c1c501315a862609592abd34a1c90753ed83ca1dc42dc95e8a22b07943b8911489ff154c27f508b8aa24fb2807c3b725b133d610d854099e733cc8028319211533ce1868311201d1cce6798cf50b2512860d98ec109410d9e1b38732ad3f1cac9b9569d8a9a0dcc3ad53f582c24fd2b4dc7a32a614d7e9af8b32ad3300d40645697867249e2abec2812af95a56033809ead273fd480582751fd95a467a78f5305163d6a7b0cf61050209f47d94f619f260a147c54f219ec23c842768f5686ab1d2c1aa568f83360834897564f83664594b27568d8b3213342e2568b8b5e16649ee537582aa05f224cc50d0932226a250c4a3094214549ba4d3b820e34ec109857b0afe12a429a8200ad13185c33256838f4a529234ac7a10d291e1eb418787121a244428d88052d0f15b40fc56838ae615ac8b081f8aa6b22b47608cd511621d140c883b1117d142e26093af115a5a1c28541f583ee07d428b85190ae215cc25292530f1950e60cd820f040d2f76009800f060a17c41334bcd823659745e684d517b93cbe7a183251e5d46de9d991b72c554f96a1c8342a75f06cc8b293ae9b2f222c28384a28a1717142d6855f0a15158e2609673115a158a587cb13161d34ee1098d3a9a6f152469b447988f24f92278c53d09e1358e09c8d969a2315646b145658dfe344202ec56500b9270611a89c0a5c70d94971551989c654d291ec54924794d2e29e934a8837064420d545786ca515aa16c4bd2a314fc629f942ca75716c49f84879896221e234ad67b0d9647243b787090d2a49729c2d3ab0f354ce622a868483e7077c76091650ed607ca862d0c521861b7c860456381de1304b4185ad0ac6157c28381f5270a4ce2285c50b25795a1e2b185c4a57b03bc95e84a096b749645ad568589a6559ab41c4c10b8a59cc4564b5b915a17124e7c9cf00fa2d6a788c31d0f013b4e76981291e215a0627484e706092d7e36c8b5eacff0d6c1e34ccb8f161454665567d855a031262fc7f1245245944588c5eacef01ecb3b567b8f424b5aa1fd1d5100a317ea77856325cd0e562a3818d07761d2ca1f8c5f0ac60e529efd3df122159e60409192acef0d840d8567581de345ab39c1b322ca03bc98fc1f703ea145c98f5671831a07dab37c5472c3157ee62f818d0a8a1d146f895faacdb0dc452847518c821d42b35c65d0cb6180ab34c35f075e0f1ab33c457018950ee272943aaccb1a64246566386e2575aa1cd439067d598626b85acacbb59744ee84d7179d597e32886f2acbb134c26889e4acb71b243d74e278472389a926c08f22612d7e0849658944f06345af484786e6289a248c84709210da61b4924ca4ff0db43a285450b3649fab2cc453095555be27185b708a61b14ab752838b6e4a0a9dbc1b322ca15cc2b793b687f30fe427e4d8588a63612946c4d300fa4a32b2bc0a10cce2322a64d4f923ce0584a6456558ef6437a23ec47d094d4536087914ca75f03bc9d7553986ea54e29d7d3af0a2e128ab29c72b0ead594636c95d188a64f82ab7d56f2ba1593e07793b6a85f114ca17564d881628ba75ecebd202609b4818523f8a56067491f564b83ae07e2b24d4830cc113be2a285970e5e13ba18fd1cf063d591e32992caac8706640b781ceac771ac455c563986ca4b8c87f47c7898e1f1c358844b080e22249cb856b0a3558b68f685030aa2461ab11c59702ce1cbc87b4b278c4246d2511cb2714220dac5114b2786da0dd45934f639ec609a47bd5621809e0612ae4d5c91f71587606e939c95fb014457e55f189a216b2ae4c3c51f354c9e27e932723d94fa63a292d90ebe15849f452d98e8a4b626f4c0811bd1250e0b78942ab530ebc1d98aa29b1b15146c6559985460b3aac8c197075e07daaa4c35f06d229fa6d8c55902ee4fb26c6c85910be3b048ea8db085df1d1c6c682ee96270ecc5894df985ba194c6fc551faaa61bda9fac725241d4f160b09490a5471ba47d8527184e60e32423c3690a8a0ebcb108315108d491e0759124a25b102c6a34dd59f8e0f047cd4d53847208dc1c94d4b955612cc5544a2f82124f12477d147116514b60b081cc89df57c49349270883313bc5179575248e14b400688ef156a1cac2cf85b3152a065c3a3962d0a7e137c3ab93f711d623d444c91d508321702477c4ef145e55d4923800d254614b60068a2f157613bc296957511de1ebc00696390cce2f3caa48b4a91df13bc29685a71716138caba800d248e) (q (ReplayFast.packedGroup 6 0x86c2ab837902f23cf40e656d9847a12a2b6bc3930732079c5f656d585463c72954c19b041e4aa2b69c6d90f315b460c4937b06ae0742b67c3e320cd5b364539448ad970414a7156c98e7a42eab63c1df24615b16299843e81b7163c2bf83f101b61222b61d007204e09a482956498c4e0e4c199919ca46b066c91a553b8c3a5922822c6272a753c760f2877107312e3e31b8671171d3af678e8fef04f63af278ec23b050e3af2726ce4d1e393c6e3a2878a9c9b39342118f1a9d1741142118e8aad83185c34e56bf8b4e0fb424356bb822e1e742c68591095e14d410456b9857629bab5bd4db27914b7e96f85c2884f130c21356b3816a038ab43ced9023a396a9a4d17b019d34163078d04a64b4c949a455df8e5626e2ac6c235046e0b4a91fc199247d548626a865120dd01560ba805498bb194c1ba8c5ca9ff18eca47d13f0ccd51ee0f18200a1d343a4876547580260c22a00c03f28020f9a797cf2f064e5632801c3252005519618a8cf2a8ab023c04a92978056473c94b53af89864ebaa27c20b243d50ae0e481b90a711d4e2a484bd10ee48a495b875316552d2635884c30eca2d2446d919983663b048cc85150f09506e2a39248a6a71e94a51534786ca491290ec20d033633c4103921d0a4602ea99ec22500194c8e0c683af0e8e59a41d295a29bf30dc46fc52c58b662224446851b100e5a1a954d2c52b1149469a38602a46b083c2ab94390176080a66ac545267a3352897c19d011e44ba0d6c19106ca06b28eed42b0f3945ae29584e90b0e0824243848d009a4f22802d167264d3cf62d19167296d28c606b80df005527a610192350411273e1ea941a934326844e7808100f627a24d0c9a1146138ee30d8400815f19bc0574db788ca10841f34da18aae17526c0c61b264535f61c283891f05352e33782a09a2718fc0384d118d32122a038c23d04ce01c429c4bc7a2d6091a5dcc43916592ede15a8b0097532ea4191832506223cf25d4cba906260c9c8024ba99e5a0c5479a4ba182423b625b5c6e316d52e763708b6a972f1c5c38f834497270044152918a848b182c1224b9184d6091240ec81d105e2e3e12f800705392d9ea948be7087d2d962c8820896c31b6459dc11729f92cde1ae947a83ef065c0fb445d842e11749524b2d8c361992595c54b24a12ca62ac915d0056023c21f4b2383c2080258ec21b2b1103fe0ce820b01fe080258dc0970ab2169c1f694f91b6210fc0b8915d01aa4d4a57dc74b29fd2bde0a7816895db09b413f90248aef0cd487a42ef8aee5314177457785de549c5c283792d7e36dc10b80970ab215dc57681cf28ca46c4a304aed842e36dcb5f952706f22e142bb82ef02ae061402794608aef03648ee8af685df549c1bc82ef08ba085c04b89891b6e5afcb5c80d9170a2bdc0b0857729462e7c5c7874706ae51622bbcb8506f20d5c10b80f9150e15dc5c7949d173d15de04b85592bbe085c3d287a3028e03ac2bb8b91171a224c5c94577ad6651645828b9717462e845ce83b5096a3602177c2172d7e549c5c296b915ee058404b89891b6e117406c8aed06ae0bbc2bb80f9028e03ac54c8afb293a2f1257dd4d70e8e516458d42ef842e528c22e809713122b4c10b96b92a4e36dcb5f8b8515ee058422e82ee95ef025c2ac8d11039e06646dd42ef86ae528c06c80f905de2ea4a3a8bc685df2a7c52582ef15c115de10b8379170a0d5c07c8afb15ee1e8458e94930b3a38ec2bb8747176d2bde57b8bb91c762ecc5e3945517e92c761d18bc695f71e8ca2794b31c752bb62ac8097042e0de41ab8a6315fe17540a38d9f0afe1e943d180eb1b4233c40b08afb15da2cac596889316512bee5b28b6111262d9a576caed15f62d12576caed15f6535c59b4afb967638ea57bcb0d163a2c7c591874b1c75285624d82c48f7b05540f545778a7e1ef43a38b8f07462ea222ec217012e5afc5c2845d033a06646dd814889df165c2cc8ad088bb085c22e80d91429126e9aa91de88bb085c6db809713125adc22e8b2708811176b5b948f0bce179410b8097131215646db95df039e05844828379030a006c01084e902aa4afc133845d09364aa43838441059646c415e449b86ae262457d85770f062ed457b849b14fe29542778a9c976b132ca90449b89362b446898a8689370eec0cb87450a8a1e0c2cc8569176a22b43298ec11a7e297c6be849b0f1515de57d85bd0b525aec2dc85930ee215dca278a8a8aef352c2bb4afb86ae2a3c5508ad528ea2b8a57bcaed119246c42204aed96762bec57b8e3b15d95ade10b890506f2025c2ac81cf291e26246db95df02c2187432e86172a0e5ada5dad46d2d6651b46898bb4ad77299c57284ef15215ade1ab8d4b2d6d548625f8ace9a97352c1d19520ad6f5adc53f8d131539523e10b80970ab2073c6db8989291e5aec206843ead77085c482837904aa5aec15e80970ab2073c6db8989291e0f4404b8b6308815aee10b890506f2025c4c48559039e36dca4796b904aa577c0b08357056e5b04220864d07a21e84a83854529661d7c47a91d52d76352ca2c83a315155aee2a285692d755b0610b8097131215640e78db7291e198422056bf9b6e085c04b89890ab217b400a8027236a5afc1bc9465030a073aa32c0970ab25192b5fc0970ab244bca32c535087d36de10b80971b6e) (ReplayFast.packedGroup 6 0x15141ed801700520f74012801f0ed24afc3cb88850a4a25bc1db843d0c9a4b623cbc21107b60f7c1ee87a1295252bc3cb843f087a04e4326848928da12cc4ab4e259c4a25bcab488ad22ca0e0cb3d859129765d3c49596bd25cd389625c8545002e00a4012801f0ed651f41db888482275d7c4ad8e63170a43442a289550972044c4b787450b363894b53892a82272e144aa8545042e005c0148025003e22143a3811303365c24103837907465ac2089c0170052009400f8885070617cc49596bd022603ac36596308227065c20385af2d4a4b1440081132ae543464b889689cc725c44b4838312b6245c73196bd2e9e1514906892a9cc7256c48b84c12ebe08344b98cf10afe2e2c4b1896f0e56165c3a2946f19670d5c1e549738f424e524b8d75f0f4a25c410d968326a6255cbaf8cb321aa25524b8d75f0f4a256c2fe85eb23a625c410e94a3294a54c42ea87390a4a255c73192bf12e5398e4aa83db09621cac1f190d092e32494bad8017003e026c07091d32ebe1e944b88e632a8f08544954e63802e007c04d83db00520094a988955164a245c1f1807d1cc525c64b88993123e0854aa351d3aebe256cbb7821d2eb603844928957031a077c4aa91d3122d5dbebaf87a507a25d7abb6c5232b6926663958998aed71e94ac4576985c20f1abb3c2e106be0f1abadc3db002e0f7400f85552eb55d96b238930aec7082c482c19b120952b60c894aca1ab0f6c2fe85eb12c61ce486a576184265292070c3db002e0f7c01280e0aebf0e844a74d1181ba3442baec5a717155d6e04c843eaeb31a64b5f575784261a92baac5bd044503862d2848709121a6407057539afa3e7aba8c4b91239400e45692e899e733cc801831d19e54f7e9ef92d2ae9f077c49555af831a56baba6c9572aea245a214d14708515d2e2a984fca87716ec0f2943aae93168c5c5571b8e4a4b962a9971a8b0716242c185388d7b150c97246bb8d76177435e538186da4e029c9c18d2725444634b9110ae8f187c301574590ae20ba079c66d01e51f763ea87dd01960004078574382f253e2ba0c5a30aaa4b8ab29c53d0ca2594ab9fc0c705815cf608f8e3ea9731c5ca5c873890e7101c1f1844b085221cc24f527582f249d29a8c1910e964d4270cce19113553762a394dcae7708b431b88c0ae73195c96c56cb8d321c22978c84506a90ac610885bb020a5b2ca5d92bf25e2162c0f185250a6e01c42f7864505620b52978c211020a5b2ca5d82cf05ae078c97857318ca65cc2b9bc237046a0414167573584fa4092b99c74706c651b2b98c4bf28d95cbeb238a50ae5b084cb6553f38ca24b6269fc3b103222cac69f87f09be71d1c1d781971be62be49f9529385c20ec46659292a6df0d940c88747076237b49b74b198e8e0d7c1709245163259a2a88c44508820fc48ae536b880e12ec358951126d54cfe08b933eae570b2c253572984d6415ab93c3751d5d5c962a692ad27ea1d6ab91c1a914a15c860b08a26ae3f163c243560583ca58144f45223a4460d42b8ec74706a11e563cf8794ae3705e428057199162229c9b88a50ac731f8c528542d9a5e29429cbc18d2c714bfe0cb942306a9332e76081b30d62130c66552a5abea29425a4cb4914e24c3c97f9353254a1a845398a7b285a26a297fcb4925fe29bcb81921f1471200e3b28745096a112c9c586b110064e5a952d30f25495c0e1d08a6cab63066cacfc1050401200ead8890a83eb1ac440180ef03e92d265a48a70a6df567c1e352ff801a29ba88ad11504094bae08b94e2969315542e78b490dba4c3c350857b14e61a2c97589a91fa212d494d8a7496932d245378a7b29461e7c35289ef14fa0dcc2a68a7725fe4b261d88a6a969329c4964930f14e62d2453d52c9877a1e94b814b49ae3227bc3458cd914fa1d942d0854d0e8a2bfc2d18a7714d61cac1b292c891074e2c22586b111062d24487811f26dd5c6651c89ef29461a943d18a7714fa1cac3b2936714d550b6267868b1fa115b6a16851b0ada5012b8bc56d0a355c5644c88912bd94e4e2a5807d2725022629e83e30962101c04445778e3615dab89d71320aa40a41349008ae275c4c7fc82711fdd5c4e135827d20415c467478e7f04d239d29c4c04327115c3e05990f0ae1b085c4d4570ba0560a0480f5709842e49da43cc3e310f15c1e7a582811ee55c1613f8f4aae07528c92a85a30a812cde59b8a68ae03151cb3bc1912ced55be2d3956ea72b59ec8e48591272906d60e181b50a711e5e10382050a6e16443cb535f8c324d7a934c5f10cc934de69b92692bd95bfe2669402adfb08646d04b3782ce29da3efd22b166d03ce3708637092e03cc35c88570fbd020e0d18082adf70e0c18456f98aa6475a8b9c03d22e559fe0a78c0c93cf119c09589e6ab470b6cb3f559fab3e568ab7bc2190831567e0c8959ea8834f2447853ada2da140298fc179241d4b8e0c892e29007201c4898803111603bc9d648878aaa51049f047ff910e1ffc98f56f584525b7411256f3a66e14e2b78c407097a128ab77c53f25ff1cac3a292feaddb363c6c5834b1a715bae6d196e98ef636aab73c2a329a604ec16a56e584461062b71c2112d95595610883caa6d35954871438f871e4da2a61c59104094e16a61938482f705ec84556e18032038ab6fc18924415b760cd9362adb7))) (q (ReplayFast.packedGroup 6 0x44c4b488bf12521c94395896323ce24844aa4929822625a445f962b1162229ca4f89249243249448dc59b09f624c245fc335022625a42cd895b002e00a4012801f2eba2c9439584a3170a255425c9527110b0d5ca3787471281128e00f802512d24e5407081ed12b6046448b850b0d4e478449a411388be0cd49ca80e112b61694962896b0226086cba69575261e435c07784a282270cd4962896b01c2256c2fc85f3124a38942a6818d0f461b6c6238112866b253c19a80e112d222fc4b787452b9a24344428371126122fe0709395066a25a449a89410e8e0d7c4428801220607647314885914e48a4a2489632e925c94492433581c2005c0148025003e253c2488884834b155c10f4113aaca16bcaac896b12de25543588745080e2464710851a81c34e5419a892112b6044c49581a501c2246c29288bf19b224a44bf44a392de255435884a292ff25ac49280170052009400f88850a9a005c0148025003e0d944b78b250d6225d639587f292530f6c6409351295d22fe45f894e924324ac0d280e10226246c45f894f123b1e941e848bf923a044c0d280e1031222fa48fcb070676320248ec11312560694070891b0a6e079488a491b8a6e062448d88bf0ee21fd42e4943a917f24944b780170052009400f88850e8a0e941d88cfb117e2432070c92b01c21dc49109363287617244ca911a81c324ac0709221123708544a740e1925616ecab5854f0aaa246c10985cb0bfa17ac39c895b12de24744aa84bb01c1247687190c90e560ec44c640e1923a12f407044a3880e4db4487888b09464f44b7884bb01c3247c07089209237488449541a5925616ec0cd81a5066a155cab54335866a25a20d2c92b272a0cd43db81a5130d2466444890d26d50cd6495811313260cd465789468ab70d5c970433582260cd44a3439d8e8e064444c4335866a551c108855b073a005c00f809b0be617ac494898b079a099c3328919298a260419588c88ab7551c4ad8335042225d41ce891b0ab624a24bac4c12ea1156e1e48017005205fc39283430b7a156c2a285bb0b5a22b476089750ec61dc4ab58999072207fc3a292330f0925d600b83c9005205fc0f285eb2242462c6024929873a52a248dc39d131652a21ced5470422079419a839d1235249e8eb833d09f90e761ed80170bf200942f9801f0546398c92b8393073a249c15e82bb01c61a6436d826723410e761ed80170bfa00a4ac2830502fa0e742be8502923724a44c289831186246a493c3310666140a48cc017003e026c2f985eb0cca462c464897512fe249c4618918aa8f0f6c91085252a8e52bc9a8850123ae49cc19683caaa8f5b8c19a8017003e026c2f985eb2a8e0f2c13386651302232419594c5231526064c089752866249aaa3c37d07950cd69ca81e52976249419a87250a8a256c1ed80170052009400f95470aa2479c8eb85952ac2170445888a72452450c4425561898212cc48f5547866a256caa384c12bbd551e49280170052009400f8b25122e165c4a0940312610cd69ca83db29521544a578335125257e48eb94c52bf215dc27e535187b600a49a884fd2a070cec1e55351a4e648241e543358aa207942a283db002e00a4012801f2a8e0cd4a8184fc866b058419a83970ee225049a8896eaa8f15442a283db002e00a4012801f23ae540e2ca85c31162229c8828884a95f0f6c00b802902fa561428054a9924a258c88088b1114e527e8828940932724ac4c993958226251a4c9c94f132625bc9ca88ad2c554e5676080170052009400f8cfb110949be2cd87450a8a170c4e588b1077e5b324c9c771287616542a283db0b8622b445881b3114e48a49378993129e25048a196332b4e2494b8d8938a4df1dc4a1d85950a8a170c45888a7002e00a4012801f129e25049378b24a28744148a181ac93271dc4a1d85a703ca148c292855123ea082435380eb13254c5e29b89e8932b0b2c78e499392b62654a6584a3080e264a962c5a5112e03826d0c55507b6005c1ee801f26a610fc10e821b01311e5e63587971b41489e10e94a2923b12dc258891c83eb130c0fa520d86ba4a4a739c28b050a39ca801c54327a206cc80145098b32112cab091990f0a22b428485c0a3a75bd4a7150d58d0e534a604c59918114346358874b0f093f9632a92b69cc71dc42dc83df09ca57e42c94da187b60f7c2d2848897130de4a9349718f4a3682449c2ed06a506963b895f92875044e4ad8113034a15144b584bf0b36170445888a7002e00a4012801f2eca22120d2c969022625ac089975f0706256c00b8029004a007c0d28893124a2c943b4897119b21e8cb4d974f1256389410e8957122e1684ad749718b46153c2da84e5005200945c481eb042a173a449d74912c506964b8892509d617f42f587390e561da400b802912e205fc29f81132ebe256c2fc85f31126398c3d186db12de1ac4a8181a5262e551c7f24e638bf217ac71289570d3a489a449c72b11263d243d1896e9c4b4c34ab289552ab212ec86d497189d617f42f5975f0e72044c39589710e56086c4ad85f90be61b6c4b786b11fc925c610d949e8f2f037434f411392e225a42cd81132ebe256c3cb8917124a130400b801f013224c403d81508f2f005c0148025003e1e5c3a388848f2f24941c18e2512aa24c41ba87972e9e24acb5e92308f2f) (q (ReplayFast.packedGroup 6 0x35dc097803104fe1cfc40887cb09c618e40439215046a005469a805b010a105c2108e3b1ae5021e6078d77025e00c413f873f101620cc40887cb10da021c122823b09c6149c28e8d7f057e36dc3778d7305d6186c0269183077a10046cf81a301ba08a466f4087981e3594018827f0e7e204c4528811111e1f2c3ea8809236616f45fb858709ba138c2bc851d1aee173409780871af6063c20b84211ae6186c71d83fb009a117c2468c4d0e0247dc065862b0c7e001c12f8d34831f04bc018827f0e7e202c41988110f9647840428c8b00b634d431f82cd16c6360c6bf86e105cd021e097827f0062182c378842523c2196426c8085010e136c31686310c5e1534225818f0a362224252473fa1e608fc309860b0616361c39f8d7aa51b18e490a52898c3610fa818c4ed08d62dfa39fc4e709c61cfa622c1c519bd09166b2824517f635ea122c2452a6e34d2122ca5104fe31cc60740a5848a34d46b283c504fa0294622880b106640c4171521589ce139430b941ca3a30aec2a050319aca47448188c8aa3a3049c6bb50318c7e35941e2823509ce139417290310c2e180c3398d830dd235da818cd65078a0b946bf86e3232d31166b2827d063208fc1208c450c1e35fa052cd6504fa0f1418c8d7b0c1609044058833014a47446bf40a5988a029466f4c4589c600fc01b8d73109e3132052c2451a6a485460780671aca09f418c8d7b0c16090440887d5046a139427184e9188a011c593884f005635dc22f8c4d014a04b40654c45a42a303c6b28d7b047635cc62282bb17f531160209031196a3114929c41f1aed31166b2827d0632182c120881110da091469a823509ce13946228e631b06361c322941ea42b35ec6b2827d0476138c52892150576108c4278d72a4670104293851d087a027a90ac031063209f411f88110f96091469a8c4523c2360c1668c8aa3c301640918084a32f0b346c1430f861e35ea8c1c4e3009a38ec20b8d77025e021a8b9c13f19bd44560de8cde9723361c2ebc77b1afd0c3e3aa8d86848b09ac271830f048a205c40585d70c2a183c6b98d7f109e562c62645d7848a205c405830f172200b4018803b181e32d4130d03119bd09161878d6f069a09ac271911522ea2024122931504c235ec2eb8b91007e00c46b9956d181d091613584e30002016c5c88245181e18546bd956d1ae50c3e185830f2d0235a288acd6f069a09ac2c5858909ce13a418c8399061235a48c183850bbe0bd2889c04109ca13a4059951ca063138c27481bd02fd40ae66081a7183d147e28e851ea047461c82291d6a04311ac6fe4aef86e20d7c5774f3588d2380277ac3e31509279e21089e69de33bcc77a84651de133cea328cf28e7f186439f4f2f9e5e0c6c18c831d1e693fc620b93fe871b19c41c64fef8ce202ac1c6c38d232e0a727f5c15702fd3f860f294189d87166c2a28ec326d9341639595ec8a2700dc68244998a26126234ac21101f10f661ec86949f9715149f44f7b8a964a326d0c59f1b41262e01f898a835b15340d64f3d83da5d52044c59d01113ce62cc96fe9d07153c79e4db78c1a36da1f5c61507d5287615a8a1c862f0c5cb3f4e638c2245ca63dc0452d29305663d80e096f30114b4b468385723052061c0c30d050f665bc80e080bb0f6402e4e37832248523e3c5b10f8d38962bd95d49c4316bcacd4e07896e381a6d0c53f251132362a693a895f7065c57d4c4783d238da5d7c0dd175d2ff62a195f0944757dc5114b858b4656e24ccc3b319190fae01f83ea93271e1492996f0931b3e6c7dc82711ef5262e30a8f390455261e2ab87ae930b0134427848329ea4ffa4c1c27304e25c421fcc5a707f11b4e3699086930326044c18ff904ea404a4c1c26f04d241ba4c0d03120420a047f7497f92fe2604889828b05123a0a4c0c97f1cfe407c146902a92ff25fc4c0827304ea3a9a4c0c97f1d1e09ec82b497f84e209e413b8e9492b725fc4ad969304e209e47fd497f92fe5c2c13e8285204525fe7f68feb05163fc24adc26904de5ca24a7cfd108d63f2249cc60f2b0124a67f38fd70dc23f8a490c5e925ed246e338838905352216910853723e91e5e36c96ba8ea71b6408b93852d761e3c8ee473b8db2066c08b96bb0412128e2999330866b08642ab9602822717e42f5879681c30f6c251896901c21c943958c8112c5038619a891b12aa044c251896912ae0f6c00b85fd005200942f5801f01c2087439d8c811f960f8c592473b8e721ceca818b0681c30cd4089895712b6246c4aa84b1080e03842518969110a24940c6854d03da16bc00b8025003e046448b809b01de01f4480875317fa146a48dc335094625a46d08c46910b255c00b85f90bfa00a401285eb003e086cba489210e722c944a08747032e14b44aa8da112d61a747f0452d8a7e137c2d784072e29128e2a2895b066a044c4ab92e9115a06cc25985a101c2246c4928921110a128c4aa93f92a4e245a251c3350226255c2d0891b124a256c2598921110a151497488af225616f49ca80170052009400f8929164a128ca428217012e14b2494cb8b0afa15fc890893492430f6c392872d0e5624e49728962923715144ad811312ae4ba445888a70966168407083db002e00a41ee8025003e063448d895512620dd487c8077087e11042a88b250c9a22fe39587588227) (ReplayFast.packedGroup 6 0xf54055830b0c3a08bc27384e509c613a405280c5183632fc6ef8129009e0cc4338838b231636cc41483890e2220f43e488bd05ee18ac00491110cc6105c041817e818b021c0188233251a029405580c5031e04a4113833119a20f1450b4227810e08cc9468031014a03140c781290156162c2c4839b078a187411984e709ca285c6e1838919c219ac301863f1ab20d2c597418f806202ac1858c3117fe0e2c1988829182e20f43888227183d0316119861d09ce1394144827117fe302c027863f23b6462a052c4ed0a3a14ac0b081d301560c2c27191cd13fe40ac60d8ddf02520e2c8c49698810f00c4055830b04660114043928d014a03140c7846705d713b401c803101560bac4378e63082e0c3cb4c87cd10760e2c709430f82362c5c04e42eb81561f5c3f7882f23e605b41c58cfd194a09860d184a4831f00e4055818e818b00e4062818fa6921eca062c4671b390296043861107aa029423380c5031e0cc4663418f806202ac639838b105e19c40c787111b79063eb9d8d4c818b08cc9468e12814b08cc043928d008a18441f08031018e161c2bc80c509120292062c0390156334465c8671053a20a441691790faa0f9c06584170236047c04e806318f902961198087251a184401c80310156162c2c48331073602941c48dc30ce20a74414882d22f21f541f380cb082e046c05081bd19cd0296271872b1789021e01880870ef6031c2bc83e10b0e123c018858b0b1233346ed8331073631cc6e08d5507120d2c0528ba6810f15e406383e10b0e123c27184ed010e2b44052c4671c1d021e27680ab11ae219441d8c6680b70114b5140318062342c0c7805b010e0cf405240878062342c0c780c50666361c02d8031010e342a122c349070a464446240c5818a063c27384e327c9031602d818f0062342c19c80a59b0e021e34185d680b7063c6b280311a16162c2c4858709c615e404380c500b60cac19c8cb51ad20e6c6c380a51ae64efcab6916d1af635dc24686f10d321cac57140a589c613b40528aac818b021c6b28d6b018a09141388c731a69091604384e3018a55b46b9818f0062342c2c5858904c232d453084ed048a361a130c0311a16021c0228260818b35946b58d7b0516063c0188d0b0b1616240628245866635a41cd84dc818b0c3c6b54087989a303c6b28129018a0ef40c780311a160914160862f1ad61f2c19e8d87010e359414480311a16092c17547cb981e35946b582890a56147465a81d3034e27b2175cd650062342c1198cf705d6360c69a91c124e118be0188d0b031e359462680c5048a092c1608129077a08cc3178d7b19ee0bac6c18d350e7f49c413991c08c5f00c4685818f0b12162c195839b1ad2359414684dd814a295a175c4e709ca0baa122cd650062342c528828d04e635ec69a861d0c7e2e1c8c540c59aca063c0188d0b018a092453783c11add031627184e9048a05fc06244db84e20d2c59844a5827a4cba062c2451aca00c468582330b16161c27284e9196a12946b583c513ee069c52c8c0f19be09c469a80670056026409e80c4894b32d42c58579031e35940188d0b0b12161c271832b06720e6c6c384d91ae64efc252956d1af635dc246916d0de21a647408abe894b138c0188d0b196a162c626818f065635a42c4839b0672361c26c8d73277e117c388814f006a35941858c0f025203443e8883d094913662768aad06270e8455d4245989a063c18580311a16068c1228cb5006a0c4c19583391ad2361c0a78af70e221fa48ba84a5814a0bda189cd65031e00c4685823309ce13946b583c514de0b041258a59051609c46bd8d3505d718fc8ed4245a22a00c4685818f1aca0cdc6b583c5181e0a2452c418f8b12162c1cc84e90062342c271962109ce13a41838d691ade0e1465a83131501060e293851d088902961c28d6e810f1d546bd405b808a138c27483370382060a018c031010e32d2018ccdf014a35ac01881c5031e322c01d805b1af6091411d8d6505760a04020813f0e7e20248d989d3185e34d20c7c05b006209140528d6b0476018c0c78cdf038a48cc15d418f8062063c6c3803b09c6011c9e9841700b635ec3058d6505021cfc40984a5114a34d46209196831f00c40c782eb027a337a194c047164d0bae0c7803b00b635ec3058329048e204443682eb1ae6494c73142eb806209142c5858709ca13a402384a51a6a08d40338dbb2651063e01d805b1af6182c1948247101246cc1758d7309b2063c69a44a580b635ec319826f0062011c40988a5101246cc122823b09c6359459a8c8b09b6100420b84a50de235da26dc5ed0c42444c15f418f80b635ec319826f031e2cd4645418f8062011c0c744d98062011c0528d6b00ce311404c44a58c1609bc319865885d700ec02d8d7b0c160ca4123881110da203c3f6803109da398c20b82ea80b7021c02d8cb485d702840d1816c810f00c4021826080b735dc043805b0062138cab68d73048a08ec2738d6505760bac6458127137213b439c8d8685d700c40208087031f02946b58c45265d021e043823b05760912043d1730061021620b80a080b7185c30c8b9080633594607803104fe1cfc40588331aee04bc02d8d830dd20b9a02dcc0f1aee00c413f873f1026229440887cb00b635ec30586f1084a19648f0863319160b3469a405b981e)))) (q (q (ReplayFast.packedGroup 6 0x308a041c5e5000200c411b84e509d20312004c001006208dc18584e509d2002404185e50c7e33241468bff018b0114033875d2315020e18580010062002402d823709ce13940628bff05120a3465f8cc90672187466986030cf2020a062c237018e162c2c4858709ca13a4294852b0af20114033802b058e0ab41528b930f3a0824660916d0c460bac2478b7b16060ee45c14009846e139c27284e3001232b4140827f19922ffc163863f2ada31f466180a7023e185412388110faa032c1758679255d016e00080310596016a043c2690189016e0008031045e0d3411f808700120004018830b014e047c8f987d122d2016c1648d070a26355202dc237251a016c11386451a0e0a046a8405b8616016c171434d845e021c004800100620c2c11f91f30fa245a4ac582e38592341a11fc2c9190d08be0438009000200c433f823706160b8c134823f10221f548f9834d251a08bc650877b19510d360438009000200c411b867f05c609a4185823f10221f548f980c709ce138c64e8bfb058a2984395926519510b8e64191f30fa246ac1718d21069309d44e942e3a51a08bc692877b1a59098e3ea8840810f021c1958001006208dc33f834906160b2c16482e31a8a32c469e8c87078200d41c2826323e50b8e2c4858b072e0b8c2eb834d197a0ad41c2834f16ed0b8e64b8def05c609d4aed89d28baf175c6488385069e2a4a2ebc3c1006a47cc3e987d510a620dc1d391c5070a09d46df4087810e3724000803109c60f042eb82cb14de324c1e5811f2e1a15022ebc2370cfe0d246eb84e709ca0ad41258ddb0c061bb43228d4104ea1b04532434989ce139431c861d0c05021e00080310592021c00080310cfe08dc27384e50692180c125861d0c0e29421a4c3490c72181c5288001054600c21a6cc7d1992175c6664349800200c416586390c56021c303800100622944124834914a208dc27284e9069a0a948e5434989ce13a41848d3d1a8a0d241c28b2e8c0f09c41458d50869b097c40b87cf069a0b8e6608c89192d021e1ab8001006219fc11b80c709d20b8c1a382c5045e089c322895b1ada0c2c1c18607010e341c68a834d869a2952303c80f10a60f141d345d7823e1bb469942eb999a11ac66142e386ae0004018867f046e0d1c16480b1045f139c27294268163256c52840838ef6333202dd429048e184c7114009806e00d46564001801208e402d80ab018e161c27384e50af2020c663812d016219cc9468cc90de208bc22f84890c42180c3158645196209d417391b9106a000450c422f801208e402d808301624a346638297018e138c293851d045e119c6618b272bca011c222422f998e08e49468cc90de2138c293851d045e0aec19593bf197e330c21e828b083e2d62117cb810dfa335a058ccc7018e15e405582970b0e0b04666848d0cde11a43778cd717021bfc66486070d1e231c41d822f1a95020e0638579052e0b8c1608587091a29cc004830b09c602c4175832b06664efc26e8e0b1c2e020c6fe44dd88ce3cd2175c0350156138c175812d08ce11a4b4c8d251c0238743e8956d22d230b413f823e85d7138c7058e0f1a3a144c23581291bfa55b461240b18616031c2bc829705c60b042c3848d14e6002405882eb09ba0cbc2eb8e0f0bbf1dec70b45d7806a02ac09684692d3234943e89169285113766ed84691ba50bae1458a508163193453984e314ee149c28e832b06664efc21e80b114e21d541f18e0485c70c2c17191cd1bd50b8e004805b015600d409680c90faa20dc3e89169018e0c2c8e682e305d61bc453d86fd285234c419583331bca1d5471c42eb84724a346f742e384724a34339829709ce139415d824b0656180c32282eb1bae35441e2827105c50bae37882e704ea0a2c6a0400980120c2c8e68db4816337842768dcc80b7002402d83c5078202c46da83c11bea00d41e083c501560a5c18584e3071620a441691690faa5a64067812d02520b6c22f958b1a2a0cac19993bf183637846e6804505d502c600480ab061632f46688cbf07160cac1978829195a334c8b480b0861f184c123405b80120c2c02d838311f1016e18591cd00b636d2117c3871981016e27384e90611002627384e305da4f941c4858b018e162414b82ed073608bc27384e509c6002465882351956016c322830f0bae0de42a084dd0575175e27384e514de5ae426ec24b283a0b02187c3890b16162414b82ed073608bc26e405b8712162c2c4829705da0e6c117805b18fa047c055800919620a6441d883119a21374187405b8712162c2c4829705da0e6c11780ab001232c414c8cab107620c403682cd19a2016c26ec3c11981016e14b80c709c60c3c08d812917fe016c0e291d0861f0ba437386e3199233346008cd6845f0c2c1178a5684c721541d3422f81560a6447c882d05b618d2004c5890b160a5c176839b071202ac1858299105a1f5400488f92d320b6c52b400986160e240558299105220f48d58009069e3302004c2f305ea00242ef8262844f139c272941e831f1fac57b40c584ea3482052c317231e20ac14c4087806e09f411f4083810e0f84063861d0b0e138c2bc8083091e0294616846b2e7e462c5bf804f09da2ffa052c0c70582031c2bc83e10b0e123c271918b14a2013c1448cbf2062376a041c233251a00c404386110072) (q (ReplayFast.packedGroup 6 0x17a412a4ba7aea635f41c38f7e97271cb426b9616972333c42bf8512970f0de40504b83833a49325c0cb8105060a247fd4b81a0ae09fc8054b7f8f52174a5bdca3714ae298c8db8a5496ef085c0cd94db0e26499a3c6c4a709521a9c075964b0f192d661d8947e966b074c0e6819b04492cc69bf929f0de52cbe10e86a4963b48a471b816103592c0e37086e91f292c060c08feb068114563a185152659286e94394f894330ccc93c4a178c1a00e41f3494f929e049c0978e46929f396c0928f0291f33e4473281291dc1235e46b915b1421235e8ad9108919f28042658a0291970bf439148bb8c3a1982447c94f1dc121be07092610db5218e10890d890ab1cdc8f648178eda1dbc8de94f090273cbca6a8cf28fc34a2433347d3846a08dc16847c9801e4e1a335c699184d13763b8866b09ba2a0455787710f6b2a4c31ac5450e5a56846c444dd874619ac54684dd2c5622b48b293b314fd13762c884dd0c6a33c41d18a3a8c6b18d41d189f08cd713743d1857d163a18d44f88771074627d226ec4dd0cd62a0a3aec4d12cf118d63b8875d150213745418635151a336451d81df0f4615340d1837d14fe0d941da87b515161cacb6447b58eda15f49e2834e8ebb18d43b8875d0f6a33643e447cb8f42529a3dac6350ee21ed43e4c3a3155d1ed63b887b507462ab451f836d2c211ed63ae87b38f4644d23aec4dd0cd71dc4331c3a3154918d626e87710c6a2a941d18a828c6b19ac3b88a810c6a166c2be8a7f03220d943828a3b0cc60844b1589ab11621134971855115091c160ef95c68cc719ac53f83650e8e06440d186350eda16442be866304061c94292921702c249ea335c72d0c6a166c3b687710afa0e8c87b8161242e154455392fb14ad198e2c8857d0406536c29295088c6b18d454586630e56151cb158d0111620f8445392290eb24dec32681b100ee108c2208a848cc70dd452946358ee20e8cb118aac82cf0db40b3872f1e8518beb1a86130e0918ae3d18b1c8c27186c30c91d68baf004c04e4513841e562226ec7712c1113663958a8a891f19b435b434f8a9e485a1a6ca37041e298a130c553242d091e0cd820f040508c61d88815278108be1d28a68845b13748108e0e8197183c5e3868e80b7183cabf88628013002437186ef1c25002671486e91c1d000600080310012016c06585e509ce13a406283450612089e1518a508197000401880c70012016c1188a50818b139c2718738810f333471684ed1c01020e1b9835f1435016e063805b047e020c26e8dfd018e08fc26e846b1c1d020e063857900b6161c11f848f0012297202dc00100620ad4528800980b6000401884e30a4e14a4004822f04e6020c0438227056a192c5808c3917fe1c0499280c51869021e0008031010608bc043826904e6301c271956d0cf2031c2c3857909125b043808d30810708bc1398269018e161c27185790106021c6038d252ada123c68c846b058a29ca041c22f04ea09cc138805b000200c411b80c709ca13a40658cbf1bbe376c60d8dd7006a0114580823f1b9a183404188cf054a1f5401591f300c6324a065c22f04ea09cc02d800100620cac19c80cb045a30b4122c77b186908b606385790b0e08fc24784e3008a2c041168ccd1c5a38042768ad109ba383a116c22d048a33446618cbd19a618dc33683d50c1a020c38888ba848b08dc27284e9006a1dec71a8e050c1a020c46782a50faa00ac8f98063195108be12280c70b0e138c2bc8247045e00241238d55048a32c401a805b1ab2031c18585870af23524247860d08d6020c46588cf22f21fac3ea87b31aba0ccc8f980d114e634f4643812904922bdc605826119b5091e122800900b6000401885270a52089c3258d610e022872122c00909c6341c140827f1aa2302cab68d49048a119c6a642458616341c65880350c2a091c408886d09c60f9c3d9841726be3572041c6e30cda11ac34740098106002402d800100620c2c12285e50c7e0d3401a85890a520b1c3ce834f1a5234846418d150dce047c8f983c123750d3e29582c70b16082427384e9050232746f791f305c61f444e09169008e091c30a8dfe869b0d34140827f18510d36603828d1a410916041858b018e016c00080310b1214a429582c70f3a08241338067048a0b8c118c4e709d20a8c118955485c729ac53e83bb1471091668a827f183d08c611b84e709ca0a9cba382c4810700040188083001208dc185823105c60ccc19c862717260d3460b8c1b078a091460f42e3844e08dc27384e505c6180c5c9834d186a0a9c062434d89ca13a402287e085c715e4063858709c618a4125848f14ee29ccab184ed05c50bae3bd8e228463089c11b84e709ca0a24146823105d6180c30e80ca846300d40638333067236cc118814f058e08fc649834d1b990bae01a80c705d6378419582c7047e37146548e050462053c1a6c0a700b247cc1ea87b485d7031c163823f05d61dec6ed42eb825201dc06384e305c613b44dc8a770ef605041558e3107921362171c77b1c0108fe2c384e30af208be24693be844f08dc27384e50cf2188c30140838012000401884e30c7e020c144828d1bae0ce471180cb056a45b453b84ed1bfd032e711877b1c39020e31f8009000200c40418c290516306c19c8c35018a0ad43bd8c2c818b138c8b68a7709da) (ReplayFast.packedGroup 6 0x2e1c4d094711d8d284e07e802f14131e8c1e6402f88be00bc57040fd81fa2b9234ac3b52766090e58e880081fb1a5436e845f005e28cc07e930f14120d5c585876b1456284c121900e96172a74563865118ad282622f802f0d2a28cc36e83cb01fb2c7c10a8a0901fa0f249868b871342199c7638eb9077219a2504ca0915f228aa07ec8e9161603f41db8c00946728cc5d98c570ca62dba189c9ff14920c4c0c681df2c952c7e10e821114662fd44748b1e962327fc582c8e9149128964ff8a49158e4e4c56c46958746117c0178b9f171a2e8c51292d30e960edc4868911114e20145888b05042a4c3c9a38b9a8627443457240fd96422c2a017cad1005e0c4c5718a9d0d2a03f455d83a906be2ff44dc8491258229225fec5451a1503f634a831315c62a7405d8a490a8a218c4dc821712be258c2cd83a3151634642df85c1158e12fc2ac8097249e2b64b21817501fa4492431d4252cc102ee4af89630336083467882070b361d1c1d18a8b06f202ec2ac8ac709a21944a36836314c11a564ff86951af62a7234aca9d06262b8c34a8abb0752218c45c886125622982431c54721f62ff42d68d1d13711a5654e831315c6257c4b1859b06ca1d1c6bf89b90d2a2584a3684d1097e2b1c56c80db10c535fe2cd84d71afb500c5304d1d897e34745634b77937257d45304313862635f43b4859b12be258c1c18a9d1afe29242a2874707462a2c1bc8b771b071e8490e4b7786f208340cd8ae50b0251f45bb89b90982134c56c8ac727fa1564b47912f03a2010c0b78b2496ef257c4b18b769aff46dc54e4d7d93fe257c1ec8a9d0e8e0e0c5728581283535ee3828a489aef15f42c684889ae71a64688956d0e1935ae3a295389a2b0644695402f95a200bc5568a9d0a8a35cc55d8d771372124452481e50336082408b8ad90982564c45888a71ad634545714d6b9ae62aec2488a49033607941048635151629dc4a18d6a9aef513c2488a489ae732bc524946315ca50dc571859b1a5135be260874b0762332ca6086b1115a243c6cb966081ab035422b81e901f659f26b5c11701c235ac6a993c89ad71a646b4c0df2251359641395a69ac334448d88bae9ab31a9c8d04d4b895e0382698d185175d34863d383cc98bf180c34d95c092c3194c530495d9a561464a9c47b18d260a9c160402f9a4227fc6988aad005e2a720edc0dd29a500be2a385bd005e2aecb0c88ad1d8233ecb028ae480b30354961402f8322151c185895d12c22aec524961906ba0ebc62f88ad255a06c49189165005e076c0ee959102d601643d84d31955a34c454e4d4585464d8c16a82cf0342314a69ac0dd13ae281ca694d3193fe151c2cd9619116248a46968a4903ca52ec4dc970114c134b61ca8ae5286e2b8c694cd2f14c1349608b82d49a432a2c31a8a9c9a3b490c56c4d199162229c68ad64714c1342eb3091772ed1341e91085370fe933f610992d10afe1754292959e99cf49542be92d699c31b34443490786be241a40acebf06ba205266fd0db26ba437a661ccd11985335e16282bb2c6a4d92668d187124d33363b2874b032e0eec75d890b121a394c42287811e22534247ec6b10eca1684345844b233221ec47e95aa998f152c0408fe49987548c81192792c5933062ab820f0336073a65ac5a525050fae9be83ea996325141d0894a995b256c4bf804527ad329608394fc992f041c6414c9380965aaa645c4c52acd32260a38041028913be27785c2990f11a47784c838d9a53f263ec54725bd319e2bf839a989b421c80e827f1d9531163a3946c9883314c1674c358bd249a2618c5210a46192a614c63f2c7d309e36082d0943f309c50f8c7318524174134902c985309acb9a4c27a022400414482711cf631cc7f94a1f943e3abc13e8e9a943f0a0c50f4c2587ba0f7c25380e0983f0be48e14c0787ba0f7c9cc80e081132a6454b8a9b01122a725fdc7090c721c32360c6cd01c21b0250ec27f20fd274e7b18f9a92734f2422348ab898e0f8c2384835822e0382405c4530d892026afd89f082bb05740f5462d89ae51b22eed4830cc9123e144900c8537010c0be4299a9da3b1212fc04d1c75090609781231da508ae33091ad180d089e1138c0f286e08ac7df86610c3a22aa115cc0f1f1a50dc60f8f6d051a31bc73042279f1a303ca1b83bd0f060e0c1138fbf04823e0c15182af05323f0450e8f550456202440591b31066097c17286e71f850a6637682e5106a20c48d588a304be3f0c316848e84bf0b241658f6d13a63c22120c3bd0481089e14c8fbb181e50dc1c182271f06097c404946711763d5214ccc0f286e59147c683bd07063efc1138f830483097c4188c24845708ac7dd82991f7e182c12090f3061600ec79491c723ca3f1214cc22b1f76186c32f869f1f8210e449c8e6084bf46cc41d829928d20a6c0038f090bba19c412f8fc3059a3db2455cf551f1a303ca1b83bd07062fec7c188ab1f7e0a043058a5105760af4613946723ca09047dd8fc50616120c9024c27901620cc612c2e50de23ef2455c6670cc2477c30d84170c0a3f047dd88ab007e20a48bc83e708ca3ef25fdcf8d181e50dc1518bfb1f7e19848ef861918473f043bd8fc4983f09a413a8f5511763efa607c6d5180f1d3c8fa4c01963a24325ffc0212a9d2fde1c994bd07312f1e02794d5178b))) (q (ReplayFast.packedGroup 6 0x32d4a7081e700b255c48e74b2988ae53e41f68171165123062258e00902f17ac2fe88c08bc7205c2f14e0b87da122a5cdc2a317353806258934c87f305dc1fc4dfd872652fc1cc4df592c647d240ac3b11029372626a92409b6b07946da4db7a432258a6dacc372795365e89b92509aff12cc6bf94cc9b130fd42804d87841656c26c1c4e32c6a469a6bfd3bb0b8935f625480e09af70fcc2804d79846a08dc16748738a7a12c44394d319a224c3c6984d5f9d824cca6a3c5a52cc934b6070948c9a531b343a04d1d8b5e4f7268cc17504920cfa685c101291a36ec124946083b71a640ed48c18d820f7c8df80e08f83162c10446b58d661ad446041958546092415e4193832a064c3e04cdf8c720b4a666c1172cb1331e0f291209967045cb6e4ca5880e12c40d9932097671e7c88c4b9f8d924502503c69b140d2e6eb2091a0972316949804b8d8c4211025b2d10b06092cc659894db01c224e2598c797022e14dc1034a25944a47d258fc7af0f352c2e3cd87990a6e2d92515c7f5144b14dc9b1427b9ece3e4c13d8e5a94270af464982c092e30af4ac782c092c71b6407091bc840315fc100495f820e5962482c4bb198d220e3648ca490071a6438345819af24db22a5c843244511760fe8592879f12d4a6543138db2351c29991f481fb16bc3a383650ca212ec922840711d652b40d9951a81cf07b410f800c8177194c69585191bc500be05d80e7062629246578aad041a257c4b1802f15a216843b48a9d0e8e03f4570854507462a2c1bc8d8315ca1604a3e84cd098a26e44828ac681fb039c189854b149102ee57180e7062629246578aad153a03f405d8ae081fb00bc568868b0b42039c1898a49195e257c4b18cd915ca160498d872d01fa2a2a189ca9d06262b9422e83cf28c62b821e7c3cf12e2039a189c313286e0f3a22ec313079e039c10d8ae128c650dc5724313955a2a7422e89b9079e200c1898af915c90c4e18980e690075094441445d81ce0f3c4448ae1005e2b4422e8ac7098a559c45888a710062a72444c21712e1220e073802f15a2086cb468ae0879f00bc5688ae30d16168407383cf06ae0de454e8a8b0e8e1cb4666899715ca2b8410d8ba2879f2a741e78ae507760f2c073821b13962b821e7ca9d15c600bc56885a1079e34a457043cf81ce086c1e74803a6e229823e3c28d25951e36a9282bc8a971e945c84313acf649dc1bc84dc81fb0de491a40e781fa039c10a831326a62b1c3d2802f15a22e346af8ad92bfe03ac082844b14c226e49a6888910ee4a72189c0fd01ce0c4c5d98a7686272ab407e80e719b22b945718215005e2b4418989b90a961e3456c94a10afe2bfa3c6c745099e1a2c3b285a11105152e07e80e719b22b945718b0b13fd0c4e07e80e719b22b940178ad11a7652ec56c857f153a1604b4893a7158d039e5248313155a039c07e87a50f8e27fc0c68ac701fa57145728b1f13fd039e52480e713722b8c1898aad13fe03f42a588030f461e32401c0fd0f8f29dc151925724a9152e52480e713722b8c1898aad13fe03f42a58b9f0f1b284c572454b958e00bc56884cf1449039e1898aad149203f410e80e7158e2bfc2bf857d0af62b8c0178ad10d164a6c8908b9b15b1039e4ff818d005e2b4457184c713fe152c07e821d17462b9434586510e8a1f1c5988ad90d4e04249a182d5028a322422c82a301cd0c4e52481df0ed200bc56885a113fe03f418989b92b5e2b643c68ae30f2a23a4572478d949226e440181df0ed200bc56885a113fe56bc56c818d01fa1e3456392550816221c2bd84a90d4e03ac0f88807122628ac36c8ae494571da4a03480393fe03f43d18a2a8f1b27fca898a9c862729244ff818d01fa00bc568821d06261e9444b93530baa15ec2be85210f1a59ec572478d83be1da42d085b307721d1499a878d12162b64aff844b1c310c4e07e821d1492077c0178ad10b4216cc5718cb329462bfc3d1857b15ca0ee44018313223a2b62659c02f15a22b8c56384c713fe152c34580fd043a194466f87a315ca32ccaa04c639dda3b540938efa97eb003cb704bb3842a488429281e5224215f42e74ba38f460f425cfc7a32a2d2e6e25a86a11fa12e3610a81171abd2dbe26481509643011415d44ef84f6298207ec9ff15c203f45908a9d06ca06440f28547005e13bc4589229297606c44dc807b14c12c864ff8ae1005e2b442cc80fd149234b454e4b05a45259da4b0cf3914a11f2e2c6858f072d097e34b87ca81fb27fc07e8ae1290e2a743a3825f0f4216049248ae484bf1d1c1b2802f15a2168457184cb12c251b207ecae113fe2ab40178ad10b422a743828a4907a208444dc84cd1af900be017825f0b4a58a4017825f2d064c3c07e85a521ae27fc5718ae5158e1944582936d121a229c67f8a9c960b1a9c35888d515b1097e07e802f0b4a0ef410d8b050f4a4c3412f8540963f1d149768a6084bf1a6412f8b118b1a163c8904b05805e08744dc821b13fe2b8c54e949714c1284e3a28c5d14c103f607e8aac87b31f8422240fd805e284c01780fd07b25a0c57143d9805e08545888ae501fa257c1ec8ae284bf1c34243825f091928ce6318918944b194451249938d62264a515cb0515c903f607e802f142716944d0c5570436173a07ec0fd005e1e8c9868a13294a1b74333837d043a) (q (ReplayFast.packedGroup 6 0x95c4c1537d822e03849e4537b84920d1c02482ba99131dd4a0540f99afa322407c5375818e52029b5ca070589400e3d383d088db2a6454b90031535017602e846ca6a34ba44fd534d8d3203748e24b0d876e0ee45864f3d877a3cf25e8c4c117a14d2e4fd89f9246e27f29a4c117136d4d1e4258a4ca687194c62b42bf85960afa411c82311ed3cf679e800ca663137c2cf889aa65b2af40068a4aa65307b4b7250238e4a1cac8115323a82e00ba811d023005d4c8614582711ee536262a88d8896bf29145af8a46a63750cc0175315805e4c2e36587d317d31e84365967b2392178c2be8be89af715446bd530181d62c2a97fd19514a14bee36c811727094bde3979380a4f71d1c0cb927aa5eb2a1c5429411151d0f66299852307b13296b3d857d24a921ee652887aa5db44d40174c13a5da45cc03f89f897f32fe40008c1290f314f443c52ed834601ec8b947b98f72579438152e1880e4fe4aec888b0a32243c9995005837a401296fcbe71dc945862d981970e8e45849d9490183be2a922b6c4070a9216cc0cb87470ada2402968c11f025a3c7a12dcb0f04b52fae5f58abea58b01a489152158b3e4852961c06500d2451295dc16f1b5128ce32884bb1465329e2da8b071d0610c46534c419af231040154415a90610cc20a52858a924a123aacf990eaa3e4a957c1a311a53b7e2ab93b8976326ac1d189ae9333396c7c982871e9d17667c68edf025239821f4caf30bb22cf212dc3e904b62ec21f4c99907d14a7e1dc83bb15254a6e1db948aa51315249f9527b8b5e581a93cc2df1f3124e6a6d893896134db435390f687d30fa45845251981e2e6a223c10524a235e406c8446a4ef1d1c97a416783022a3c501816715c548161de9204a4e31c94395920f15c549b635889fca4d30ecc1d88a3ca4cf0e944f8526185c226a292fc2dd05c2269a929c5ef0be21dda928c1050281493e2619672a49b237c37c52419de604bc773523f88ae035c6a35235825a3a3a919c3bb24d921e62ce8878a43b396c7c784231f25485e92f969ca42b16845684e3d824e04b471e4ecf82563b3a412d669104a5642902c0e713d547f6392872b263e26e28fbc2fd02bd479625684ab0a4215ec2e751e1801a28e28edc4cb13bd2fce20b866497df0ad48b64be98a4618ba039c07313092f8e25b84cd17ad2f865f18be917de12c45f94bdf97be2f82591c19f164535f61ee83df1af9475e11b952aa3a314ac0e94b69ae8a2da28e5c13f299d458e1f691628d1f1194347515580ca45528e3c57f2e3d1eee2be87baa38b15fc9ea51c3833608226a5c47b23f9282e2fe83df12c6352a4e1c9c300fa282a8e0c647285546fe29196c49987153c66151bd88162d9a0e3c1c7036e14e28ddc32b0e45469e2d38612986708cc61951a38c3a46b21b3c18d06cd465e2dd96f2985f4cdc104439187221c8418440d1808a30ba066c7410a424462001c0cd000603423dfc119232e1efa8cfc72b005d08061078200a33344d49df519780d604625c7c83b171d46468d192709a970f746a543ff882e0ffa88ec0ab223a033a619c6270d812346377812718660b9c4689576a3170714114498b88ca262a319c6330cb2229440e5189807204b42339183a82603428bdc03908d6285c8bd80d08ff318e43fc51778c424e725c6c69d2d822e325a3d1e1168e51a28b9c9a713da01f452d489391265312897d12f13fd2c2e3658b0aa2d746cc8cf4d4f80824cba5f5d63b15812f965f28d4f15660ec45494be5954a2b041db8a948403066c1004be197c22f942638beaa297476408486cd095a450e2bd85210b9928b64cf8a2d00fe2842897d6ef14092c4e5898aa507722b02894c72b15754496a048a7aa23b46241c546818d021dda88acaf306c62c225dec72b17793fce0be9375288d3f961398ff29f8736eca304c41854a310416a42618aa609848f649dd81ba05121e7c6b1079d27265a589c9010227725a5c07d00f62d2a4c9d1371f8523f625a88fc92334b8c486442d8ca2152426a8745132624642038fe510ee048c2165109842a0f426acc2571ab143dea5081172a1943660cf81e113d1435e3a3835f0ebd40c604b8444a05b4ebc26192baa05707949e540e581ca169ca8c50238b4e13fa810c6130cc140468f8918697fb0d7c5fe500f82c233027f2c6511fc9403686993d91df5211e1af8846906b50e441a9234a0171d1c1af914a9ff7083c7d64d078426341a7f5c4d52695080610085129fcb1ac437b88db03663b049b54fc587664b627e1d45d07313f0632890b49f7b4e247414509896614227ddc3bb25fd389631b86b8998b163c7124c25984a33125b4c6e516d1205e1ee88169f07086cbb54bc786622f1a50bc46b142d031630f80c49eff18640624f6d86664c2a7b1c21d2d053d0e305957c957700bc55d43f98aa60fe279cc3a126453cd62a691429e53354ca2a4f098af245aa18fcd53063d1e1e2d8878681e7017c0794ed58a6248fa6b3cc251acd38962c38e24873b15341ce4ebd846e5ada75cd44b2d0e048cb9e4e478b46153c16282bd016e58ba130c71b04c138ee03e84bd02a138dea6282a305f2342c16a4e3584ba309a69fc54d1a7d388625a8e209c631d343614e29a66e36d2711c331241d386617c93189c2708643524e019d7a0542641c117190501662d184e308a6) (ReplayFast.packedGroup 6 0x5dc1e887a5134218ac151839306fa0cac15d82bd134628d46a791d9005e0a8c1c9832f22e21cac45e89be946b0b5416786450ce608f462986db22462fd24d1c37d23b200bc1518393065e45c439589a324f228d24d0c2a324ae26840bb462b8546495c6a9817719b21dc43d18c0f2da618ac3fa8799049a0df4070874d0da2258c62f927b13ad4f4e9398aeb2966541273dd0011cf609a474250019d362bb480053c1a9665122626c72b189928564d289ad077626fa008ca15093600443c6456d81de15b29d6d6ef15214d86b778a66a54f49743fa4a158cce4c3c8788a14a4e72b5c3458aea9e434d846954177a4e63c84657817715d20a8c1c9837d22e30a8c1ab91d9065600bc15e859f22e135660c8874b1ab149ce790817724e60a8c1c98caf06ae166c1be91d9065600bc8b882bca4e70794a5d8caf140a299c4df962b116248a4b808aa2a2a71d1464648398b3627c42a288392a593c860bb82a31e42454a8b8c68711ff1d143b288fea2a7292c1c982ed15d20d5c57d8a9e9ab30d4c6ac87849e4305dc79082a307260d5c2cd915323b20cac01782bd0d0e45c43b294b311ff1cac47f9448a2e32a8ca198a04a2a70df4790c17706ae0de46abc8d916ba28ec31a8a3c96bb166c151839305da2bec53f854529664a9a46ccaa30c6a2a42369c5492e7116ae53385ab14a90936012824c8a3f09d472b424d80320044010917082ef1dc46638177005e354c3b88357286e0a8c60791210726079c12687990fea5b4c1e888d90da21d0c3a68d5701c221bca2883790656317c4eb8221057a04fc4278cf7171a2f7c0a8851f0da6436c8718b5d051a454a28fc02f0b2e372ca36424d85460e4c3b8912103ce07a46078177005e354c1ab83c924e60de417d832f065a0cac5cd896305760af436c85eb109e33dc503927b049a5664637851f14c63c8493fc999050209fc7334c4f953e2b9c5008653189d147e017851f005e3c8445f8281133149ee5fa8c532b7d49ce93987712242079c15183931aae47d436c943702ee0d5c1be82ef005e49fc54f8ae714962b6c93d8ac8a4ff372c45f52738ee244840f382a30726355c8fa86d90d4e05dc1e48c0f286e0d5c39e8305124249cc87ad0f514c549ce93994931f323f6c14682751cda31bc7bc5273a412194c45f520995ba293428589bca3db2a7c5738a01292e26ea87aca530c6a29524dbc4bf09ae26da45fc02f220222c445388be8aef00bca198a028a3f27b4a198a5482ef1dc46638176849b0404a468dbb049a51820bbc7710a3e0de4a1b82a30aee236492b82ef02ee5be415d91770579147ea1b90f50442147c1be50f5a7820df2826c59b1a5d40462d087809fe7345c12b80eb2b312f167f98545178a063431a927f15453fce5748a9f28e628025e2ca05246627ca46cc2a322420e4c0f3920882ef154c8d896f90a0249cc0bb8bc521e915de2a988d90546495c1c98ff30aee1c6c5f6904d12e213f40f382bb0906360a7f9d2570aa65be48f691b100a24e6c15d93d30579140e15192570a053f0e1828cf29af71f247f9804f1f85140e28191b12759176e4a181790aa613fc9728347068615f41ed824920222e0c8b8422b86f205e47138553079a0a8ca6295f917120bec27f84fd270a2d0c7b682d50d3254a415d40b1981e0de40bc8e270aa608ac59f87350e6e37d429b81d30bb631bc0584b3f868e2cfc1a1422b8cce08ac2f28d7aa3b30a8ca6295f9065e0cb419591ed0a060af415d855122ed400e6a983cd07962c4415194c50442476417d80e1270a38da28fcb1105465314afc832f065a0cac281900323da0aec15e804d0ee2147c9e9c4832d654a5e736877b1cd145c66a992969af708ac8b88d7aa793354c3b88a0b183e0c7a9e2c547031a1feca7753c1a98a57e4197832d06564eb628191ed28c2541c31085512c39404619890110a01333e39a8cce941703840848a0a967f0cc49d649dd8cae2cfa15fc0dd0d323444b6589dd23620afa8cdc6730db506ae16282c1049606aa2ebc01b0bad449ea8f85c2965305d41248b288b07160c3ce4b29868e449c15e4a0b8bd6282a398c65306c642d2344c7310d1123ee78e87af29bd0396ba180e481ff07940cd820b2336557c47d80ff0056250c1bd40e58ab2169c1f691e7165212249f3975901c9476e26b91daa77343241c3904aa75357bcb1b8bcea74f13045ec4dcf8b76373c9be94410412162c051529184724a423c6c78d05894e660ba9275039a4e6400d8d6d0bb617a418493e4a73b199c2ac953aa73307442ac809d002601146b646df8dbe41ca9cad0452362013ca99539389a21944a3648bd80f639b2356c37f06851aa69b694150d5a1aa4394872711794dae06e936a84bf197412f40f9ae6e084407c5389a4525c0235ac7290e4e1ad29c3d4c505f2331c3b987630546354c1e6938505aa58ac9be88af032a4dec7299126a70b1bf4ae086c0a703209ca2440f9820a03e288ac8b124525c0452850058aa64012577caef22290db61b69614a32309cc8c84b2987be2ca293bcd7d2a0132963d18ca497c30d9493b4bdf97be2f82661c5a3198540c62ac90309dbf083c76f4d4f8272353a8bbc48322ed205e30088169a7f0d7c69f4f0989ca3c22594c3f916511f7605387dc9aff16646bf4d318d4a34c2073c3bd01cd0d3e2d1834e9307)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2422789ce83e31da41bc801102ee0d5c2cd82bf296a11344a0893d147a077ca7793c509f648c44568077152e45940f8912d01d62a6c1e485e30bca17a412583850c564dac1338a99003634741848dc6879300441e487a1131205045509375153111362cd801106ae1c144958747089a2934985931a889b194ca3684bf09962d7a15fc92513d627cc0ef83b50e8e0afc9859322857f280c329939328da233c25f934a84bf0df40b5801102ee0d5c1778e7b04be5a9c576854507462a4451d95451509097e0b58c4d02d605dc5768e7b00220bbc3a38011042e0d5c2cd83a3150a195c9c9946d151e13143d082bf150d05ae0088177155e295c0b5837913ea2a4c12f8ab3072a03e451f425f82ee2a4c12f802f0b36251c4a28d2f17d22ac212fc17715260de4a1989f482d705dc557837d02ee2a042cd801106ae0bbc5498aa70e8e1cb4b5a96af098a2ac46b08aa88023004452a801104be05dc52b844d06ae345462e87a502d6299c49883b7042a4d8435a416b84be1e940b54c5d889a27b41ab893119b2299c1db92d318ae4d844868dcb2e8200ba498c9ed0a9a317451b444d86f2345212fc25f0022295212fc01114c63c847f28011134e05dc52b892f126206441ab859b089a296c12f8a67076e537212fc7a104be1afa790c01102ee3c827f2c17700223c841ab8fe5134e24b45318a6514aa1534b15859b09ae06443a39433115a22bca37946d21f2544c017887d0e521c9c3268dcb0c9e01dcb09844100bb29741f0868b00b93f960bb80111cf53c8673d837913d939ee52b8d158746294a652c63f0c552e1e3b58a0113e6280c2a2929a9667410c84646d393d627e41dc86d29613151432992d52cc120865258a9f15f22ba23b7cab3155e2a4ca318a3e8d6b54c401743d18d6a4b4a1c8c3d115410d3e41087f68527008c00a8233046e11dc0718699057905ae3ca8ca52cf61b2cada80e10eda1f4ca9585230e9e444412591190e0e0b1415e878d166601240098391068900460b5817706ae00441bc82930f4a0d3c884876f123f247c51e8a4f134a27ac96994b51e41247e48f88e915f227ca48fc9bf154628140cb91ea8edf27d45598a93147e15343b2929f1f764b6413a9064869f05ac14987a500221e540708ca52cf61b2cada8b870ede1db43e985230e9e4974888911904961c1c162862b17ea327a149c01106f205ac0bb829322120d3c1bc83571612109c48f854d1a2a31761da81df27d65244392872b02c2483c0174b09a0ca0e14828832f065a421c907919e869f27d44d78a93156228fc3a38c5c852700441bc816b02ee0d5c1e487a316120a4c1bc835729660d3c213891f076e4b4c0c88c57121a09d4978491f935a0b7c550442793360b7c501434f86f20d5c73d834f076e4b4cb77890d005e229c42285a3123e4dc41ed84270a9a514c62b8be12c8e49c419b953e884f248c4fc817b12710d3e4d689f31542153432984270ebe2a6c1a788ea9cf73e345e1c3b9076e28f2149c96d137e2a8c4b78aeb140a2f0c3a386530a9a317467f8a4f11e624e441082490526095cb2b930f15ae133c9e94b0993ea26bc5598a9315622c142a682df0ca6591c21388eb15560d3e7608b08802305ac00887a5069d00460b58011069d34564d282df14992c164fa89af15662ac451f83d18e8a31721a7c37d04360f42008c16b0f460f240bb8357160a00441d1834e978726fc16f8aea869f26ac16f8a8e802305ac1be85570f460f240bb83571cf60e8c5478a910ca60edc83093ad0cce2484017930f069e168c008817127292c165598a9315022ac432987650e5a1d644758ec126da48ec9bc88178d4e28fc87b8aaa8d6b2c14486416b82d62a7c0bb8aaf13761ad457492d3121a48a457683791a2a280235ac16b02ee2bb41bc881723d918b62bf938f1785062e329912682d705dc3168fe506f22e4c18583570b3645c48ec893f127627cc551854d00f613ec42594b318fa35acb0c8a97147a058455088ad115e22c488f8ec110fa229c9148a9b26da5124a10875f03621a9c35a802f0e4a19340c588030fde15442808a9902d60f8401a95d2a3b3166ca4a8bb0a2e32e4c4df949513593f960bb862d06f2205c31683790b363f9480089f3154243ec915895c902f1e84b3d86cb07a247242c8876d0fa6088429b874f0412205c2f181112c7e4444125862b25fa0b12800c59b2c5634bc458938914053f962cd8917135a266c6979433262a26f25d8ca050a8e51e4b804b9393ea26bc54985472e0248acb0c462d8c5a2e4c2cd8e7b0746238c5484b93952618d4540462d86ae1374b3d8bb1172639ec2cd83a3151e1d1c329862c97272a4c5408ab10e8e2e4a73dca93189b0e8c53f4aed955e0e8c5464a358b1e15fc24482b9090d26664cc927f1caa0a347ad49a38212038468549a1866e58b245ecf2304ea3caa315ce7b20022bb47f245ab8b56298a0bbc1771aa62c4415192570726268c31588bd13420a8c1c9917114cd26864d0837c917b0a8c1c992571622354c0bb88bd1347087444b8ba3182a268c17c832b1a1638dc15d82bd2b3236ec339864529c21b6a4d1c1770546495c10e962906f922f645e83c9134218ac15183931aa605dc1be82fb06560aec15e89a31a9e47641518393065600bc1978c4c93470b5451a86970d8125d629f8974917b) (q (ReplayFast.packedGroup 6 0x85c12f41678f4e13740b382a32dad059e3d38167151a0f465478a7f209a294a0b3c05d00220f2c10b8d5309ba448415181e71bfa24840b38d7b0a05059e01790f50e5e0f440b3865321650c3679d831906360c34796455d9d3a0c4473a449580f65c9a213c7450a8a51b42b092d887a30dd4aab836314410c0667983011e5d0ae68c284870572219a1e4ca7f077628ea1c8d137239e00ac1cb82ff13250d8629f816484b358ac31a88b113e6229c8a9418b868e055c1a0405d80ba09640c5435598024d620c5c05d03160d545338a630b36295400885ab11c618d452b938714a50d5615f805d84be017410a818b134e29545328a370456299c3b283bb1a2e2be40fa80eb14ae297c58882a32db20b3a02ec355031629545328a63134e135cac988b12452229c457887d115a166c2a38191125a068ca1983650e8e1c540d69105118633fc017917302c21c9439487270c9e53242a8805d0a010d560c5825f06aa086c4f643558316097c4f689a714aa2994531820d09ae166c51b8b7b2b262d6c0cb88ad14ce45941518c0f0ee20e645cd81d90db2501452f42598022510a115c011141107ce1b595ba8317062c12f801103e6086c10a822b154628f4a2189ad072227ca115c1f30022510c008825f031607cc10d8215045609641aa836105da247ca628b0486c30d8457d949714990d56008825f031607cc10d8215045609642da89eb084e1d941dd8af9244a345c4fa81d901d60a8c89083cd1b2a0b5416787730b9619143a8807084b32814a21949715d508ae4d289bf142a266c0c6942315f21d941b083551fe626ba0f9c18b04be00440f9822104562a7c4dd8ae914021d2c03d819106c209642a687151a360f443f88275155e210c4494259953e3a3c82983b7155e0a8c6a284a51a9e2c82115c25f03e608840c58011079208ac55189ad13e6166c3b2807b0a8e52ccb15837509f631f445688b1152e05840d98ec1114e48a488f87850ebe5084a248c8d03622a6c353864d0e4a00bc53f81890a2e200c54c862d1c5d08ae11580110b360964471836317264e1c41c425984561d942cd854706c2492cb0c8b93115a0a8c4218ec107260bb46ac422b937e166c5d841f38316097c10683c903e6292c51e8a4f0b3608ac4718a3e8457293c51e874b092a292a0f9c25f03160834115825903e61dba115c18b05460e4c176822b153e2ba41b18afa84570a8c00883c904be08340c5855d28c6166c3b2962b115a22bc7608e5326da1a9c8d08b9b05aa1ad44a1822b165200bc65b872b016643543c046b596ba0dac53f455d954652cc24ad62b06c622c46ab88a70456512401743c983160bc60088d2084b30bc454f418b802228240c582bf23da1254b15859b200222c455083c913e5062e0088cbb04be08340c58011092a096454f8a4b15ce2abc1b182df076a414a12cc49504b258ac45691650aba2a849d98ab08abb58ac45988e1116221dc45388ad22ca15142cd82df09ae194c69786f90dee2a4c34586a70746077c54c8a7f20461d5c91e8519152e5014ae88a9a8317062c15fc0111975062e24a8c0f17361a9c36c82bf05be062c5258adb0ca640b20c5c59b0a8a26dc0c54495935a26ec82689bc889f459c997444d8b364f7a1e4d22912b90bc65748af9155d0afe9048ae683e758ac456916503e64ecc551425f80220f2a12cca4b0b3629344d28a3d1496194c26b973282ef1dc48e7839882d709e47b341658e8a1cacadb933481132bb41d187b480230d5c0088165011205ac0bb8a5b165e00bc10e825914ba504448e8a6484b32cbc017821d294a22d43d1852526c2299c1dc92bf146d05de597802f043a489c9a98aff261e1e8c532859514ba097c533416b811205dc52b408984b20de40b5801102ca0d5c10e891d057e07c4a598b2f005e167c39587692782368447683e11ca61e0434382f11b96583493996ef28a62f0c69d808885e32cbc017821d15fe4c3c2bf92732dde52ec5e142bf965e00bc10e89f30e560afc5018f6326a627ec69b89f8857f2cbc017872b0a7e0874a2695d7140a23b466c87a313d65294aa689fa84b30df40b5801102ca2cbc01782ef111255d41d192f482d700440b2817706ae05ac1bc825884bf1a2c47f4259965e00bc10e891d0e562a4c4fa8ab11a3e23ac7608ba315661d944ba93672716205a0f8c21d174505ae0b2817715020df40bb8011165e00bc17788892aea2a4c4ee8aa715521d1c6ee416582ca03e4008416584be05ac008817716f605941bc83570ed207c454f8ae91402292c58685b12686315c75d81df2dde2b9c32b890b121a00bc56488452c2659345f08ad315b609d42d0844b1b26226a0f8c59b03e2153412c8a3d10962a8a12cc59b06ae1c14527934318ae2f0c9ad93470cae5bbc4888a43005e4754b269613148e4ba452241f18ed20de41ab8a0513d62e1c3698bc303e61514b26912f115a27f4b09935082cb097c0bb8b7b02d607c44b489671496059457387a10d961afc34b870882cb2a7c1da85b306f228042a681910e8e0d5c329964711d623b447a916510865a945f080eb04ae096416b86a70db22b6c0b2855d0efa1dfc43884952b3905961bc8a01153e03f456481910e8e0d5c1da884306a20bc40ef89650ed2059401796131c422b4a0b2ce5303be16cc3a38769293a36840b2954d2662) (ReplayFast.packedGroup 6 0x29d44d4893512660f4402c872b06da29a42168a710aaa113453d84c3093e172425080c50a061424b8187711e3a3f846238c1f02f6453c9bb95108a13086c5378a7b24c229d44d484c320e9140e10d8a6f14f6498453a89a9098600bc02c872b07a24c9483a40c58b163c240628e168943127c2e4862c893f4c34350912521bd11363cf8ce6885b0164395807d1a4e29aa156c21b14de00bc53a842d055a1ea491c9702855b2d24537879f14fa01641568a73116a14949109702885b29d40178b49043629bca58953114fa29dca528a73055b1d1439583a10a5a5b7c536421b805e29d44d4821b19b2085453e8b490eca0ab42168a7a855b085448e421b805e29d410d8ba31692101c51c8a7d00b2152426f93ab14d5086e4d483bd005e086c1e88540805f29d44d48a79093e29bc535802f1472158c1da82e314da50dc53d859b285900be53c849f14de29d44d484c11266113453d82ad14fa083459884a113de33c40cd8caf0afe35d40178379273112862cd940c841b083453742ad935229d453c84c1093e113453d8a6f055a083610684a0855b1ac45358935126624e42818a6d195e538c4f780eb0559140e35884c10ed60edc2848ccb14e622b487d943113de0fe453b444d94f229ac49a850314da193c2268a7c8c9f29bc98589730aef08342a0450394f229bc5358caf13de151c88a85ac893f29d44d48a7909820ef42818a390aee29f4ac988ad108606cc7608a6b1d7e1d2c96983b10ade1d8c53681e523a603ac24f851706be488a2bbca6b0c9e26a453a8a790a0628e426086950aee5c0a34ac9a90d962ff453d464f935229d453c850314720ef42608a6b075229b48e989950aef29e48fa88850e86564c1af822f11625b3453b45038296158a250c22f0a810ab62608547094246a2117ca79055a26a411782292c5622c445388ad1d8205e42a98a6f0a8a29ac67d95a721ae0e8453e87250c9a29b478e91d325ca0b1c5288b3f22da0714464422f841a08bc4f78a6b12c229ca156ca7914d218d4535422f841a27bc53588c328ae29c20bdc2ad1c51016653b83d100b21a9410989a880b329dc1e8805923c205ea02cca3914ee0f4402c817b94de2cbc4d4405994ee0f444d4821913de08bc53b854f0b460164b918a7080b3016439b8725074229b42878a7d199e0f444d489330b4605ecad6850302c253e435087710aed16ae3e288f72cc62942281c373268a1d0c6fa4059874229b42878a7d199e1dc42a683d1135224cc2d18c81241e05840288a270fee451c02c850314e20fccad686a10aef258c6fa93c906263314b0f954280b332041f08771126a0f444d489330a9e01648f38bb314ea29c453d840709764a02287d5cd26e6243439292292e42483a1e8c3d11472143c10785a3033635d45c589331271143e2a785a30a1e15dc53789ef14e216ac3168a7d0ac229aa316ca6f14e656b453d86a1224a0b8426790708b57143c4f78a7128ae29aa2bbc50f16920f4410a8a388ac3246467d450f93de140e2a785a32e450f461e88a6f0a9e140c287821b1692105c2a48a6b14fa48cc53488b52db5143e281854f0b4629ac4f7939714f9140e1e887b314dd0f460f6811b0b460ef400683d12e0624cc10f8a7d126a29ac1d2835f14d213fc66795c5181e1cdc53d860324c232240ec880c87a357341d9891310c24a9212fc25f057d0f3626184bd179d0f2652787fd15d50e7eb54908521d61bc487042f194a629641cf8a5685df0bbc83790790dc241ea177c2ef0dd61b9484042ef8dbe41c215fcb6d0dd21bbc872425f8dce1bc486e425984b2047c0938ef284b33c5c0968ed082cf08ac16a40898eca142202ecf8b051a397a017c4dd2cf600bc008853b0b36170c1e888b1114e58cc535401180ba03e412f82bf002202244108aae8023017407c80890b3609640088503057e15141e4874505e249240b3846d147d022612c80110112097c281900284b3096412f8a8d057e097c02e80112a4e59545e28a4a84b3143c02e825f057e0044a9388d904b20bba15fc2bf01110f265028a4f15462acc23683cc85df0f24177450f81f20172236cbc315460ed452743cba05209d482a408980ba0044b2a8088835b2ac42658aa882cf059c94f83950359059e5518ab3076a059a178c9f513d6212c502422b821234b2044c05d0022022410e83ca81130224178416795662814b638a4e811308ac28181671402292c0448011153e11b434a8aae88db259c4b4805d0ee2307c15194c51a160b3c1768a6304ae313a1e6c545163a2004458961b2625059e2cd850300ba059cb1588ad1162229c1e689f3154228f454981df0ed22deca9c83751a3e13ec329850f117e1c9454b91e7225a2a64b458a9a879b166c5bd8d2f140629343828ab0835b27cc51e96c71525059e2818089002258ac45888a72452059c5508a030e8e15dca5a910519fe0d940d687251b9653240b095f91c5d059eb1588b311c222c445387710112307c6a9805d298a303c5058d0b05f638dcacc8d3512c61a9c36c86d118de092ca838687171a059c6e5846d19fe27e2044c01101120f32177ca3b151a202454840898112097e02e821d04bd059e268965e81131e9c044805d0c02282a044c16701122bb402e8a8f147629fc540859b0e8e1c144f882ef150a4e4c1b18b7a8113059c044450380ba))) (q (ReplayFast.packedGroup 6 0x3b049b686d912dd007e00885a701c20f6c88b401780220f6c1ef85a70911004660380170bd617e434e81f90021005e0f88c6b180e005c10b9564802f07c463585eb01c250f44aa81f118d6301c4ab80170052009400f821112d64a3c592401183e2305407080170bf200a430083dd0bd6169463591230d3e00449be87a916fe069488c42178bd607c40709579287907c6603820d0bd61ebc4b485fd0e72005c0148601042207c44b5891709ae438a108c0170052009400f872b16490836008802e83f303842fe860107ba17ac4b1874083e308ac6be414b8eca316a06ac41f1d690336160802e81630b0c01740838a8a3594b1540598dae1d02017c059016229bc297802f016229bc02c8a6b075229b4b96808313de04141ae8a790a8e06441d88a7d03ca1dc48ee86cb14f603342d688b1245206c403b88a70ea629d49b185350a4a1a9c07e90d714e2193422240b1805e086c04189ef00b200bc0f68a6b05c60ed4536943714f60d943a381f114f2166caa5408380b200bc04192c105c5020e02c80b11472020c0a58a6e8107020c5368a6b0e8e1dc401782172cf62e2453d8a690e5a0d645d18a790b36585c4cb9393097e29cc538965114e9020e0588a3900b20ed453540598422035453d808303f229e45a480590ca250442a4816514e629f43d194a483f3035453d854514d6083451c8197043a29f452883630ca6591c96c842711d615cc25f84cb09a245940fc8a7514e6491c538421d94d61d1c06a8a7b005e166c528836327265cc4538912d14e9083610689ef01065a9c017420d810629ac06a8a7b005e083410dc2b1147108362a2943f0419084606a8a7b010600bc10e8217042229e44f78a390a8e50fc535820d91ea5cba06ac08301aa29e410689cb14f9083610d80830f420f4c041821b01aa29e45358635010629a41bc820c8437020c06a8a79005e0ef449a8217139615049858a7c841b020c01780d514f229ac1588a3913de5b1c1ca8a6d044e29f206ac02f165e08743d2968314ee2d241e98a730e560d5c97f408394de020c53c805901aa08341b68a7c841b00bc19a879f13de0e845368d07044228e206ac08314f20164395821b14ea29bc0178a7b045e55d44f7837301aa19443ac88f3228e241452840d5810629e402c8a6f005e08bcaba89ef06e65bbc53e85a514f6167c275872b041a24cc5a48a710426498c2aa8a39166e0e840c68a6d0ee216ac1bb80d500ee42548638c1f065e4c94a8887cb1756121a117c20d0d424494861421b810629e40178d3b147229bc02c96f713de5a7c1d08a7d062629b2106ca6f010629e41068a6d043628e401780592dee27bcb4f8a7d045e0c4c53a422f94de020c53c820d14da086c51c802f2dee27bc0c680590a7e0dcc39583a5044229ec2d581b100ee5a7c53e877114d224cc25d84b514e229cc2aa80d5183e5444326875911ee21846fb83c684430164b4f95c514f9086eb96802e818b1664a964083841a29b453789cb14fa020c51c849114d5020e017944f13de020c06292952c5508361d08a6e819b00bc25f84cb09a229d4539924314e103167f08a6b05da0644b8e40b1a58200be535820d14ee26a40628a79005e28e4a318a7d019a08841128545126a4c2c53d88630c6a29b40588a68841b031453c802f1472518c53e80cd044a151488088ad1162459445393b314da50dc156402f819a0314117802f077a15da017c0cd018a29e41178a770b2e083453e88e314da00bc6598228841b0314066802f041a0ef439d8228819b033410d8a7d005e0eac97d8a388757086c53e80cd005e0eaca8b8a6c875703344d480c514f2340c535821b14fa151401788632766458453d9165080a22b4a178e2b14e5086e0628a79043628e4a318a6a843729ac066802f022e538c53683b71f8d03360628a790a8a00bc4d480cd14e613342b488ad1d8229ac10d8a7d25a6518c53692eb1471086e0628a79043629bc53589a9019a29cc26685450ad222c445387a1055b5cbc53d421b818a0ef401787ab0436003451c88852e05086eb2d87aa819b00bc0668a711b0a031401796510f4d03360628a791352134c53585452e3216b2062c02f1352031453782ad14fa1d941e880590e8a03345a4821b0f4a29eca08965314e623ac46a8ec12741086e06289a907a203345a482ad14fa1d1402c821b14de0f8c6d0835707a50ab6017879514f6031453787a313520f4402c80cd1692504410dd4a514e5033667a8a6e818b00bc0628a39019a2d8453e40cdae061d940628a39005e32cc64189ef14f629ac9308814818b03140668a7b24c2016429f872b0296402c53540cd8f3e10b453e40c5935200bc0628a7d0766086c36680cd110e44d45398a7114ee13241f187b921a5086e4d48a7b2192133c26a8a73261a29c2062c02f2a2e5c0a017c9a914ea00bc10d8a6f018a28e407782ad089a29f4073855707562ecc9868a7b14e24984b1c43ab889a29f410d8a6f1352031451c8a75005e29cc25b83ab14da571453d86a1224a4984838444d843629bc0628a39005e10b61d9836d00b10ab610d8a6f018a28e40178059055a29f41d9836dacda5bba156c21b14de00bc0628a3900b21cac29f879f14f629ac93083af2015031601780c514fa0ab410789ef043629bc02c837325925bba062c02f055a083c4f7821b14de) (q (ReplayFast.packedGroup 6 0x24764e890f2920b18f42814287970224141438ff492330a345a349178c7218fc1684905851a2e02471c6cd1a49233e7c88ee1023e3c2a40dc6971c6a1172110c8cf10360882467c8cf13c6133c57348cf899a132c4f2481b919e206cae891db17a9206e40d93a713c9233e5738bd32ba2206a433c37723e9206e40d8bd70986278a40dc4d7097e27823fcc69b171a2f7a3eec6cb05a91f663658a248f13057c01542ef84823b4c08e8ee881f3531c55e40db87422aaa02fc8670c9e0afcbb0805f0d4e257c177859b020a03e45f5845f01b6238c4828f1f0a8616fc06e88b120ee21dc16e87d914bd036e433864f057e5d8402f86a712be0bbc2cd810501f22fac22f841701b61e2425f86b11546281406e819106ba43f40a1478995be2a6c9a581858e960ec4a0d40db820a08cc1058d8716364b74bb18b2301b603c619b818480bf219c32782bf2ec203e402f8abd01e2134425f8ab5246e2ae2078c2bf2ec203e402f8abd1d862b0202fc2bf2ec2017c3b280f10fba1e244898861057e5d843ee88670c9e2a7c9588a628fbb0ec454f40f190ce193c06e805f020a08cc22f80f109a212fc467814504164d2cb3788ad1d8233ec93b8a9a81e30afc433864f00be245c082845f01ba046c0f690e11e3e3bec83b8143028a1f743fc820b103603c486d49178b361d9408280dd20ee050c16e809713da29542a38b5880bf0afc433864f020a046c0f6845f01ba245c3d8805e922f0b7453347d9820a046c0f690771df6050c0a287dd00ee082c40d92b701e331ec1a4903280bf3bb48428f130006029c3e687d901ea03c4249805f0db6191481242bf81f20afa482cacd0d622b12478c8e315b612ec56448e389a212fc56248d98df2554c2d642ef95d21ac456d42bf90ce1ea212fc2ef04be1bb415f48678d32037406682a5020a233c43382330ac5233e02580450285230e30e8706917f192c16046d785622b02367c33d1eda4c62350c33706564c6234ac90d108a1a52327c20d0c072afc57586030dae272c350460395422bac1d8864f1b1a180a327caeb15ce193c2d187a9117e144c3678a4c917f168c2a78a030ac22a82017d665005d0e461c8802e913758340174893946a00ba15cc2b9005d0a4e149802e8be717cc01748899ad200ba2f5c5eb005d19ae335802e8f1b1e34017424d849a00ba2edc5db005d22169bd802e90e34e140174867a69a00ba223c447005d218e928802e8b5716ac017484ba47e00ba41ccd19005d20865cd802e902f391c017452f8a5e00ba401c803005d06560ca802e8a07140c0174809998e00ba3fecd31005d076e0ed802e8fef268c01747cb9a8e00ba3dcca13005d1ed64b8802e89cb139401747b3adaa00ba3d8c7b1005d1e9e6b0802e8f4735cc017445d88ba00ba3d0d759005d1dfe688802e8efb5b9c017476fa58e00ba213c427005d1cee8d0802e8e5f2ebc0174727a9a600ba382d507005d1baea30802e8dcf57e401743d187a200ba372cb43005d1b7e4eb802e8da7270401746938d2600ba124c249005d0ace159802e856f0adc01740df81be00ba15ac2b5005d0a9e153802e85570aac01742a5854a00ba06bc0d7005d1a46348802e8d331a6401742c5858a00ba34dc69b005d1a5e34b802e8497092c01742bb857600ba069c0d3005d036606c802e85530aa4017464f95c62b9c57586d30cbe293436f864f14051b7e1b996ef0daf0ec455046d395d61a8432f86cf87662a8492c88592b46299235accd7005d037606e802e835706ac01746a1841a2b9c3d489bd15d61a8435a821914051ad6350841914064aa452646a18e8a1a84a5194a50d6a2afc1b98ad5278e2b2a35fc373278d1ad6a988ae28d43084c3508ae3157e143c52646a1957e5a7c526469f86e237b234ac3b129b1197e1068abe8c9f1edc740462da8f600aa301d5f514c918063cf84768bfb46cc5c7417b8cfe0b02008c01102f50e460088390835700440d545f9802245322f9c011146117ae0088c5e821b004408645e380224a9a07fc01101fd111e00884468b6f004449c45ab802231022c2c01123ad15de00891968ac7004461745418022365a297c0111c6d14260088db48a07004450344e5802234d2250c0111435127e00893ca88fb0044815447780221afa23ac0110bc511760089110889b004499b442d80223af2213c0111e510f7e0088ed4863f004418f43dd802257a21edc0112cd50f4e008956e87a300446dd43b7802216121d5c011239d0e5600886ce86f300449434377802249721b6c01124350d6600891368627004489d42e3802223c2161c01122710b0600886028057004401542bda66a516c5f042b18b3e572a0bbc01102ed0ab630d801e8547303c133422f984201c2115c2a3005d089e52a8491146d02fe00885310a5601ac8e780bf00550886b2e8bcd13c508763d7911a843736648af8cb8842f0b1c0a04211a6324df20fcd4c5005d07c6106894b074a24da089c23704720e4c1d6894481c311dc0174029857a00ba012c0c708e9007e2be94e4802f004411b940e8023301c2f585f30022197c00b85f90d3a25ac4ab868b22ae2552008cc3b0021005e00885a72eba083407085b707be13941ee80170a9e1d048918c07223222d408987a9043e1e4422e4017802e007c4b480112eba24942a680e107ba11f43539619115a) (ReplayFast.packedGroup 6 0x8341c087a700521c1c164895b04560bc20bec6990b4a121c2c387a70e5e16d4014895d02fa06040a9854f234e17724aec20d07022c1c4ae822b2c111f2634c85a5090e161c106838114461e9c39785b50aaa253c32e802912ca2c1c8f387c9233a4bf4115920105e258244d889f700f615724b2c20d0702060439e8f2f045648023d3c5a50b6a46c434c88930f4e122c243801f0566324cac78587190225942aa894e92cb08341c0895d073258224aeca230e7a02845cc8ead12ab2724516494f888210f497e853322a9235e46988d6928f35543bd8d5c85d716242c382eb12b90966765877b1d91048612c8ee71e1e048482a48cf80c6005a2ebc8cf0bae3b340968f028baf049c5d045d3929e3e4478581231cc90bbe3a28da0848345042eb8c24824b0494128824105dd06962e681a50ba525064f6837306f1230e9d68a8a8f1b2504527477d831a1534b8b92e685df0bbc724466593e208644d5455b9f223e542328f8e86f34d8453041efadde156c466409f8d9a027c6ad91e50cca230c3c686650d9a027c25584590af612b4209965923ca356c3ca8379030e1e54366809f1ab64794b2c84ad082612ac2bd84590cca1e341bc8449080a1df410c894712aa27e450281ef13fd251e4aa89fa8efb1b3404f96590f2a356c8f284ad082612ac2bd84590cca1e341bc8077089210143be8ad715a222761d986d706e229723bec77d074208ac553477d8efa26fc57284c90a920f8c9848d048efb0e8411581ef15590de611b90051d060de43be895524cd1e3633286cd013e0a843d291e5095611242bd84ad0826101429096591ab61e5455b8ac1156a320c52081ef0f1a2aea0f7c5490e8a1d942d885a109be34144488ec1113a22640f79334918734ec10780a08f1b40148c646658f2a1b3404f9659095a12ac8f282a10f4a199410982190286356c20984590f1a230c1b8877d128e27e450285490cae1d947e24947a4fa2b346f489648f1b0864109878d128e1df63be89ea928f08dc4aa89fb13f22814ae683a5121627c48958d05128e27fa4aac3a112aa25961158ab292ab0e841b9850f07665bbc1158aac928f0de45c248c3958229044fb88e904562a923c6ca1116ae2bcc47488c28ccb1b3404f82a10f4a59646ad8665279a1e32332c6cd013e0a843d296591ab619943c648c384562cf23c6c9b1156e2ad448f8a588ccb1b3404f96591ab61e543c6894726c2230c33286d7123f01fc5b7478d8d9a027c25584590af612b429096590f2a1e3448f8947990608ac587491f813e356c3ca85e1118509860df920f065e0982461c9b3134e26fc2a486570eca4b623c6d62f045639da36bd6ef15ad1996b778acc8bc304940a882ef12aa39221fdc1510607392c0938e8e824b049448f42f38e6a4c7a0c3c9471491045672b8e5b04d2395204fc22b041a027c08b8109017a1b3408a81870e0e0b14179837f05ea1a9446a970f27790bd6106821e85e71c2416287070aae0bcc2e482f50e82574488b841116590bd6162962f17ce1e3487895290026570c61a935f2aa90bce2ab88b50b9e2f9c878857b2bc1061e08a822b041a027c08b82c7021203ac36685b50d0e1a5c8f781870e0244d44438c3525e619949af84110d8a53ac2bd858706fe50ac2e94187841a1e5412d86dd030e0bcc17a88c9038a1a941fd83030bb31b5c55d43fb937e0ac44dc430385b63e3217aca5714ce565451b42f3841a256c17993cd14b10bce7779053212a04b44d34187841a0dfc4ad88d7200e3bbc84b9053212a3d0c0968186822b08341158795022e096c04f82c70212045407586cd06f60bcc3838cad14a6295452b94d7146d0bce05e82f5058a0fec17985552ba246f2179c2c5041a0dec61a866506061044179874101c50fee17a82c50e1208341bd85e90cba186430d83031ac60c04179801707f6155c0cc81d50f1a172488b43fb841a0dec51190072d863a8484c90952126270c4c542f5841a1a648f78701110e1a5c89a837b07f61994362857b0b9a155c51180a105e90bce10682c500920c34900409f822e0b1c08481150d9a1e5436e82f304560ad438487070f4a0acc5c885e1094e15ec2c3858f04b6027c1bd96ab23625ab40278b072b861cf417a93cd17323adc81790cb2322418a04fc2b3017a08dc1248017013e14940cc821f0b9d027e04f85232a5e1c5c38f92f30b9e0f740af8d0f1b3d027e2da8539228a172c2aa8557277e027c1bf82f50bb2326c46b92af133d0bd67778ea105ea42522f0c5b50a4214d4293840b0bb90bd64f3909285e7188c46142a1895a450c255400b907645d417982f5001617841504961816601b4015495f87560e6a120c955048209424aece1f1c3a164a4abc51d23a125561208e3c82f718e40bd47d9820a1f624a3c72b0a7e28f4ad383a111d628fc7608cfb2b8a293a4a0c373128e250452492692ddd251e525926913951df61de8a4f06e6068c111821f0efa29244a0c54f0b46158451e477d8b3e25d447f83a10d4e1a1c3be8a3e844f089c531493d8c32177249cc063258924de3908776850b24dc14582851fed24de803828120a524d620b809e92670db43ce4931a0da107c83b492d84fa3a52495c41f0c124622492cad11372133425b8bf081132b0455b8abd01122ae2177c12702423902092c12505dd247e769812f1d9d)))) (q (q (ReplayFast.packedGroup 6 0x8ac17c82fb10e20b54085937d2c5e548c15d41af842a0ef417889ff153a1d148ad93350eca15340c882bd121a4b644539229108a5a741a8872505da1ab40b084ef035d0bc610a915b2ddd08560ed83ad076227cc54e8a9306e616843a2872b1b4223fc1e084650d0e1b9483a41db8f06028c0ed8ad103de27ec1b986d707622a620f7c7830aae07bc107889d148907be0068a451532066c1d881ee83b71a9405181db13f6086410789b5148a0eccae6891310c257d452e41db8146153c2d185611531065636682a081db23341df94768147076c189819501da028c3b289b105e2085439589a526ce26b20edc19506260c84076818d0e8a169444b928b03b62a92190c5a5112e06541908abb2eae2902190c5a5112e0654190969114810c86275872e862706543bf82bf841a2b020cac77f0146065407681a3057e26fa0cac77f0f461dfc07681a3057d03b610680ed062606541d081db13e906560ca8313841a03b4051877f0b6a55d47fd89a5137e0eccae683a5121a26ac45391fd0e8a0c4c4dc96ef06e2269a189c91501ca26cc2a487570cae269a0cac0a3133503b605189f72aea26c2051c0ed267e028c07682151ff622d4292930f02364884050819485730e845568ab313ea0dccb774195832a0de415c8150832b0e845538aab1c7627d20bec3a1152627d42b08ab281b7036c55c40a381da028c0ca82151ff6046c1bf834d11ae02841fd40a38aaa03b47fd811b0b6a1a640be829301461e848f3847b08aa1cd41ed40a38efe03b410a8ffb02fa1a64444884b02360a4c226930d0aaa065405186ff26c6442c16b8dcf02fe0c84a5c86ac814703b47fd817d0d322224425811b052611340ca80a3238a0822051c6990e0e1b1c3bf80ed042a3fec0be88891096046c149844d0aaa06542d285b506fe10244a783ef0d820c4c05182e2862714cca5c871f06260d0c0f092cc88f7138c70583ed129d10261bf88d72bcd0c4e21e847b06250de65a589f6832b03b47fd817d0d3207f408d85a50b6a0a4c0ca85cd261a1c245fd870d0a3a19f41658c350bd506560768ffb0d3212941bc834d267e054407682151ff6065425e82b90efe125415f89fc832b03b43bf82151ff60ae424a819513f10de62e58775100e046c07681fd0efe08547fd817d0d32129414984090bba037c42585a50b6a04449be8f090942164c22a847b087e110429983db11960bf4367931900520cec1638be52d860de2403c0ed042a3fec46b47758d32163400f811b01da07f43bf8ffb02fa1294149840929d216242e581ff0b4a16d43ba85ef0cf6200c21783128ffb1dec75447f3878a28a43d247cb85121e961e28a588eeb1a642c696bf003e046c07681fd0efe08547fd817d094a0a4c204858903fe16d43bb8937269e1c7489f8707059a0b2c1bf88d712fe1e943ba903714ad1dd609790ab0eea42523d2cead1d1e3a843bac3c11895102634c84090ee6007c3ba83db07de1b04383440990960e641cb8c1f05561022252d3770949102617d84088bbb03b410a8ffb02fa1774124823326fa1a8446b87a5248204ac09490548f4b094491a8e428bbb1a6416244098aaa0f6ca88434d8236304a15ccab9097a2ad210ac2152d0503b6076811b013e36141068699081200a41a685a508a61f2c06f82b909c61a6488b86290aae16d469486cd0a6a17744014409823616940d2434d8f4a1b3410f88d481db16f408d820d01da1dfc5278a4101ce155c45a8a3d24d233ec48988612b460d32076c0ed01de1dfc3f984092b5256448b2880710b2244cad18cfb14cd1fce07680ef0efe2b043b28d171529102607680ef0efe2a8c9348de710b257d452a43bbabea294a076ca9b0efe2b7c1dd85a50dba4cd4489886101da27f47c18ab92bea297a076c3bb266a2444402890d2452229c3a58765032e16cc2a6836526ce345c67f96770efa2cac39480ed08111e9e32693f681cf039c902477faeda2eca397c77f230a1cba24ac4950f470e840ed8ab2892b1e8c502849514cd1e8e5028a670f4e028456687f3226a1e8a3f9c0a10b4a1a6444d87fd0e5e172c0d491848f4f0ef498783a10d32212c5599377094a1e9c0ed821e8f4f2acc4b6849f83ca158a24ac9bf00f60dcc4df82db077a24ba15fc7a7032b0afc0ca82bf092a4c3405042bf857e5d820cac6990a9a05f424f836f074206544d7894500f60b6c99f81511d2e3a3c55588890ef61fcc74c849706760cbc1088e48832b05f424f884b0d3207944a08915032925061b783bd00f60b6c497c37f1d1d127e49783a114ae079434c884b032b07e40ca844d05f2127a15fc79f057d1e9e3c687a70766143c4a047a7a4fa1e32073c0e70f19125634c93770f3e0afc04c801b003a01941d0849508fa295a24ac47d0eca26bc16d881515250afe15f872e87ef3cbc583873c85e31e94976417d8f4e1a640be82c485df3cbc679818102ae543a0bec7a7041a1cbc178879f0702288c0be83e107ee0fb40c0873d1e5e2a2c1778a9087ef1e9c39783f7092a45cc4cd8081136512563d3872f18260fde3d3872f014205f4106838114461a6475484950a9e1a941fb821f12ba294c1d28a5892bb306c2da80df109607c422685dd0f933a9c6868e74892b1cf43bd8eac85e30e0489a930d03021cf40508f2f135627c424a8a5282fb1f2406f817d0d32) (q (ReplayFast.packedGroup 6 0x5b5ca8584d921390ae60c28a3b092229fa0b2c165151e2a440c28a3b1bf2294a0b2ca9105722a3403080db150a028c54384c9030a28ec15e83b325c22a2404f913515163bd40b242b9952206144e68a3a830b0bc40c28a8f05720af45a942b985b22a3453f82b90e4a020a15cca7f05b22a3418082b915161cac04142b9857207c41de80ff24010c06aa482d9151a06145478a7f03e227c41be966f2a6a42ec548877b216e1a5c23b42d985720ef4bab96fd15161cf4511837d0e5642ea15ec0b52c010ae64d5960905722a440c28a8f14fe0794404822b0ec6238c9cd8bf71d7e2a2400994db12224754b508a8d01b6028c10794b701d90ae626e88092c1d061616c8a8d057227c453f82bd030a2a4215ec2b913e20b645468a7f0a8e0af42d688b910c213744048a8107524ac452942bd8996135c26884bf150e0af44d542d985b22a2469d89ab05c20ae44f88a7f26de2d8454842d9857227c453f82d91356483454882f189ba2024b0442d9ae5a582215eca8524862a2215cd60f0dba29fc1de96dd289e32cc3db80eb13562a245468d6f15220ac678e82cb0439036e05a913501b50a7e0c58300802308dc008424f8616204a10ac59f0d1103fe65780fe83df12f42b641dd849e0aea0edc20d2ded06e609d970e835f00fc7e741ab846a25820bdc23702f5065694881f08313389c0f8418784721c6c160417d84ea18ca0b4c4b707c605a4094812310f611ba0b2d00d21a6031caf2818881db03b4073c061023602d43c180e7023b045c0ca40ed81b6018405180ed023a059456184070e8a34fc54c416582ca2b1c1b996ef07622a5a0b2c4070e8a0dcc69f93c7153904764ff89fb13f20f8c29e811d1a0903b606d80a3158a2b6456789fd0e8a1afa06dc061023602d41de9255294615f40be80ed043e059440480da81db0e940c380b52946083c0be86dd02ca2b645238a89076603b20c4d3bf0161061e05181ef15a105f605a94a300c2028c0be820f0eca124c0c384b7153259d45224187823641dc1e290ad038a3b14a76812317ea271478f417d816a49542be94a300c2046c1de821f1012028c05a806129460ef408d821f24aa05f43c182b882fb15f41d6817d10122aa20bec4b7078241da0b2c0b519c1047644a8429112a220444881b307c61674ae9811d1181044e1d08aa680c302d43c1806102265bf467e81638f1a27aa089c061134a02d4954899b06e6044c4dc85a30a9e15844d64113adde0ec44d64061822601841d980b5226a5bf43c195cf225d044e030899b022601844cd80a3136a0ecc05a86dd2b9a243445381630b464c7c92a872513661524ad389ac82c703b44dc40618e8a0ecc6f888eb1bc619341b9818d0fe254540b28077016a44d493e85b10e161a9c78d890d122220143be967125ce10141eb8061083a0774a55895102c62b1a0b4c873023e21e20b2c18d076637c4a2f41378d821174383411188ba06aa05ac0b5014604440be81370d4a155c2d18e1302f2083c0b4816503122e0c8458b0710aa0bcc93493cd1e7e1b040d78199030e074a0d7d3cd21360ef42d583091ace54a400b908901b63bbc81d86b3053d06260bc82f30b46155c66894b728ea0cfa05ac111026e384c0be86a5041e028c2ab85a302f205a40b281b9038a215417984e30f0616d405a809f01861a0415282a70b2607ac160801303124c9a05ac111026e05f435287830146155c2d18e1302f24c7c0b48165067206e458382f309c616d415d8bf52c5e02e4a9480b52af61ddc33e82d882d3008c11982372c5e0aea0b2c1db0b421d94088817d026e1a94107931f0e4a168c2718557014616d493481652a4653cc99a890b1ca61e040b48687037202c441c809f01860e3a0b4c5a30aae548c6d885a1263e1c9470984e3014616d449e81690dfa205a0b2c11102fa04dc2da80a30f06155c2d182f312860594352817910aa138c99383ab005606bc206865b088a06dc0c341af86b2116c1604189a906480a0c3c111026e05f4352820f24d2076c2d0876502f22c1c98f872505e61e0c0518ca72aba1d0c3a8933302d3242c72987810d0e1c1a0b2c179001e0064993915d011e53eca4d414d8afa319a09bc111026e1edc088817d026e053436e81db01da39da0a6c783077a1edc5f24137826e0ecc0c3413782fa04440ed83bd0dba4cd4489886101da2924b7b8b7681db1d9499a890b121e1f9448688a722561d141858557034616c426f853f01da1cacb7782b102ca118468295eb02c20d5c1b883c50d1a05341f2846508d605a43f788a50cb218c428d81892da2074c10c8077026e269a0bec1110f060e840be95fd074a2a043db8a3b076655249d6417d8222155c2d185cf074a0444107817d14760eccae6891310c20eea0bec1110227155c0d183a50cca003451d85cf0afe4c42088c11302221e0c1de8a23074a29fc1d888c30b46153c2b04113a4ce04460d7811102265d5c4f583a113ea248c3b2822b13e6456c57d92251f76345c17681d904ae03ac0be41138222044c1d889f2822704444cd933512262184afa89ec822306bc2a785a30f06044c088850f0f1905f61cd82d30ee621c2089c78302f904460888d5303f208ac17d887105a904466a981af0226044408583dd0e4a1d1490b9334822706bc2a785a30f060ef405183b302261e34bab8be503f2) (ReplayFast.packedGroup 6 0x3162043c00b09ce00245f7858b0b1208fa03ac00b00122fbc01884e3277e08cc2738503109e46c410685270a561474222928d0c7e034403a913117f21fcc69c8c511b4e09dc7f740758662021a004c00b041a014c27193bf0b1616242c384e90af205b406e81832ada002403a817f04521ccc6558c0319c633b409781a70512267203ac0090016138c0c1956d02da4efc11984e90be6037410680530b1614ac28e81d5044a0cf427485270a564df403a40098016138c0c1956d02da0acc9df823301ba46c410680530c52162c2c484e701463dfc17589571dbe0cc41cd84092dd209148b7894704e6299400486ef24be258c1f48dea85d7138c274817f05d60d0a19ec1ab04110bae2c5858909ce08fe274822d87320c220c1c00b02da138c9df823309d217cc06e820d08be162c29581832226019c04784610b1616242c385790e66336c63f8ce319f233b413888d082db08fc005404f80021bc4632400b88b6002c19e804f2dd2116c0058337067a013c0b686870b1615e4116828b051209c4175894718e60912116c04f08b608340058331067a0fec2c5858909c608b45a684a5056600c41cd8c4b167a0e246e2422d88b6002c19b833d009e0f140b6c77b1bc1013e22d820d00160cc419e83370b161624271804f00620e6c0b686831c5a368c6ed8dc1078a0e245de404f88b6092c106800b06620cdc02782b51b46376c6e083c5045a136c6aa422d89ce13a4369416d88b6002c198833d066e0fec11984e7052e03340b6822d0c7e117424d422d8a4e147421e416d841a05b40be822d0693181c3d2417d8b12162c14b839b09c6363c6f08dd71b6635041c482750e562d120b6c297019a0834946816d18b237346f08db31a82377c05583d50c221c44338973b105e0e2a0b6c22d02da05f4624422d8b12162c14b839b031f362cb768389152505f62c4858b052e0e6c1e2816d1a7a35246a6838908ce2eea0b6c2710f49021e04380d198b2363c6a08c1b1bbe02ac139838c810f0834068808718a903462c4858b052e0e6c1c480d1078a5bb454940d1967a2e94b76834b0512302a043cd8b182e34f46e18129078a1cfa005c0d108b6021c19c83330616162c2c4816d1b1e32e46cc8d8b007a0ad4018839b001505b6068845b010e0ce4199830b07f6105c106816d006212546c78cb91b32362c6d18c51006a11ac50b8a5d156e21ac1b787ed15ed05b622d808701a20ce4199830b0b16162414b839b1b1e32e46cc816d1b15002e1c4800a82db0e2401e800b841a2a9452b836f06b62bdc00587e881a3116c043833906660c2c20b82330b161624274847b02da00c41cd822d22261a0c1e880d108b600c4106833906660fec0be83891b7237046488dbd1b66119409383c513bd05f622d820d0b12162c199839b06720fec0be83c51b9a374caf38ddb08ca276a0bec2330b12161c2738b3d13b20b7c5df83db18661a12068c683041a03446648cbf197a0e2425f40d18466444c068818f1b7236fc6e08d3d0c1219bc376817c831f083429385290a5614741c4818f193a12fc64a418f87120834a348829107a46ac462818f097e0d246a0418f9bae0d2c6a840d18466444c06881a3085237fc6df8c9d007a0e240c74429841a13642148db289b3083429385290a5614741c484bf1b9a325401e818e897f0f141458b3c831f51a40c78828845b16242c5845b010e0ccc0b6839b006211ec000833918aa31641c483c5041a128459e416d88b600040438627092a30fc0b682b518d905b6630803d082e139c293851d0c1a10f4632817b08ca31c41f3886916d5021e293851d087e021c702816d092a00c43418e2d0c1a334c01e84170466444c65480af105245e41f384651c2d021e0b680870d061dec6d1408782da1a0c043822c892b0fec674422d82da0fec119858709c613a41068683056611ec88983d1137208b49ab85890b0e139c27185270af2147421e83db0d0a1bfc2e689251c350f4604683d0845b08b416d82df17b508b65a882e116e1086e63a80011b55021e3bd808682db116c20b822d02da086c24a800118e905b62718abb1cee138c2c58abb0b1205b400083c518b20cac15a839a82db0e0c2718abb061631446d58cb91b32398c01a886510d645d43f6831702da362c1958d8f06ba2a72250c00118b20a2c1388c6918e6312224ac21b00021252116c3fb09c6128456884a5045a31b2252c4a508d61dec70244a58ef631d2250c45b010e1dec63a80010435125661f84ed18c111ee28e8527087d11be6fd8aba88b7149c28e845b087d1186104821e88b7149c28e96ad087910a614587a4883b1ebc6d7800118f110266d18ddb0f9630b21fdc5870af2121c341848887cb0de40c5815719e60d321ebd26d14090ef61a28ba906990eee63d82d2875b05e4ba5438f851e39ca1bcc3471e5e0d321a8c79b0f32148c2be85d0869b08340b28a82864312cc9834313878e217c180d1d52c310bc61d883c710b2217c76091d529123afa16cc5470fbe59ba15ec3b324b22164ad142b9818653dc01441db86ba496a0c2c4f1267622aa0b2c3bd2402076c4d582b9151e0b840c28a3b02ca137453f9549075e065c3a39669101a21640ec854a857305940c28a3b14fe124454695c52c11076e0c28a3b14fe0ebc15c8a8d02ca13740ed954906fa0e84540822b0726))) (q (ReplayFast.packedGroup 6 0xc160cc83048c13028c3cf80b515ad181e0ce91ae8c0706640b781d288a323c45658add09722b9a113c451044e2ba2228c4911546089e113820d03da4cf2113d3cd044d0c564e58a62844f08349948745076607b41138fcb153e2bec92c8af905da23ac557875f0eb208ac29f8725062a053457084ff1519089e113864d051a195c13a8451012e40c411e8e848bf327342488aa28bd708343d744a1a236128478e446ba14242a42358ef08bc707941cc45dd92c617722efc199005507c611c81f086370c8c18d90088bbb0ddc58f45d19a122aea2d6c4390ccd15b63b68e308ac3499438c87170d850d3e106834f0f3e08341a7943502d9152e1b687aa8a7b4f340ef452f8d961c221a7c34f136101d603a89ba8a53105c57e451d8c32061a28dc99b1376146c4de89ad0e8e166ca9c89a68a3750dc11489b10a1f48e4043417f8f6e05fa188cff90622413a1f4c52907d113c690096090cc5069e67981a689df063497b44ed84fe260c7f64287850e1f22272c253164d13869dd8c8a819f010405980ce89b7484424b97450d7513665b49210815f2bc405744bf8596081a252c0371239017e111805f0451128633f85e2892b19cc6db86da891f17b42fd869d04c111ee29193e286cf03b45728a0506ce293a230d50b03f1077e0ef8a5888a3290c54b84911591035606a84511d65116e06a825108a342f421190c081ab03547588425217d035621080d481ef0be401540f581ea001c07b4283850609fc2474283a0b20a0c7fe41f1868a07c2214cf99084f1dec7ca441da77e4c3c8c2440988ca2b421fdcef108ce321c85143e98a4e139c45f43db837e47fa1ecc20d15662f944e543d59562135cac988b1114e2ac42a2964714ad0f461658562879b240452043c581720304058438d86ee1e721adc20d06f50d3e03089be86970e940b240c18182454218bc34f05290b3e0f8802a84c308cc11b8028842b0d145cb83088327167c6b8403d957e2adc25a8ab88067354c3b88c1f181e1b9c11581f907320bb417d858b007a258c125819309ca1fdc3758705018e04fc36886cb171a5b0411582cf0db208341c182150a461e4cb1a85cd0ff241dc80690db1e3e3a7c82584230066246210acc0f0b7236443fa85cb00e1064e01e86d90ee2303c2dc8193041a2024112821f0aae093411583990b161efc03882ce832708343b88809044a00f43738793034900f63b8822b0732163c404820d1aa6303c8fa852f0a66089410f95c5094e0d2c0c9835b007a08541b18aef062e2eb201ec193041a354c29787711012089410f834b04560e642c791f50a66129cae2874303f21b9c0ec82ed181e0f1413081c5042a0e3474f803d16aa01fc5e7403d879a01fc4c78b151792264401e8bca879b25f44bc8b51169e00f451b43c5841a303c3b882150cce0e349d490a6871b0f345ec84d5179108562998523183e08521adc1930693083454a4215884e0f643308444832708346a9852f0ee22024112821f069608ac1cc858f23ea14cc25395c50e8614dc29181f90dce07646078349153628f49e68aa1098624ec49f82ed007a2a741309021071a295201ec0ef0986167c39593a32892368401e88eb11da45949d7964f276e394ca0286ab0d5e1144270821503250d2611583990b1e129c404820d1aa614bc10f822503b207e41768349148e2934261835f06b623cc8a383c51492167c39593a31b4205841f083d1038a28dc21f929d14850f46524872b183e42ac0e9914f084e19a485343c584c2408451b838d8ca6429a1adcc1f248a51245218a49084e05e41309130869747d43a1877104560e640ec81f905da20244d289b1135a0d260cb83af06be48b488143418bf247ec015433d8bf23092186c30d067e0d3218bc1ef169d0bae5f18ad2855f0dec12242638d9a045c256424587ca3f0c1a6423f846e0abc43342218a4614cc21f92f28437301439e407580ea26fa0efc3631529069e1a0834c814302844aa8150831f295c03d89f483073fd494c901e82ff0e844d7417d8cfe19cc014416d935e03c61d080d1841a26c2067c0630055021e00689a480eb26b4027c3b11395002e0ef876b113e4432004c009010e0ce4195800b09c64efc119858b0b12161c2bc804f0d3200bc33596eb056600c41cd80cf0ef6385c6e28389135e04bc0938245222632a2027c00b0012021c19c832b0c52083427193bf0466162c2c484e9009e213c15980dd0be600c41cd96eb00ea033e6e08e0f071226bc0978127185a444c65040758bbe1bbc30189bd025e36dc58b8244809f021c0048339065601d4271800b277e117c10d877b009e32e46d18c511b1600d45f7803101560e240678263062d013e0048087067201d410d877b00160cac27193bf0466139c0008c3f18da31545f7850300620e2418b918f1056246c63886390c8a31a4624804f04ea2992043d1b1001501d600580530012138c27480f08013002c02984e3277e08cc2738579236208340048bef0d32140c01880750872021c822833101a205f446b81bd2c521ebc1a48dae81a3138c274864502fe15e40de80972c521ebc70d8daf1bca0f1411040878016138c9df823309ce00242818699109e46c410685890a52021c322841d261a1e743d44087801646c42718009109e162c03a8bef006208342c480870736063c25080010f4a) (q (ReplayFast.packedGroup 6 0x1044117845c877708d41204293841a1a0c04d86fd095a12ac208858d0b1e0a4c11a8c37119225dc1d0897a85271174341822e8483232406d422f8a4214cc11780da8137028c04d8041288a1bf41208be717fe0a4c6124241827204fc8f2409ba88a1a5402286fd0d2e0eec0518241089e50f404d938d082612b2227c0a30b46153c2278cd11f79113e2a785a3089e4502120c695008a038437e80a304821a942d181c5036e06f4802920f17064f847b6858f08b21e22120c695008a038437e86970776028ca1e809d00c609021ddc69522961bf415a964d2542042410c83ba8d2b027c15d468d8e8a1cac2cf86898eca32649bf4075841a01d44d8468584c2120c070468185f60e4a004c4e30012461204bc097009d0e0610683808bdb1c6439083428a5b110402741f18bda08cc2ff873903e102865cf80a081cb2c6c0724513a61e013a25dc205261e028225cc20d0d011066ad180da87870b7c06d43158d96218a123c453040f4f840274205841a028c1e1420192b6036a0edc2db01b503f61068418814308340ed8201157e114402785490ca2252c5b08ab9097602840cd820f048e20d45988a950afe0d5c6ba87471576491418a9458814308340ed845116c22ae41008abf009e27dc05089b10426041454a8207040a03f429b92ce814308340ed8201157e013c5b08ab90976046c0504201841a11443ca80a30f3e076c0278ab715722a5410085a32eae144c4d889f700fa1c543f881b326022302100c20d0e8e44a455d95ed0a5a22440c881b313ee2304075820088a311440edc3a103b5114610680db08a2013c54a86850b36195c1b184b918891a1610681db070603e2334c20d11ad18ce6d68c350c7e1874160462f8cae036a25cc4d3097226c4441844688a3076c1d084508b7f23bc35e4451841a114454a865f03b60e0c02787af0e8e03e42788cb10b365abc23a87250bd2092ca754451841a2a540278b6108a2197c0ed838306ae1d1c92288f523aa559c07c454385ba036a223c20d15710c564798161228e2ce466041db8f662a4c3d981db155e013c18a89af088e27d4251c20f048e15fcb144447928a01f49f89513155a2ac42a785a30f3e1804365862e87731354a4c4315841a0c54a27972d2c090ece12482c4862b076c0278aaf062a0cd61068aa4862b0c540519757066a2aa4556884715261d1c9e343159a762aac203854904262ac432884bb1526435c4799147250a01dc22341db841a013c2a1859b03b607b45528ab10b7e194445888a721ae2a4a0f6c20d0b7a23ea0edc20d03da013c0ed89b12d0a22c443b820d16c22ae494e8a5883db1f640f642b18d9619a20f6c20d154a076e3d983a116c22aac02784b90f660e842cd8a9306be4ad46224113819a0aec311869c81cf08341d080f909a22ac2027c3b30226013c07383b315962b34ae2868481ff076c995404f841a039c1d98acd03da290c07f804f0dba2a5c18a83a9154e0ac48e943158766013c4d980ff17fa2b220f6c20d01fe013c0f68225001a0eca07fc3b3062a003425180fe862b290c07383b3159a2d8418a404f877208340278a430832128e1d9811301ce00cc56643b9876603fe3198164809f07b407383b3159a013c08387970ea61b6425140e78772039c1d980ff001a290c97583148773044c1d940e787660ee434481ed041e084c4fc89b30eca0c540738acb05c2205454b468994861a244fc83b31be62a5a344ca43077208644d983b3152e0af615e80da8cdf37e406d43b981fe0eca0a5d39f0772052a1d9c20d156903fe10689530cde2b242cd926f1396335456383b3154e290c02780ff022e474a342cac90d0a124454b4685948607943428753009d1a1610686851486474c08b804e8d0b2b343448c970d091a2634481ed009d1a26566868595922734521467f99f60d740c88694809f0c545648a430a8a013c4fc966f115a22c442188a7245219bc5668a9707421d1c86b8aa71fc20bb448480da8cdf2b244fc966f115a3b0467d8a96809f2a5c3378acd009e2b22337c20d159219bc5638a970aa6066c2a28953158a58ac041863511621c940b288a702f24b9486b83a123e2461c3268aa715860d1c78e80ff243e4d8c259918b058e380406d466f95921cac0418a96862b2b143378a43062a27e43db8112862b2b1c0d18373062a2b3407689750d622b2a337ca43226a19bc33f820d159a1a0605a87a88cff168c27193ed022519be106913501461ea418ac3a10f662a9a114c20d0451036e52a866f0cfe299c1d880db062919be1068a5881b719bc1068a590d0a299c52a8681279a0ec406d80b5213d1a16ae28681841a29545328a5906be19fc3d48a670eca0ec4b77928914c2296c2d192548cff19bc33f87b3146d19fe1068a59001a0e940b283a10066295a06dc20d14b20d5c0518a5d14aa19fc3a38a61245e4f1c52d80db2b8a299a33fc20d0146168c52c837f06f64c7c70983ad067219f41d08a57045600cc40b82bb14ce036c8bb467d8b4658a2337c20d14ae0e8452c466b808201141624669841a4c5c3ce4665841a0dfa331c20d1572130c55f4245a9d60912313c20d027606e459a46118c4e184232cc20d09e118ce10683a5156918c616480288c4f0c941918f488c2340741938f3685d7083417584cd17a108be27385f1045e232202cc41100b1) (ReplayFast.packedGroup 6 0x16e43a7853886330c6c28783191e61143e18d8f4089cb396c47c812b1db1109602983ab09c9107e745841f084a3a22210d049208e108474644418882013c33b86910a1e3a4a348c41f084a3a4233bc4410d22013a0fdc1fb0ced1a468378e95084241a2344d17f2309108e86d842321a519de0fe82e28ceb14ac3e044cd867a13341bd462da2924ada2fdd30d009d17be3328fb08433086403a421dadba3c74165821c8bcf525c06d45dd90921f145f082730e2916a6153801a8ab30dd406d447b80c6011404c44518e02410477b90a5217242b41c8c03908ce4472116c559009d061612586970051059e1608359045905566a9839081fb3e6c7eb86f11fb9006e0be82d50d1217bc2fd85f7005211742af8503030a006c33a817d0576177409d810502aa1e743cc847b0bd6013c5c280fd148a504452441558bde17ec15d8689020a042409d80290bee11742af850308a205540b344518bf617dc01485ef0a0611742f385eb0abe1a9439c80fd148a2924523872b096a3f520c2c451030a157c0be85d688a306142f791df00510616348802882cf11447eb4155a9464d7200dc02902ce13a40aa801b234a015c316401b8bf617dc01485ef0576059c242818508ba1a242af801b009219d40ab895f02a605f40d286af0b5219dc082821302fd19de12d82d1219a327cb5441858bf6059c00d82bb009200a433a815712be055427481610d1219dc0be85f70bde179c06386870b72164c903845d0abe1acc16a8e710bba04ec08291bf0d5e013c07e8a45030a2922359c4f7109d1abe0b9865882cf17ec0be82bb0092059c344c2bb0d122fd401485ef02fa1abc2ee8c8e8d63133c2618ace8d5f0aec3448bf500521a442f780db04ce477c46446898d2600a2316c6750bee37f432c45dd8d262f9a2ebc1a5073d146e7638a1d20310e3e06d8287850e0e3c5c0892d1cf113b67e88fd30dc63e4225fc44d097d060e276818281ab035429645158a8a14fc570450fa0ce108c8374509924206048c085dc8887110c0274451976a2b4c25a8ada883b45ac4ea440b871a087a1fbc33913410da60a285d700e905060a08368842f085c16383699d7201d21a7c5251a250c3e37f91a283db0ddc10f417f964618b20b6c325061d0596352841c806300c41c38dea81e30b149b282ba81cb385402740d18816013a03ac07501a1021e32980da80eb05b40728087137e269403a834f0cde157a072c075010e05fc357899a810f021c1d2803302c9021e043850f137d021e04386891335021e03a817f010d01d603a80d101ca089404340e59376039407881ed135d03960b680d11376114428d83f701d64d2407289b90e56020c4d640e5922a16e407289b52c5622c445388ad036615140cd877101a212cc28a8369135a0594041817912861c946c485088d5f26fc344c1f905da19fc4d645558aaa013a32fd255009d193e16582ba8ae31a640d2455f8abe2934327865f07421ecc558455f8cbe0d2c32f8e81001a00cc327446b8ae2157c9a0910287f71a242d0833c813f0fec235400f813e003a071c04d0589003e071800f0051152e1079628841b08342a546ad841a234a2eec20d0bb9017e106805e8a7b083429e45d9841a17621e6c20d0799077e10681de807b083401e42af841a0aba044c20d01111aae10687f2843b083410e40f9841a03e234ec20d0d591a56106932c8c6708345f5425b841a096a2bdc20d17c913c61068b1288b7083486c444f841a441a209c20d163d0fde10691d2877708344c3437f841a27a2112c20d04490df6106894a84470834111437b841a2af219ec20d156d0bfe10689f6852708344a6422f841a252210fc20d0f55069610687a8830308343d6415f841a290208ec0b50c120dc4af18ae481c7038c00795b281c7003c05186cd013e0334071914108161554b268b6681c7027c366823301c618cc16940e38146003c04f80cd0d9a08cc025833d00420424071400f823a15ec362800f0e021bec4439688823b083400787010b9a148408e8a2f0349003e0079444813708d41198240801f026c0af858d0b1e087c15a800f0822385402780a3230e1e5410682630732096c22d400f843e026c0c08623056a057c22c858f0b1a038437e845d05fe385402780a30f2a330c06d865712fe0d1c19e800f049208bc1494347841a54f400982552d2e0cac6d486ac85ff0bfc12483470036099a17fc20d09e20b0c17f8bdd068f00ac0368c2482bf08340c080e10dfa026c36284a7095614d434b845d06f61644390835909e21a5412480db068e0cdc0af833c86f71b140c080e10dfa12ac22e84a7082614cc04d8e15009e1e54051821f056a08bc66180db0cae0a4c1a3832b06721c8a1a3d63f12fd0a4e10680db069a1cf45cc836b06f642ca117c0b5074a0e841a68ab3049208b617d895e843f1a540c0c6fd045e129c2bd8683052602cc15b80a3043e06042e7813b03722ffcb179265077a163c2c6822c8303026c341821f052602cc70a91770146153c9328181021243c20c0c20d0a9e155c0c0837f068d06061a6818106fa0fda10fc6fd045e129c2c785870af6026c34183bb05260adc34b821f0b96266406d421f841a02cc05185b50b9e04ec0dc8bff2c5e113c29c81ff043e50ac1868c2b17da0de2227c20d0be22e5c38f82c309e108be04d86830776))))) (q (q (q (ReplayFast.packedGroup 6 0x5121fecf89056647bc7a88fa71f46183c371866d024e0ba406e88332aba22a43478fa084ff3e2472e814104fe0acc7a843f5870a0f8e7c48ba701b60a34140828b1cba3d447ce8b79056a3eac3bd8fa6873b0e0c1d083490af60ed43ce94c302bd0cd67df8f5505023e320c7c39702ff0e14028411b81a210fa076c6990f75020e17080830ca64932028c05102fd0246229811a80a32a4c076809100a2021c68d4091866a063c07686dd01222acc02880db24fa020451f855504260af60d285d484b715542e741f5834a44d20c7c05100f6036a076c0ed031e157a076d1350abe02445598051034603b419a41d78a9a229c914942127ea4ab2048c1d70122157c3cf913481230cd42a181f500a202441098a3f1e722a4a0fbd0570dd2429a0fac6a503af02440eb821303ea157c051800f0f3e2aa45558fd70baa12c42aa41f580a22ab439581f506ca2a4a0fac051155a02440eb82130b3e12ec55494110d1615545499105017623b42b38c8483af01445568a3f0b661cac19a83731526349c05d841b0aa902ee39584df0e8e44146938da111d601dc20d83e1073a101421f409180a2068c19a8091147e05240064091866a2d84555805106e6068c04885a5155212dc05d85c90bdd02ee3329158812302442af879f2392148c2e6409180a2179c5494083914e48a405d405193ea020c55781d70abe003c555805115661e7c4a280910d964aa4549856d147e07bc297870b0cb611720ebc9f501062abc04881d71556128c51f80ef066a0b844128a9283af0cd40fa89f515261d1c04381d715521a2c1f1809105c20d7c37c8e0311ca152443080d12cd212b408b8a3e83eb014436c8ab283af27d40418aaf0b4a02442a58a3f03ae2a4c58c833483af27d40418aaf0b4a152c51f8a9303ae0ebc19a41d793ea02440418aaf0b4a152c0288ab303ae2aac51f8a93249e2164bb3833483af034436c874080a327d40418aaf01221e0c549874b00a20af405185a50abe152c51f825b03ea2aac068874122461a9c075878b03ae07da15ecaa9057a0f8e4fa8083155e024426784b70abe003c55542bd8f060af412d83e3034a43221f1c9f501062abc51f8a930122003c3b2967515550af64fa808309462aba028c9f501062abc04882bd041e1a947d68aad15520f8c2648fc900a20ff215ec9f51526024451f82bd06690f66051855e80a3011c0288cc0875301fc26a815081070cd42de808286bb455429c809d08610b6610981050281064606e8074812302440bfc0830669024606d8219012205fa0c7c79f156612e419a417f8d4a2a4c3a38363066a00345568a3f201e516207fc2191f59039e34c855e81230cd40458091128a020c10c80e7033604140bf40e7947e020c10c800c8107020c54940a1881e14e2041caaf07b22abc04189f503220d740508f7b01ce2ab42a8854704522514b0c88b1114e48a42358b3107ea3cd2073c08313ea06441ae8aaf0142063c9814083955e039c1af874701062ab49c09100810715142a986592c3212440418179115e28fc392877b24d6140443e8b6115520f841908aaa81cf2abc050857b1566363420c40a1955e0f6416c89f5155e03fc556859709220d7c3a3872b147e5274a2496170416066c0b088f504ae475407395691556041c05042d981fe2ab4a198aae84af08b404b81ce81ff2abc32c83d9075227d41ae819101fe59bc16c88ad02c2210c235874701061c9434e82ed06a6095c0828dd888d72abc79e8a3e87532abc32c83a9092228fa1d4c1790aa6082c0cd81cf012e036cb15882726e10c4e206843c835b034425640ff8626157c07f85470b7a068cb3786af115a22bc03b8ec110fa33ec55983a9155206b423580c70d6511ae345859b08e652042358aab16c228fa1d4c6af00ee16f40d180dd0d650c4e2af83a906251ace0a18075020a088a189c54706ba150c18943d58212050a07fc55f09ae0b8407f83a907a912a62a883ed09f90bd68aa809882370344254409d8236027204cc11b0131046608d8118810b046c042422582360892114c11b0451052608d82f480eb052403a4145828a01d20a3c14700e9024e0498074811b023403a4097812e01d206ec0dd00e904ee09d80748213042403a4105820a01d2109c21300e904e609c80748203040403a4103820601d2083c10700e9034e069807481b3036403a413f827e01d2045c08b00e9082e10580748123024403a40fb81f601d209ec13d00e9199e2d0939088f704f423d400b8b66002a10ec7b7043912fe11b84be8b3b393429643d1846e0f42177c30b05dd11de3c88476897312e410f43218b320c820b4c59d02d105de6a98176802300442f143db865a0f6a20bc61d2a79027620b809c8803105c20043fd882e0ff2222c4170ccd013e222804e887b10f4027443f887e013a1fac3f5009d0fb61f6804e87e30fc40274435886a013a049c093009d10c6218804e885f10bc027465b8cb6013a1f9c3f3009d0fbe1f7804e8cbb197402744338866013a21dc43b009d10e621c804e886f10dc027408d811a013a047c08f009d025604a804e8aa31544027440f881e013a206c40d009d0f261e482be8d5f59bc2a3819106ba1fea0dac1b50701108e2118ec4862b0c542af46918dba17aa31ac635069119de16381248a1f25fc06d4125824a050e0a180748637) (q (ReplayFast.packedGroup 6 0x395c06582710d06324c72f8e6906721dec73640b7822a02da094c261041a4ce40f6411580ba000437f811f05a102de08f89d300ba02dc34186fb0d3255740008f871dca3f5c7f383911f9902de7f1826716f2053a000c11f000200fc15980b7019738fc72d8075025a399205bc001023e00fc15980b71ece3b5c0948074816f09cc000811f007e0acc02dc4e500e900fe08a803b807609b41398f4e8077047cb828f668003047c02e8001013e00ec290843b007e3dac0e58445010a274c08f805d0e021bfc7b882c51eea3ddc6a780dd1e0212b4aae84971ede1194567403f80ba00ec21d8521000209e40e58445010a00fc134826b0e021bfc1628f5d016e353c06e827d095a0ae201fc05d088a047c02d89d28077000402e803b04de09e41028f4f1f2209ec02d844508723e3c01f8615035e204443683e70ab6119c15b8ed880b701747a7827b0dba1c0437f82c51f2a3e5c336805b08be55742ad405b80ba032c02d803f1e4a3e3c0e0955d0872021406e427b86160c8c1c081c11e49081602e826f000200ec1348f5904f6157c38086ff058a19ac7ae8f5f0cda0814140955d1eae18342328b9d118e228c7128493092e3bfc09c82db05d50a0605b80dd024e3bfc031809d08661d04216811884fb3d7c7ac955d17ce3d5c77f84ab08ca09f2102c6ff1ebe1c047ae8f590f3e1a94102800f2ada3d5c5f384651dfe09f624b8ace84f71ba43778f5f19ee3d7213cc09f25563d4a137c00104d7047c4e9416b816e2dca01dc001023e274c08f8f7100ba047c7b3803b0e0233dc2af86e91eed00ee02e8001013e047c7b58f4b1ece3dd4377855f0dfe3ddc336866519ba336c0e081bb1e46520c191803b1772032c2328f6e813f047c04f8f6704fa3d2a04fc27104d63d3a000c11f0002027c0b58cdb19c609c4676409f800201741598045176e10ec1b48063126a154c2ab956d1936122c1378363013e0cf2137c48b15322a7c262888e84cf047c4c6416b80ba0acc02296ad0002187402b826702d60744467836882d7017449a806502d5099e02e8001008a0acc1b488cf176e0174b5681d1087219a47c58fb51f5e3b747d8860d231107460b7819903a1000602e96ad008a0acc30e84170002099c137843306d2018c46780bd0d4219941a380970b1e5cac08c426f808a09bc0dd8065126909beb5680570c3a05aea418bf282af455449a400199c60004621414f8ef63fa20a3c3871cc1047e02e811f1852017208fc63f18de033e2e9814680bb02bc05281572e0e017408f802880bb02bc05281572e0e266408f82bb00ba0a047a68f590de2157c34c8be71dfe136463b8f5e80bb02944cc805d015e055cb8382bb1f0a3d6c11a8393066a31bc0a783870c8a3cac02882d50646033c17c834c82af09d41348f5a829f055c0e0832d0535047e052899918de191c3228335058e08ac1ce8050814b09e405282b50725029613c80a505660e4a052c14f00ba029413c80cd16f208ac028811f070a308a0a7c0a5015e01740a782170199053e025969707f9029602e80af04f202940b58b7904de09ea052c16b16f209ec02286830c464f5ca9e830b117a0ad40a782751dc63e147d280ab071202920a7cf691dae3d94388814f01560e2417b884122ea1f54426969905b60e9a13cc27900b909ee7bc82751fb509beb1282750ef63dd20b5c16b051a147a0b5cf7304e6399a057c05d1f2602bc13d8f6704de3d3c5bc80451f3205ac19593d7084d05ae02e8f93015e09ec7b3826f1e9e2de47cc816b056a0174057827b1f263d9c1378f4f16f210a20b5cf891efa539c21386830c463b64a9e80ab014a3c92057c05d015e05ac13cc32b06b5070e3bd83391f3102be0578f9300ba26647928f4f064600ec0338ce319ca31bc62985f11f2e05ac0e1830902b60974133c1cb0cc9070e7a7838304563df4a14920b182102be02e80af13320704332417f83f201420b5cf891f1a07e40bf40afaa7a179419b91b1047a31bc1c0921d0386110a02ecf6102d601747c98f8b051e396c022827900ce099c34193d71db20ad47be80ab18a63e5c338829d105a1f54b4c84191e4901760578f6100ba0a2c1448e67008a4f5c18586831dc60ad41948f8488330cc41c94329a39a3efa02ecf61015e1a0c0b58fb31dba017413c82b50652194c64d82e886533e040558831106620ec3e788b72d320e0c1c98bc71e4d05ae0b593211f6609d47b5416b9f2605ac7c542799ec2019c0228099013a08b413c8419015e0b7c2af80450d324f5c116839314320cc40e88535033231bc21e85f10652176c18444199ec201140338099013a08b413c8f8b072628643aa43f58742014213ccf61056a02bc7c9804500ce3e3413c8199058e16aa13cc1d1045601445e383f484cf02bc7c98f8b051e396c13c82671ecd02be20c841b051609d43768f6b08a6097c16682c91e0e326c0578f8088a73d8420d828b00ba011413a8f6b00ce33b467782610132027411684530bca17c412e81990da6033406785aa88a7106c145805d04ea31bc7b5441b9f660a241388e671ee6099e03382670c8a097a20ccfb505163f6212fc25f07c50ff694b828d2c4a3f6a1f1c7070abd0e4e5d3827f8726014208fc2c700a2047c1f18fa4823f09fc7c482c91f523e7c1e0811e84ff09fc06d411f9e0a3e241fe8edb023e) (ReplayFast.packedGroup 6 0x483c2d68669030242d2016c57d014600b401bc0dd01d900b606d8057010a02742a9819d09fe087ca418b790cae14f485a40059d4a00dc20b8eab1d1e1ba42af841b00ba00a40028303058e00b402ec037082e3aac754866d1d1e1ba42af8709000a04b4721830300960acc743805d1cfe18dc05585fd103a20c442b809f05c902ae01b861d1d1e105c755800505b60954185877b1d5a286474e891b07123074415405d85663a1c30e804b016618fc036815500823a8201bce8f000a3a9409683031c86036c143897f0d060b3412f400787ce14b2002c0051d0e00dc75482b5071e3a3c003855f082e3aac3748ea4806f3a3c003855f0dc61bb475584171d4d001e056850f0dba00dc0028e87000e0ad475480ab1c86000c3eb87c32aee1f5441b87cd11463abc74784171d5619b435b805d05d102b605580051d0e19dc0034037800a3a1c00382b51d5202ac72184691d49001e0558e43058a1a640038037061a069c056913310223a8c3ea800308ce3a92003c0ab058a39d474786dd1c8639fcb888eaf0e021bf47538eab0c16107400384a4806f001474380ab058a19e47218e75006e3a3c06488110faa47cc1638e4a819302ac72180371e8605b47538ead0c7e1472056ce750aba069c0d791331d4502ae0028e8705660e3c016863f056e3aa432680dd046e1dec75686191d4a1d64476912b054e0c941608187069a0c3439a81612266589c2048ea2805b5c4406d4005800a105c1c7802d1d5a02ac34187fc8157001420b838f1c8600b47568e8f015602b47288327239a3a82056c3310e5a0d32055c29704fd00b60028417071e00b4754861f000a19cc20b8683208a390c72880ab2d321f3441d850f059a19147258187083251a2016c2970d0e00a43da833304fd00167528eab052e3a3c374855f015a390c15d80cd01561a641c58829105a20ec41e87d510620324b4c82e9005a001401c8e5103ba3a8c899830b06623ab474e83a1181902b67528eab1d1e0a5c20f823b0d063aa412f864d015a0ff409d8e5e815b3aac75286e90ce220bc41d885710620ba417383c11cbe04ec72580ad092e136c07986b905221d246af881e883f0e3c14b8e8f00521ba42af841b8e023aba13fce9d071209fa192ce75064a157428e8eac88330e2474e4417882e1bfc75744179d1e18e4752855f0dde477c75443fd9c963a1c9088eaa87cf107c21043b38abe17ac1cf4385858e31cc092406780ce02621c0c657023a4b6415f436b86d609fa061c0c329ee03321b5c36b16650da611c82371aa601441b4836b870e0e1481c4369847208dc6a98b3300a104ae776812b1d350d562f08142855f0b2c092424f8aaa153c20041b581b60d34127848b23621eec157855f27de06d4396836b0ca617ac0d285a50e9e0d5431c879c86ab0d548598381037e58a2127c34d0bca037c12a82af0be20da40d293ef181e0d6c1274369855e179412a855f036b036c1a693ef1c661cb41b5865321da38e485d863d0c7606d430842af876617c49f7836919260aba1b4c36909150ece363825e873b0a9c99c4205897a08121c9c05f03210e46116855308010da68d882c486c708a401a43559e663d141919016868f04041d5433780962dca19acd9d1b461b846d34277812a09da194c535036e013a187d57b047a023c027430986ee069217cc02b081e067417bd39d009d0bae301843f081e17ca099c7e511c204cc3b086f88573168c2aa8c81124e1cd439b85a90582103432d843c82cf038411586df02ce31bc60c429d8e0a014214dc0d907650a3e05181a4851b155408d428b80660142144c00f0abd0a060828144821b0434048427d87da320213dc3ed160d09e63d9805084ef023c01542738bca17a40884023804600545b980e084e308ac0284117822e02420bac19b08f905060cd8713045a09c4b2181cf02ea2dcc9be814084e302542db426f844a025a136c225006902860ce80a0816f02dc06d426b8cca0d52133c223006908162698ada8397103402741c38aee053e9098118828f149429a843c824f0cf42588446822b04bc093812d1cde4b7c78640cb8dba111204fc6b700bb1e0c25c405b8052120c15d4041870e014201fc40f22aa013a01dc70d0abd00d606d8001823e000403b803b006a01041398f71025e01d406c86832d2e00fc7ba404180ba000401d803500ee016c3418c9303863e5201fc77b1ef100d6000811f006a09cc1448f6a806b000408f8f6704ee3e2a000c001006a00a405b855f00ba00fc18784ed16063e5c3778fde807f000401a8029016e157c02e91a3125100d605b805d088a02dc01f8035023e01742af82df19ee04e4065403f807e1a0c04f80350082017430b80b719ca338c7c58f91022a10ec330863b290604e48aa81bb013104e604b8664822b00fc02e8617006a02dc2af8001023e1354aa8813919bd00fe02e8035016e00fc22280011efa3b64055805d08723e3c7c88467022a0e2c67b8f96822b00e40008f7d015645f201fc05d007e33dc08f80b70abe032e06582711eee1ba47b840cba5463eda01fc05d006a000415d96ad06560e4a01ac0b70abe000408f805d1cb200fc72d8e5705be09c472f84171c9e032c3418e3f015600d406487cd1076051c45b40cb9cb6047c05b855f00ba00fc30e8e690dc646b473540b7823e017405b803f1cb6))) (q (ReplayFast.packedGroup 6 0x27c03180770006014402b800907c2036c32b80ab01ba02b4057801708ae029401785ac814b029406d40af8cae152403b81c7080a10ac43b9147116223ccb15875906e20dea056c5490e8636943ab820b11d623cc47a9165228e4754215962b0a2e0dec7228a4a8157036c31480530cae15241c88057001202748aa87430eae23d48ea968501f1027e031807700ba18a4029800300a2028c07f855f01b6027c200809d09aa195427f92c312721c943a185490c5a0e84223409f81b603fc031805d0c52014c1c8800300ae002411983ed0a26197c21884390a960ca40e281c7037a02ac04f85ed0a060b0433d825e8157028c2af82df00a20c6c320857b0ae20f243a090c50d3e198a04fc0570466027c1a1871f0a060b0422a8593091a035c0ae409f8e2e0ccc9f2408ba0f21dec83e406380c6036c07f862900a60e4400180510116100403f8065000a0dc40ef408b87da144c1d08abb0b8e0d249d98801114e4bba031c06300d3000c1f683e100d1018e031855f0c52014c1c8800300a2100403285eb088a036c39883a10691018e02e862900a60e4402b800904661a64056808b0802019403186030be600ac06080cc811702b405580530d3218a41c88057001208cc05786ff0116013c0668535081e03746a5809f03f60892057c0ad0156014c34c805d00ae18a400482331006196c05791c505660f7c0948402815f015c31480090466164c22a840a815b02ac0298629072208cc01b80af080202b4401865b041902ae34c80ab015a1c22057c17900ca07340e9819b044902b62c880530d32017431483910006015c00482330cf611dc49b934f0eee4aec27f871d080202842f987ba8157014c34c805d0c520e441198709011603341ef836b0656565a045c2b3055d01e6b4b91ba80bb000c2be848108fe16942d3805d00f218a402984010b2a15fc02880cd011655b412f86a70596024407c83a1088e142c0af82a507a1022e066805107c204941d082cb1576200c326912903be35c203cc62900a610041198097019a04941658709043e1e743d8837680d3014407c83a11a022aea02ec62900a6169c20085a508fe120402e8069012e033405e812480d317ac2af80db05be41dc26b84c315b6043c048405d8abe014c06d85a508fe15fc02b800904660174034969706564aec2f5802b0ca643a40ce939c80d318a402985a70802025c1c88057001208cc30182f880bb157c31480530b4e10042d2847f000608cc034801700ba08940de904502de04342f5807880d3157cb4b85eb26d2135c07c405d8c52014c2d384010b4a15fc1c88233002e08940cd81d304ee4aec19985a70c52014c1c885a5002e08940cd81d32ada157c23f85eb0059005e314805307220744055400380ba002402b8003015a005c04580db0abe0b7c4a1823300a600ac057819d0c52014c1c88057001201a420782f6815f09dc2d684d50caa41ba056c1e901ae0aa412980cc811701744a18699011602ac06b82a9019902ae3148053072208cc015819d013e09dc200806524e9027e0e7953d03a9022e05180530d3201743148391002e000c02b8009044a07946a580cd1286022c0e288cf0a7a0482045c19b03ca30f41cb832b03a5017600b80db00ba028c03a405d80ba005c00180db00d201d42898809029101d6114800080d3157c06d82df00fe19542228e9480bb005c042843900ee000c02e855f101201a4037c1490a2501a65a080db05be02ba02ec0a310122d0405b401781ba017400b86990e4d0196b4b953d23e1018e02986290722067427f81790672074a02ec0dd00a608cc0a2814300ba1a6405180cd00c60aa424f8222802f014c1198065068e000c4a1805301ba015c0048253019a040400b406580ba0374001805700a618a40048233015615fc0f281e70756471405f806f0d2601d4111824f0b9a0c2429c405d81b6017409e800080bb0174031c00300a6250c045831e80bb000c02e80dd00c6014c119806500d20aa460f802a80d3257cb3380f680cb015c00480530c5208cc00c808d00ca01a424f84010b4e333c2a0831b049e099a031c0dd00a618a411981e507564714046806500d2022c3498401028a0ddc8a2822280bb0174029823301560eac031808b013d02ae06e80570012000c1298726813f03740a281f500bd017606e800300ae014c31480090466100404684250e4d000e2be87710006017401b809f0006017406e80370c5208cc1ac877100ae014c00480ab29fe10e40c8814300d603ec015894300bd02ae3b8805d006e0604001855f0c5208cc1ac840d07da02ac34483928157025c02f80fc80bb18a4119835900061dc402e86990146196c10f870c80bb000c3b8857d00ba027e0d2865e80bb01743b881810abe18a41198359000610341f687730b1a0edc21c84a725f201e606d82df00f24da4040c4d709862b6a03cc68302560a6202ec7710302157c06d82df257100b606d865321d1000e2c880530c5208cc20080db005a000c05183d3006e01fc1028250800718a40298401005a11143b880db0abe195402e81a501b6117c1858ec7211e01fc03c808101ba3bf400187d10fd62bdc7a3953d02f21ab485a405d8ee215f41958333066213fc90786690302111485a402d8c52014c20080db04660d643b8857d001200b42af865503f20cac199833109fe) (q (ReplayFast.packedGroup 6 0x192c20683ff00b61a647d685eb0b0a04da026c01501b603cc00185a9009a2834464895b00b219941c881c1037601ac27181f107d101ae29c835d0862328c1ff81092cb10166079835b0cca07045cb82c101c256343428be6809b000c00a804d0abe03cc2d4823501ee175a026c0f3002a097c3858699236a0ffc2a88059009a16d42dc821e80b314cc637804e809b005412f869901e646d41ff8551000616a411a82c109ce01c200ac0db01e6000c2d48059002a0134aae91b507fe138c03580cf046a0b04071814b0a620d3a0a5c4e30806015c1ad870e81c71c7c38b83bd034e13dc33284ff06b5033e2178435000616a45ba862b16c6098401482a502962dd429b80cf0142177a067c6690cca060c002406b802a03cc02683ff2aba01aa026c01500b2036c0798003009a2fcc22284010c7e18ec405869909c60b140da80dd00ae081403f80752e2605441c881bb06b90136001805b054a1a1400a805901b603cc2d48435087210bc02680e30cc21a64162870901ba1204106807507be052c2dd8b75058e033a0a5c1ed0a71038e21c806b8006016406d863f0cb617ac315404d89d2139c01582c104ca196c284862a802b016406d80f300060054026804702520b1431587010a11016600180db029a01ac2da80f302ca18fc31e863b01c6016c05185a500b20a942af84450cbe15c416280dd05be0cd40a582d681c7059406d80f3000605b40b7865b0e02038c1ff416f8006036c0358165034a05b6aae8ca482d7196c2af41658006036c07986611772028c0b29135236a04a4315416581e62fcc21a8003029a198405185a90582139c2da8701058a00a402681651b0208ac2e7816b0cb21cd4ac183790e3e06e468982d682d70d6c1798664829b17d411b8261017e2d8c89a406b81e601ac2fa801501c209845f9816516c6197a035c0f3000616a40a6816b00d618fc16086610f3e15b20b5c44501460ffa035c0f3029a10bc03541658902168c8da406b81e6093c00185a906ee218c16882d70b060a94035802b0332054c0ad8665067e19620a6c0030b520ddc02682c50c0239c422283f08297013406e824f038504b627184f922c64fbc02b812d067d04de0d28008825b056ca418186819f0894067412b87460d32094c04d008e043e15d82c706a903de1bb893281e7188430d825e80830e6402040ed87320142064c7170e7103061de82150e3e0c1a05fc029109e0aea05ec217057502de278815e816b0b14014804d02d502be1d0827081570ffc02680f080cb0b241204053857e0cf447e844680670eac161400f8c6a0dea004c70b073e157a001d1b100064efc004800f0b461a940bc920f0e4a18a402983ff0aa200cc02885cd006f0e842e380db0692077c9d98af910020afc453879f2bae157a019c003277e00dc004c00f00a608cc019800900a2250c0ba4009801e00cc11980030c52014c1ff93bf02f20194105819b0aa2015c00481d306560fdc108857f2385002606d93bf0c52014c1ff8551001255740e2830f074213340ef83cb00cd01960cd814104ad00ce01a8003277e003c0bc862900a60ffc2a8823304de036c019864d0ca6157c0e5804f0a664f0c1fb857d00f204da019c0db00ce0dc40558a4b07420144019822b043e089c032905c81571514b1588b1114e1d7ca59809f80660fd2033c37b06921514b1e962a80cb0cac0a683f6805f0cac1fb814d00a1005e92b8050801f000c9df862900a60ffc11d802f01b61ab404f82290292168c03283f72332005c00780ab015e0bfc03d800500ce0f2a057c0db05b64152007c79f001e02b430480b5096e2b7a056c33d096e111a055d0a70872001482a807b05b60bfa00bc55f034a005c7f083f505fd027e06d802f02ca01d2034c701093500be00193bf0c52014c11980db005e01a404f85eb043e029408286cb05ae1f745f782b3070a097a052c2230001027e314805300064efc1ff802f00a2154435282130742168c02882ff02be2df41a44069a26a014406d86ad01f215141d082ff00d211d415f4069ac3222c445388ad1d82166c3a28d6b26da1d7c96d855e805f036c000802f006e088a032c3331c4500de11581f92c92388a017c213089e041422d81a10b55005e03d82df06ea194c2a680170a32019200bc07b05be0dd432983171a55000e017803707da028c2af8017000601441f080db0d5a194c1d08063957644a40c9405d87420bfc0af863302960afa01bc62900a61004017824f0b4a018a017c62900a601a4200801701b6027c27a86ad0cae00bc33280a4805f1494291862900d2005c01a805f005e015c02e8bf30c7200dc3ce40a5a16a42cc2f5877b0d3242ba04fc62900a601a420085a700c7005c06d800300a206a41d082fe80bb0024a47402f86c6005e1198063002e023c21c809707da027c01786830be618a4029839100ae00240cc835d0e86036c03b823b0a2a01742af82df0149017612f870d0f26087a017c063002e10e404b809f00ba18a4029839100ae0024119802f0d3212348e2845508ae09dc95d819905fa0d7416083770c82087c381402f80a6018c00b809707da027c03b86290722015c004823b005e066c1ae874301b6157c16f8515014b194c29e8065852a208c3af402f80c6005c06d8097013e0894000401780ba18a4029840109fe1c941c8806502f2) (ReplayFast.packedGroup 6 0xa2c18d85f705dd0c4600182b50915056e00f91c701d902c6138815b016200a430b839b063a0c421cdc3c3008102c6058868300060acc449801f01d90c761859055063a467483a415b8162037c020839b0d06000c1598893003e056c06d8a1905be41d43bd9070873701041cd83c31ff2415483381af101e214c1d383bf20bd0e6e138805a816302c41cd82b50006224c6bb80ec873709c415d428185020052058c48b000609c405843998aaa10f21c1c5d106f5007636e801c81ff1b7407f41298dba466a06ec0dd0abd02f636e80bc80a304a402840bf817e157a037c06f00a102de1c180b681830e0c06040ab8dba02aa019c03300a10c2636e830887030e042af416782ce014215cc2b90abd0af636e82bc84e709cc2af43978cba157a10ec0510dba08721c9d5a50abd0e46340805081e31b7407841138dba044a1c6c4510abd06160c2855e823b04742af436786ce157a1c5c38324a509161c1824487131b74331438590c6014218ac31500a10ac6158855e86ef12840284375870635b21b2c52f0abd0d762b6855e86b3178c028415d870605721a7c5610abd0d1e230805086870e0c1e643358dba1252199c6dd091d0cc636e846e847f08fc0284327a94e157a192d23900a1098e131855e807b1b7401e406180c2157a14fc383053d0446088855e863f2024028431b90ce014218bc81b0abd03e61c180f8861f3864028417782ee0142151c2a300a100460088050861b4f3c0284307999e01420aac15500a10936126805086071b7431942fb8dba468a17cc3830af50bde585855e85e70e0c27842ef9bfa0142174c82100a10b9e659805085cb1b746c142d98dba104a161d6dd00a10abe36e86b48557309c2af42a98d82157a14cd2d70abd0a5e99f855e852b320c2af42918dba22ea143cc0f00a10a0636e91ac84ff2fdc028426f8dba39f2133c7b700a1099623e805084af1b743f042558dba2482129c6dd0775094622e855e849f487c028423b8dba271a11bcf1d00a108ae36e96c0842f1fd4028421587061ef2108c73b00a107e636e849a83ef0144a1a855e83eb1b749aa41f1986e01420f5c6dd2ab507a62af95c500a1079e36e8e7083cb1b7423c41d58dba4c120e8c6dd2639073e36e913c839b250c02841cb8dba4be20e1c3ab00a1070636e91de837747d402841b5a392157a0d8c35900a106a63b98050834f079c02841a5870607aa0d0c77100a106763cf855e83331bfc2af41938dfa157a0c8c6fb0abd0636365855e830f1b242af418383ca01420c0c6c70abd05d6384855e82df1a5c2af416d8e02157a0b2c39700a1056e1cd805082af0bec0284153a44201420a6c6dd0349052e36e8180828b420c3bd9086826f0d5c06d94b30ca62c240338adb15d24a4c54f412d888e0afc8688348803b0074184915481ff04640a7801d0611038e223837b0b7e559a06ec699013102f62aa83b2814728ac02840798916241421f405985560142021c13f00690106021805901fe037407187b101c2010403b80bd025a000c15a8893008a35dc0798cb507320ad4051855f0d361694028865907420bfc22380db0a9a194c35680790ae20afc519865e80f30ddc4b18079207e0e1c84b412d817a010403b805901ba03fc021864f0576051411582c90426014410083a106ae0bfc0af854d031a06c43f880fda2ca4ecc1a440bd80b2028c2af80ff008600240d2886300a20e8417f834906ca199404380bc8083016405180e30d36037407087b10086050c0208015001235dc1c681a480830b2c3278003112603546bb8041000d016602c80dd04560aec00188931aee0e6202cc12d0212016402180dd01c61a643d880e10d36157c2f580090c9e000c437864301fa17ac2af8223027a047c21184d101f104b602c804301ba038c34c8143028a157c2f58223038a025c29e8fc0825307946bc856280b3036c02180dd01c61a6407082810d36157c10585eb11ce11d41bd82bf05fe166c6b5404381c6185c34c804301b6477c22291ad0c7a18fc00a811f00b2029208fc22d012e10fa079c5790b0e1222021c0e300860ad434c8917117501762aa843e808703fc06e80e101c61a64349861705760a94115805d0cca047c18480ff00863dfc97c80ff00861694352854f22ce4b0c109802b01e604b427e40f3a586153c2d285b509f21ef40a98d77250610548a2404386f20bbc021834d01e64b0c1ee411f8b4a111432f40f396020de202ec0dd057608ac02880e30d3203fc07086930c2e0b640a183d50c9e00546bb838d00b9017e02f803481c7037404cc0990915033e498907e817f1a6438440bd83ee42c204cc003058901c6569824715b501be78e8224809b135403786b0802b000c06d8015009a011c09488c880b3041416b404d802a097c06d80f3000616a402685f100b219243238071017e026414389850cca50ac05e40998006036c00a804d0b52016405f826501e6026421b8391126902fe02b835b2b0d026600a80f301b601342f880030b520164038864704ca19242fa8539019e0aec05f802b01a602640e3811e819f000c36980bf8332054c0ad8665061901c600184e909c61b4c05f40598bea03cc0018a0d1192256c61883e900e2192c02c8157081901c62fa80f300e219940e28fad0cfa46d2038c1ed001101ae385855e80b3071412f80f30006)))) (q (q (ReplayFast.packedGroup 6 0x51c23d820880ab004402084d50ca243041c39048807f009c01f8311000635dc1ac805f0bf6015202fc02701ba010426a93b880ab0044013803f001208cc001848b0d3611d406e811702520c4c116805e807f004400480270c9e009c02080dd18c60aec05f807504e100c6042843705e9009e050806d07b2015406b80df0022009c0018685090605f402d86310596090401885550a2610c41f780790612013433a85768063004403683d9004e120c00180550c62010426a898101b5009e03683d900aa004402080b90d06009c296824109aa0b34040402781721a0c343806d07b2015435380110082117c03b802709aa5484328965f05be433c80988df1fd60faa013c0a100aa02c43c880b900da16d415b8031240e1a6c36a879301ae037c00885550a2600fc0aa80c9004e35e40fe81a48193035c06f80b90d36015405886d500da16d40088555056e00c40508793007e05542898791240e1a0c36c83d903f601340ae8215038a0cd4583821a817301b405880550db202843c983d90b4a16d435380df018e00440208261090e161c22480b900ee03242aa85130732051c01f807b080a111c1c4849d111a1f9c09880eb01de0b8c0af40c980da0f6402a86a70022010426a95210ca215241708447080e4e9205cc06d0b4a121c2c3801107b2015405886d901421e4c2da80d700820354220852d07821354071808105fe094c2a5814e81630284147806c80630f6400880410a4e16242c5839901da135401840a180da0f642d2801100820ee432f408180220104220815102461672036c01100da039c01d821f031a0152036c69101ae037c020807106d211341cd907700ea1354040818b02a604341d28229039a0d3202ac01104be1214341804100aa33343a0852104da173c0268079046a01b203cc201038a0902036c0550022097c073874108221a4c34d800901ee053202ac01104be039c00486910022097c073800904760adc34d80d701be01043e982d105aa06ac036811909d2067ca6d81e1240e172c12e836d0299013603c8040803f5bec1a2401180221994008809100aa007c0b6804d01620f6410f82610332036c020881900fe0282026c0b100aa007c0b68261009a06641ec821f01b601040c181a102ca02e4074807f072d02e60dd814b044102c602a801f02da0984026819907b2087c0208297040a02860b58397041a0e7407b401f80aa0f6400883570c9a007c07380a10e4a1d6447588f51d8247540ba86a726da58ac0c68ae8814301049b4812f0289007e02a801f01ce096200fc0a1045a01541cb816b18720f64038819b0b7602c421f840f01ce0e5c245801f238e03242d383f909520eb405c8171059d03268a7873d0e724aec2ff85f281630fb40648402814301541ec807101b619340588e9a80ab028402a804101b60b7c00883570c9a032c1168035037e04dc2e3827b00c644a41f095d7087e23cc0688447071203bc099413780aa010406d82df06f61a4426b907681430044048c1c50069015602a8fad00e20e8412740558122083c00881c5037e072402080cb03d61a441d283a1069a0c3c0508137021a037c12483f100a902860f58377042e14cc12b409f85160d32048c011008208940e49119029a01ee1d2809f069901e60a48034806f0bfc00689ea8023036c02080a102ee01e41bd84d7006e054403d826d0336004432682df00fe08b409581d302f2058455d83830a761dec46c407982ee01ec01b80a10082155c03c84d50712091c04880d1059610fc001805a80f301ec2d285570b9a00dc050804102a2036c03f807900f6155c01b8011014205dc0a880db0256010403f837d02b60baa0c5c04109ae13542fd837a80f700dc02080db02ee0bfc03d86ad000905de1d08010806f010400880a101b60b7c01b8075808241dc26b84d50bf603e201bc0db008200dc03a801101420b7c042817704fa1ab41d0912920b505de02080a101b60b7c0088565048e1ab41d0838920a900de050801102ee1c9434880cb0b4a00dc12d4177814208ec06d8011032a062c21c8433039e071c31d8691029a0a440e085a50f1e0f140bb41cf89d203cc06b8276838f071c000418b819602820bbc19504ee0a7c0c5834c80f31a4412a81eb0aaa01e40adc61b0501038e6e48040817f4b4402040b1808201fc1ec82db052e081407140a187b2004432680db07420dec2cd85450142170445888a725960d22050c3d906f6013402084c1052e111a026c3d900e10046020804d07b20044136407184da0102008c183009a01c40088189032a07c429480e7003d004602680b107b2037405f8011056608dc10f4011809a0f640588011017e039c050802882970f6400180bf00b6028602c80a08023187430c86170c360f941bc801f0916012400840b1809a18e40c88261063e0ab40d840a1843e07b40dd4071809a05ac174839702d6064413081b1063d013602080b109aa09c40388639009a02842dd818306b2045c00b8589039d02860388041016209c402684d701420dec0a582252b9102860388041016213541388017009a053432f404d808213542dc8237034205fc36c8239002e03b4040858b0b1e069c32f8555009a1e4c05081770be60fc4244407184e20054038869b02b501c602080b109aa09c4261824712b2117c26b80710b4a197c12d814d0342) (q (ReplayFast.packedGroup 6 0x4403b80050046036c1d080ad088e0cf41bd968d003a22b445c8277108606cc3f392bb0a7a0d2403395f3026a0bb43a3851704ea0d4a018c01101b62d84015819d000a008c0c680310a5a08840b5820d0f3900c6102807f1031007e008810b00560674002802304e6092c00f81b916e607240098374803f00442f48005004609cc0c2824b23962dcc1638627002601e430c801e80570044002802303ee00ac0da829908ea0bdc29b859109ba042c101816f04e6092c19381b916e6186400980c0805700440fb8005005608947cd80f907420454ac98349284a057a015c02b031a0d42015c35d000a05242ab8011000a008c0c685cd06ca01ac2be883f04a1007627088c0800f00447f84005806a001c18a802b0692001415f801d28c6057a00ec01d01a6036409d800700a100760038315003a00ac0028143057e0d24a31810502bd00ae002962b1162229c0208007003a0a2c2de821f296615141388185279a1d7c326809b00d60e441544027915e21f445681b31afe57cc353840507c610f434383e10641001601580310432084c0308045004e28141b9803f0a9e168cad48aa325c6216cb34801d0a9a036c33285dd000a23dc3e3403f805600c40308219004e28141b98213008a16cc572801115ae2a8ca59803e804f009c018404580220a2452289eb148e293c2d7819d147a44d41af8747149200fe9e38555017500ee13880cc806301040188a4b153e00ac003803b05162ba201dc783120e087c11340318416001c0c1803103420ac2018cae90056082c50083a5069a1d9454f83b104d500ae015821306f500ae0af837b004e0afc3b2821905fe19a41a4936721fe075c894402783d2001e003802b006200fc326913506ba084c10c802707420afc1b08aba8057001c0188219042606741d08046804f0bcc0b180b6800f0074003803f0482043c09d80d901a6009c02283e2804f0904087804101360634318819305920dac17e82f9005601cc06a4007803a000c013803b056a001c1c380d4804f0044001801d088214b401382190b92172c0958927074244a455d80db0d56465419e4027843e01340088003003a14b4211806b030e009a026c01d033a00fc1d08011000614b419e837b0b420e8c691834d15761cd400180db0a5a4b9427d82fe807f0074020803f01360134154818504960192026c04d003a00fc12f804502850136008801d007e026c02080eb0212041409d8111030200543b4852d07420cf40af8343088e16842d9844b27f6230201fc0110082015c02680fb02020424082813b018603840888273030200c410c803f053605d4015819d0b92172c274838b0b260564a41403f81b61ab400a868702da44d401f85850cca0e32026c04d04c20644ac6404d803a010406d804d03320aa40c2824b059218aa026c04d0c7e0b5a026c0db00620864356821304a205d40ce85c90b961da402683970c26152408e80b7070101560708110809b0b0415382d4808b0adc16a403181b61934018401f837e007a020c34d008a04ac18a804104460d1c008921506ce2aec17f84ef02bd01060bf831f0e420102023c2ff057e23a40af4045825608641a58011062a0d3419e82bf06f616642a285c31162229c0f980da808304145b2817e804f0e84093401d802204f409f8027003a14f4023804d008201a40c9821f0b96086406d805505760b4c58b804518de24d4189405580221a8c13882f9050a425a020d0ad1dee0104852404d8022000c00a955d05760b2410040419e32029c82e892b0072119c85a91b9032231cc50f8bb705a500fe01f816302bd00fe17983a10bb1007629e813f027a009c01f8181008203341648271008e0be400e4047838a1992020c011019a19ac16280e12aba18745f98271054a025c046802b221611b433286692132424c8bd8eee807f04f412f8c7305ad009e09e818d004e0a1c63782d6804f036c0138219012e195c018c3a100cd009e00880db031a04f403b86650062084ca7e83a1067a0bfc1a4844706f616840134031831a02940ce913506ca0d74035834f18e6091415a8392804f12cc8c9401da04e3c548299097024234ca008c011004e00fc2d2804d0aae3eb400e8329006208cc00183111126122c244852d0626115c02281bd0a0609dc8fb81dc806300fc026801d00623eb40de81c506f2169425480270082122c34d821a8083013401f8fad006206f40e28379003a169425483ef043500c600e8027002214b40238014803b017c020801d0752036a00ec01d00be010426a803f009a155c88c8fad037a07141bc831903120d3419f871b006200543128963029900c600e803f009a3eb40e281bd00be010426a8319069a009c2458b071855007601f804d0aae44642d285b50062017c01380410006224c2458d7701e612243d892830d36115c07f8125008a007404e404d8062013200ec03f0b6a017c00e9118808f193c1aa403f80e200c60138055002a000c327803f0b76017c0088041013203843d8805b06aa1a6c18482a50592011c25f867500f200c202fc02701b9015601f80270916039c3488027007e122c073814d004e01542458693007e1a6c07380e106121694244858f0976083c6bb831f002201043ce864f04120e841a481472a260bfa02ac0270b4a12242c784bb041e35dc18f848b01ce004418880550a5a) (ReplayFast.packedGroup 6 0xce419780410a3600ac04e821927b6181c03482a280df036c02f803900420d6c19c851a80d31da41d0802700ae4042020c5890b1636fc0c78dee803f036c02e801e80730244332401f81b600dc02f875900ae0114959801e806f0014013400b8016119c01c9182804703441cc400581b60dc402f8037000a076c00580232bea216c42e88a711c2020400f87250e5a1cac02b834d263e014201bc087001600dc020808301b501061b9877b0eb223dc4308023013500de026800b03b6015c00f88db1d8200dc5028cfb13e500de1d081a1063e052401b4023804600d406d805f00f6008486d4023804619940208005255201bc042806880df00641d7801280d3015c86f4041804201ec01a402381b6017c85690a7004201a41d0807b215200341928057003100160ed80050082036c9e6805f2b2622cc47088b1114e151406780230ebe1a9c3a187450162030a002c00506c609b407c80f0800b00140ed80bd15d100160ed806f15d2001454f406f84e208dc0378694817b1a7c06d4001825a0002055c0bd0001004600080110155014e0088053000101a60088068805b00b4000408381060002043c087000103ce15e80008197032c00040f1843a0002074c0111b35039e00883fa81c7000400880f081c30044089800081bf0004008833281bb0cc4000403d8002004401e40d787ae000206ac0110371033e46c8000819b004456940c9abae0002061c01115ea0002060c6a9000102fe3ae800081770c0c00040b985f6000205ac3cf000102ce000801105c902c616c8000815b22ac00040a78002004415740a58002004413740a19812000204ec2530001026ebb48000813350440004095802208ac000408fad520002044d2b100010216000801103f10206b31800080ff597c000407dac8e000203cc001002207d203ac0010022079a039c1e5000101c600881d5000101b600881d1000101ae0e5800080cf00445f34065800200445074061aa26000202fc6530001017616f800080b70b7400040578d16000202ac01123c60002028c01115a1013600889fa809712d40004049898e0002023c4cb0001011626780008083135c000403f8de60002019c6f5000100c65ca8000805f1344000402b8d220002013c0110679008e37b800080430534000401f8df2000200ec01115ad00660088a448027004454c400b8022000401a86b1001605245b080010022133c00589fb067a0b8456b936f1531002e0008011099e135c5698035041e29140058ad700020044337833c8017000400884d5099e0cf417086b100220cf436c81ad1c222a62002c35f0461000600580110002001426682890159002e00080050032002c223828901a2098c136400b802200640028013003e000415f837d067a112c00e826d02be03bc2c085a10d4e0054005827100425774202805d07320254047839702d600cc176834903be2bea010c01f000200740af82bf1116243c91d834880170afc3a2815f016e002c28885050a1a1e1a00ec01100020cf400c8013000a007448891d500425a341bd4021802200041be8005041e099c0a0812a803b004c00f8001057e00740108266803b000400f8023004e1a9c00e40278022124c0444023802200041bd833d2d1a001200ec01100020cf41bd8013003208b400f82bf06924b4c161821101d630a40134019800a000400c826d052a111c0088001067a00641bd8c8b115a3b04002826d0026007c15f801d01d60b0c010d2d30691006600880050026000419e8289088e008400c802315761a9458381bd123e036a011c1692d9d008600880010512111c19e8005226a41dc0b48aba8027000400282ff002601f40a880850009004e000800506c615541be8013157644d400c82b9069a0e8c1a340198022001400a8003032602d2009c001003e0afc17f85b1002602ec1a440138002156417f40018742001401080db05b60004017800501b60b6c0bf80130032055c1a54019802209c400c816f02fe16d400280230062094415581490c8e08f42ab803f0a7100662c4858b01d9004e13880050052033401580130096006405985aa807f155c2da852b0a6e06dc182818505520aac00a8d13088100c60088271000a008c0c183590b1200c40cf81ff04fe0b540c282a8806300442da800500460824085802b02de0c5c12882a90aaa172c48b8015019d00be008800104e200140118225045216ec16182e703360d64075810b15b616240d4802b062e1f8c116402b802200a419b80cc80434f342a28021060223d2010c545003e008432694b30ebd00860158011004215142de801f006200fc6f682f1043e0e94395905d069a2a74138802e807f076c0024031800a076c008801f154615142de803105f209c410f96330e5641741a6802f15c900ae015802080630044002801f078e217c6c691d52d1a2b5a015c725000a16f400f872d069a0e8410f802b04523752015c00504da004400282710576004c0c2805700460d640cd824f04ca16240d88079047a470444240218a8a007ca59875a80270044010801316e5007e002802b033a09b400f812b0629007e015819d000a00c400f819b06c500c60088005004606342c8818303c607843ce874d0e9e01541288b73009601242d480c104be1864160401f84f2063400a802b033a2d84101837f0412007c08580eb0062))) (q (q (ReplayFast.packedGroup 6 0x4b8c0d08801120600940ec85730b2602cc3c0801308b242a4392834d009232041ee830707e6040c1ca84ac804b000415f960b01d6350a00bc00b0042168c01a8149002e008e392872d09fe0d32010c00f001616841a48abb2252026400b8747004201dc04b8d2705fd008614680e507c21e9a00fc00f0896168402b85490c5e101c43a83e119021c9400ec75711d623b444c8e530ad61e0200bc53d003d002e005800e80031e0c010800f002e015c3c1800105fe00342ab801d041e02dc89a85d8803b1e0c079401780020bfc00885570f06008413880170b99006600785a10e4a0102009c00f00ae168439687808003003c01a8013034608a4111837b008e151c2b488ad1d8206cc00c80db0b321e0c1a4874b017e1d943c2802d0001006600780eb020e02d42234013801e1e0c00980bb00ae014c3468aba8027004c01a81a300322cec0a4401980261e0c08480210541004e353800f0e8a1e0c010805701ce44d48944011801a003e01380110032003c00983af00f6007492c88590112036a008c011004e0014007820b02fe0c7c17681a10046004a008c3a1004d003e013800719350036003802b001a015c85b808501b6017c85a400da79a002e1bd800d0742003400580470b42171407e88ac801b011c003802b215a001c0068025052608bc00882bf001e027a008c5a1008e171445888a7115e394c4568ec10a8a015c0084025805614f47dc40118eca030478891e8801b002c00683a5013e17e2005c0470b42015c2e288af1ca6002c01280110f021d8c18f4011808e001c01591590e5a0d3439280250016001c0159129005200441b14029852608bc2d080470b8a22c445388af1ca622b47608545020a028c16182bf0cd202840608f190fb603d2012c5a1008e17141d088b1114e15141a4807d01b50046972817900060de2005c00b0742057a005c15f0b42011c2e288ad1d82001c01583a5069a572451e828b19f6293a004c6a70375001e004864d000e00e41ab800b00560514041802706f616840238c450691002e06f8009000e00e400580111902483c2a785a30c36000c2e780a7005217341ed8021243205ec1d080590635004600580050012001c1d283a1069a0a6c074829d00160014004861d019600c431e811f0cc9002e004864d000e00e41ab802700ae1684005834d02561cb48778759004223b443e912b1ca61e042b78011157614fc27983232036187405c823f0f710046640854f0b460f840018025014d002e008854f0b46002c01085cc80230c2c003802700ae1684004864d00720d5c55d912900c614fc3ac88ed2256394c27980690f020e9c3b3885122d220f40d791f920360cac848400b804e015c004864d000e00e41ab8c81241e153c2d186a5263e0f8430d800302c20cb405380d505fe0044014946b2432031c0bd887f035a00f423840098012000c06d80070072097c043808b00b6009c3188057206a09a480a4009800e002401c80db001613ac01380572252017c873402d8d4e06b2005c007001200e40058aba8047013433f801c80173204015802c8013001c01c80db00be016c0454007800e188c032808501b600240018683006e00e4015872b0e52017c6408abb01ba002c8374007800e1a9c00a8007010a036c011802b011d008e01b808500723204011872b00a20124025839901a22b62011c03700723204894805b010e02148374007810a00dc3438039000e0adc07186050c421cb41a68033010e02bc011400b807e00bc06d805b1dd6002c834403f81b6016c775846720d1008e01380230b423be401f90131c12433c7068bc10ef2238423180a90ae900ce00280552251001e003872d006d001e15d8085069a001c035803301061102019c005008500be01780cd19021cac0284007810a00dc3438039004e001c03286210066008e0248047007a008c1bd4033804e168402088b311c2021c01f4007804e168415d80c7010a00dc3438039000e0114037803310fa11c43b783e10892112c22380d1095e019c2218551225100ce013804511ba00cc02e80da80df009c022806f10fa237403f406f804e0114056847115760f8402ad2e519020d8a003c0df006e00e402a80270b4201cc22380490576036400380d3021201bc0138049000e0aec0638687015a1dbc55d8449068212bc0b985210a0101ce024844b27a2443c3b74055804e1684042803700720154223803d089600543b7806f90fa22bc0204055840e034403980ab0879010689485c519020dea01bc0db007200dc013805b010a021c83e4037810a168401b868706ae010402d8055057e1d943c08903114e032202ac0c911da394c0348271070a19cc07040418072017c83e403786ae00dc47680c901b500de06f8683056e031c729887d0d0e00dc03480d90082168433380550f0201241f0876300de14b42d4809480df02340e180ec808301e401c80410c5e01bc30b8bf280df009c041907c808300e40378027074a1a0c02086050102020e02d80da81033ffca00906a80831a0c020406f8d0601ae310804080ab1684ade4037806e011402b8666807300e430c872506ae032c035803101b6007c9f7863f067204e431586650056168c10c825a808316a402a40398072036c020835b06722322020c06f0b721994392835701b6017c3ac88ed1ca6007c01c835b0676) (ReplayFast.packedGroup 4 0xf40098669003214cc85490ad212a1e3c3c9831f002a0e1c1cc903d0cf2025200cc00f00020afc01e800700ae002c85480a500ea42ac3108c812251004e003800b00120df441a400980320dec009853302be0d2400082bf0012111c8db830c80130dec202853302be003c00082bf018a46dc45681b300124ed200cc0130692057c00c801d004a007a00ec00f0692004c0af8019000e10142d980d1009218bc01a821905fe19a46e894ac8033003c2d080570e8e10140af81970b66006422380d10a9218bc030809905fe2aec2d1802300390066007815f00020afc70381d90686005a009c00f0692057c0cb800b0b42004c01e8447089600842ab802501de00641da83430ed257643ff84992579006600082bf0342005c12681d9034e0062012c21900690066007844b0e8e065c1be81ef1c0e593c95e82770a0e23ac45686a7009e005432680190ead0086009815f0016007e0078001057e0d2417f803d000e19a401281a100ae42a4038854d088e16843a381970b66005c13880210afe0bbc3bc828b2156096c00f806c804b001c1da93b1048604aa010c00f0896068400b82710afe0764177828b19d6228412d4017834209c40764013801e057c00585a100ae001c00082bf069216e41be802109c6153c2d180170d4a086417f866916fa)) (q (ReplayFast.packedGroup 3 0xe840dd8adf27062a6a003c00701c6185c1c74009801e004400280450432001c09f80090d060adc00640098002020c00780010022001402480070aaa012c02b8e9720b2036c141836f0006046c4fe4005800a003c0008057010641c2002c079000a1a0c2d48095000e0804637838e800b00041d0827100f20384339800501b60e1402d800920e6042401a800100b6001c008821920aa0dbc06b400d803602541c7400b801e001401a821300190016002800080130b4c63783548003003c005800101322aec2a785a30b9e000400580090692083c109806105fd000600082bf00122d84007800700ae002c00082bf0012) (ReplayFast.packedGroup 2 0x7800100220014001804904b615fc2aa83a1002e03ca001c0010012000c1d0803a8007003c0008005008a012400183a5069a04f4046809300f200241d081668007003c00080090022001402280490aaa012c005814301d6001c0018623023610fc0328a470a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41250 : (runProg 6 (evenMask 217) (s41250,get4 s41250 0) p41250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h91 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7433 u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z772,(R (R Z4916 u14 14) u78 78),Z772,Z772⟩,⟨Z1781,Z5964,Z1781,Z1781⟩,⟨(R u113 Z2520 113),Z6638,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z161,Z3675,(R Z7682 u88 88),Z161⟩,⟨Z1002,(R (R Z5116 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1987,(R Z6108 u16 16),Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R Z6800 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1301 u91 91),(R Z5207 u84 84),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2205,(R Z6288 u16 16),Z2205,Z2205⟩,⟨Z2877,(R Z7054 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R Z508 u78 78),(R Z4292 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5484 u22 22),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7322 u16 16),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,(R (R Z7506 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),(R Z4979 u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1850,(R Z6000 u95 95),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6677,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3733,(R Z7748 u104 104),(R Z192 u84 84)⟩,⟨(R Z1068 u23 23),(R (R (R Z5134 u14 14) u78 78) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2020,Z6154,Z2020,Z2020⟩,⟨(R Z2784 u126 126),(R Z6840 u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z357,Z4036,Z357,Z357⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨(R u107 Z2228 107),Z6330,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z7173 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4745,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5639,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6476 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3299,(R Z7346 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R Z7596 u64 64),(R u65 Z62 65)⟩,⟨(R Z905 u22 22),(R (R Z5063 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1886 u104 104),Z6036,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6719 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R (R Z7803 u95 95) u104 104),(R u65 Z237 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5156 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2058,(R Z6202 u95 95),Z2058,Z2058⟩,⟨(R u87 Z2817 87),(R Z6871 u104 104),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4144 u14 14) u78 78) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1355 u94 94),(R Z5365 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2246 43),Z6362,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7251 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z605,(R Z4768 u84 84),Z605,Z605⟩,⟨(R u30 Z1627 30),Z5716,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2457 u16 16),Z6518,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3325,(R (R Z7373 u16 16) u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R (R Z7662 u88 88) u95 95),(R u1 Z101 1)⟩,⟨Z960,(R (R (R Z5082 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6771 u16 16) u95 95),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R (R Z7841 u64 64) u104 104),(R Z294 u78 78)⟩,⟨Z1221,(R (R Z5178 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R (R Z6926 u16 16) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R Z4167 u14 14) u78 78),Z459,Z459⟩,⟨Z1421,(R Z5391 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2300 45),(R Z6398 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7305 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4861,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,Z5791,Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z6562,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3392,(R Z7393 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z7447 u104 104),(R u1 Z9 1)⟩,⟨(R Z776 u95 95),Z4931,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1807,Z5972,Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R Z6653 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z167,Z3683,(R Z7689 u95 95),Z167⟩,⟨Z1006,(R (R Z5120 u14 14) u78 78),Z1006,Z1006⟩,⟨(R Z1991 u104 104),Z6116,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u62 Z2745 62),Z6811,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u87 Z336 87),Z3881,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1306 u91 91),(R Z5248 u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2213 43),Z6296,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7060 u16 16) u95 95),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R Z4422 u91 91),Z512,Z512⟩,⟨(R u30 Z1471 30),(R Z5498 u22 22),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R (R Z7332 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7525 u104 104),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R Z4992 u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1859,Z6010,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6690,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3739,(R Z7755 u104 104),(R u1 Z199 1)⟩,⟨Z1076,(R (R Z5140 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z2044 u104 104),Z6162,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2789,Z6844,Z2789,Z2789⟩⟩,⟨⟨Z365,(R Z4064 u22 22),Z365,Z365⟩,⟨Z1327,(R Z5346 u84 84),Z1327,Z1327⟩,⟨(R u107 Z2233 107),Z6338,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7180 u16 16) u95 95),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1573,(R Z5658 u91 91),Z1573,Z1573⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6484 u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7350 u16 16),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R Z7618 u104 104),(R u65 Z66 65)⟩,⟨Z926,(R (R Z5067 u14 14) u78 78),Z926,Z926⟩,⟨Z1890,Z6046,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z6736 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3811,(R (R (R Z7807 u64 64) u95 95) u104 104),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1187 87),(R (R Z5160 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,Z6214,Z2062,Z2062⟩,⟨Z2821,(R Z6880 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4149 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1361,(R Z5372 u84 84),Z1361,Z1361⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6374,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u43 Z3016 43),(R Z7292 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z610,(R Z4789 u84 84),Z610,Z610⟩,⟨Z1670,Z5754,Z1670,Z1670⟩,⟨Z2477,(R Z6538 u95 95),Z2477,Z2477⟩,⟨Z3353,(R (R Z7377 u16 16) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7668 u88 88),(R u65 Z118 65)⟩,⟨Z990,(R (R (R Z5089 u14 14) u22 22) u78 78),Z990,Z990⟩,⟨Z1959,Z6082,Z1959,Z1959⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6775 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z7845 u64 64),(R Z299 u78 78)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5186 u14 14) u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R (R Z6976 u88 88) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4172 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u60 Z1426 60),(R Z5398 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6406,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7309 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u109 Z664 109),Z4870,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1755,Z5807,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6604 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R (R Z7397 u16 16) u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7452 u64 64),(R u65 Z20 65)⟩,⟨Z811,(R Z4942 u84 84),Z811,Z811⟩,⟨(R u107 Z1827 107),Z5980,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z6660 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3707,Z7728,Z178⟩,⟨Z1013,(R (R Z5126 u14 14) u78 78),Z1013,Z1013⟩,⟨(R Z1995 u104 104),Z6126,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2764,(R Z6822 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z343 87),Z3885,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1312 30),Z5258,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2218 43),Z6308,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),(R (R Z7112 u88 88) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4555,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1510,(R Z5594 u91 91),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z6456 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3239,(R (R (R Z7337 u16 16) u88 88) u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7552 u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5023,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,Z6018,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z6698 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,Z7760,(R u1 Z213 1)⟩,⟨Z1093,(R (R Z5144 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2050,Z6178,Z2050,Z2050⟩,⟨Z2795,(R Z6856 u95 95),Z2795,Z2795⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,(R (R Z5353 u84 84) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2237 107),(R Z6346 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2963 62),(R Z7196 u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4758 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1579,(R Z5671 u91 91),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6492 u64 64) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R (R Z7356 u16 16) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,(R (R Z7642 u64 64) u88 88),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u45 Z1905 45),(R Z6054 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2645 60),Z6754,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3817,(R Z7821 u104 104),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z5166 u14 14) u78 78),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2066,Z6222,Z2066,Z2066⟩,⟨(R u87 Z2828 87),Z6891,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4153 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1383,(R Z5376 u84 84),Z1383,Z1383⟩,⟨(R u107 Z2270 107),Z6382,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7296 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z614,(R Z4794 u84 84),Z614,Z614⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),Z5761,(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨Z2484,(R Z6545 u104 104),Z2484,Z2484⟩,⟨Z3375,(R (R Z7384 u16 16) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7674 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z994,(R (R (R Z5093 u14 14) u22 22) u78 78),Z994,Z994⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6779,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3861,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1267,(R Z5197 u84 84),Z1267,Z1267⟩,⟨Z2177,(R (R Z6264 u16 16) u95 95),Z2177,Z2177⟩,⟨Z2859,Z6994,Z2859,Z2859⟩⟩,⟨⟨Z489,Z4224,Z489,Z489⟩,⟨(R u60 Z1431 60),(R Z5404 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2310 45),(R Z6420 u95 95),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3147 109),(R (R Z7314 u16 16) u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4908 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,Z5838,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6612 u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,Z7406,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7482 u64 64),(R u65 Z24 65)⟩,⟨Z821,(R Z4951 u84 84),Z821,Z821⟩,⟨Z1838,Z5988,Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z6669 u64 64) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3716,(R Z7744 u95 95),(R Z188 u84 84)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5130 u14 14) u78 78) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2008,(R Z6140 u95 95),Z2008,Z2008⟩,⟨Z2776,(R Z6827 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z348,(R Z3988 u84 84),Z348,Z348⟩,⟨(R u30 Z1318 30),Z5281,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2224 43),Z6322,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7136 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4692,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5611,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z6466 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3261 u95 95),(R (R Z7341 u16 16) u88 88),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R Z7587 u64 64),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R Z6026 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6710 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R Z7767 u64 64),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z5150 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2054,(R Z6186 u88 88),Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R (R Z6862 u64 64) u95 95),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z380,(R (R Z4140 u14 14) u78 78),Z380,Z380⟩,⟨Z1348,(R (R Z5358 u84 84) u91 91),Z1348,Z1348⟩,⟨(R u107 Z2241 107),(R Z6354 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7237 u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z597,(R (R Z4762 u14 14) u78 78),Z597,Z597⟩,⟨Z1588,(R Z5701 u91 91),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6506,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3321,(R (R Z7361 u16 16) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7648 u88 88),(R u1 Z89 1)⟩,⟨Z945,(R (R (R Z5078 u14 14) u78 78) u84 84),Z945,Z945⟩,⟨(R u109 Z1931 109),Z6062,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,(R Z6766 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z285,Z3825,(R Z7834 u104 104),Z285⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5172 u14 14) u78 78),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2074,(R Z6236 u16 16),Z2074,Z2074⟩,⟨(R u87 Z2833 87),(R (R Z6920 u16 16) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4162 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u60 Z1417 60),(R Z5382 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2277 107),Z6390,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7301 u16 16) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5770,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),Z6552,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,(R Z7388 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z157,Z3656,(R Z7678 u88 88),Z157⟩,⟨Z998,(R (R (R Z5097 u14 14) u22 22) u78 78),Z998,Z998⟩,⟨Z1975,(R Z6098 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6788,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨Z1286,(R Z5201 u84 84),Z1286,Z1286⟩,⟨Z2201,(R Z6278 u16 16),Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R Z7022 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,(R Z4273 u84 84),Z501,Z501⟩,⟨Z1451,(R (R Z5453 u22 22) u91 91),Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R Z6428 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R Z7318 u16 16),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z750,(R (R Z4912 u14 14) u78 78),Z750,Z750⟩,⟨Z1775,Z5954,Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6624 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R (R Z7428 u88 88) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z7434,(R u1 Z4 1)⟩,⟨(R Z773 u95 95),(R (R Z4917 u14 14) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1782,(R Z5966 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6640,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,Z3677,(R (R Z7684 u64 64) u88 88),Z163⟩,⟨Z1003,(R (R Z5117 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1988,Z6110,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6801,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨(R Z1302 u91 91),(R Z5214 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2206,(R (R Z6289 u16 16) u64 64),Z2206,Z2206⟩,⟨(R Z2887 u104 104),(R (R Z7056 u16 16) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z509,(R (R Z4324 u22 22) u91 91),Z509,Z509⟩,⟨Z1466,(R Z5487 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R (R Z7324 u16 16) u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3515,(R Z7507 u88 88),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),Z4981,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,Z6002,Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6682,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3735,Z7750,(R Z193 u84 84)⟩,⟨(R u87 Z1070 87),(R (R (R Z5137 u14 14) u78 78) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2021,Z6156,Z2021,Z2021⟩,⟨(R Z2785 u126 126),Z6841,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z359,(R (R Z4050 u14 14) u78 78),Z359,Z359⟩,⟨(R u30 Z1324 30),Z5306,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2229 107),Z6332,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7174 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z565,Z4750,Z565,Z565⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5642,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 Z2356 109),(R Z6478 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,(R (R Z7347 u16 16) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7611 u64 64) u95 95),(R u65 Z63 65)⟩,⟨(R Z906 u22 22),(R (R Z5064 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1887,(R Z6038 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z6721,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R (R Z7804 u95 95) u104 104),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),(R (R Z5157 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2059,Z6206,Z2059,Z2059⟩,⟨Z2818,(R Z6872 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4145 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1356 u94 94),(R Z5366 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2247 43),Z6364,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,Z7255,Z2999,Z2999⟩⟩,⟨⟨Z607,(R Z4786 u84 84),Z607,Z607⟩,⟨Z1630,Z5721,Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),Z6522,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,(R (R Z7374 u16 16) u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7665 u88 88) u95 95),(R u65 Z115 65)⟩,⟨(R Z962 u23 23),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1950,Z6076,Z1950,Z1950⟩,⟨(R Z2677 u84 84),(R Z6772 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R (R Z7842 u64 64) u104 104),(R Z295 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5179 u14 14) u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6246 u16 16) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R Z6927 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z463,(R (R Z4168 u14 14) u78 78),Z463,Z463⟩,⟨(R u60 Z1422 60),(R Z5392 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2301 45),(R Z6400 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R Z7306 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),Z4863,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,Z5792,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,(R (R Z7394 u16 16) u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7448,(R u1 Z12 1)⟩,⟨Z808,(R Z4939 u84 84),Z808,Z808⟩,⟨(R u107 Z1815 107),Z5974,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z6654 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z3684,Z7695,Z172⟩,⟨Z1007,(R (R Z5121 u14 14) u78 78),Z1007,Z1007⟩,⟨(R Z1992 u104 104),Z6118,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2748 62),(R Z6812 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1307,(R Z5252 u91 91),Z1307,Z1307⟩,⟨(R u43 Z2214 43),Z6298,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7062 u16 16) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u43 Z516 43),Z4448,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1475 30),(R Z5502 u22 22),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2324 109),(R Z6450 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3236 u64 64),(R (R Z7333 u16 16) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7526,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4996 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,Z6012,Z1861,Z1861⟩,⟨Z2575,Z6692,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7757 u104 104),(R u1 Z200 1)⟩,⟨Z1077,(R (R Z5141 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z2046 u104 104),(R Z6170 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2790,Z6845,Z2790,Z2790⟩⟩,⟨⟨Z366,(R (R Z4124 u14 14) u78 78),Z366,Z366⟩,⟨Z1335,(R Z5348 u84 84),Z1335,Z1335⟩,⟨(R u107 Z2234 107),Z6340,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7183 u16 16),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4755 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1575,(R Z5662 u91 91),Z1575,Z1575⟩,⟨Z2382,(R Z6486 u88 88),Z2382,Z2382⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7351 u16 16),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R (R Z7622 u64 64) u104 104),(R u65 Z67 65)⟩,⟨Z927,(R (R Z5068 u14 14) u78 78),Z927,Z927⟩,⟨(R u45 Z1892 45),Z6048,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z6738,Z2626,Z2626⟩⟩,⟨⟨(R Z270 u22 22),Z3813,(R Z7815 u95 95),(R Z270 u22 22)⟩,⟨(R u87 Z1190 87),(R (R Z5161 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z6216,Z2063,Z2063⟩,⟨(R u87 Z2822 87),(R Z6883 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z406,(R (R Z4150 u14 14) u78 78),Z406,Z406⟩,⟨Z1362,(R Z5373 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2251 43),Z6376,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),(R Z7293 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z611,(R Z4791 u84 84),Z611,Z611⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),Z5755,(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨Z2480,(R Z6540 u95 95),Z2480,Z2480⟩,⟨Z3357,(R Z7381 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R Z7671 u88 88),(R u65 Z125 65)⟩,⟨Z991,(R (R (R (R Z5090 u14 14) u22 22) u78 78) u91 91),Z991,Z991⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨Z2681,(R Z6776 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3858,(R Z7847 u64 64),Z300⟩,⟨(R Z1227 u22 22),(R (R Z5189 u14 14) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2155,(R Z6253 u16 16),Z2155,Z2155⟩,⟨Z2852,(R Z6977 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4176 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1428 60),(R Z5399 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z6410,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3121 45),(R Z7310 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4904 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z6606 u95 95) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3415,(R Z7399 u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7474 u104 104),(R u65 Z21 65)⟩,⟨Z812,(R Z4943 u84 84),Z812,Z812⟩,⟨(R u107 Z1828 107),(R Z5982 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R Z6662 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z180,Z3708,(R Z7741 u95 95),Z180⟩,⟨Z1014,(R (R (R Z5127 u14 14) u78 78) u91 91),Z1014,Z1014⟩,⟨Z1996,Z6130,Z1996,Z1996⟩,⟨Z2770,(R (R Z6823 u88 88) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,⟨(R u30 Z1313 30),Z5267,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2219 43),Z6312,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u49 Z2908 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4592,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5597 u91 91),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z6461 u88 88) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,(R (R Z7338 u16 16) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R (R Z7556 u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5042,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z6020,Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7761,(R u65 Z221 65)⟩,⟨Z1127,(R (R Z5147 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2051,Z6180,Z2051,Z2051⟩,⟨Z2801,(R (R Z6857 u95 95) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4130 u14 14) u22 22) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R (R Z5355 u84 84) u91 91),Z1342,Z1342⟩,⟨(R u107 Z2238 107),(R Z6348 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2965 62),Z7197,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4759 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,(R Z5693 u91 91),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6494,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3318,(R Z7357 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R (R Z7644 u88 88) u95 95),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1918 109),(R Z6056 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2646 60),(R Z6758 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z276,Z3818,(R (R Z7822 u64 64) u104 104),Z276⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5167 u14 14) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2067,Z6226,Z2067,Z2067⟩,⟨Z2830,(R Z6895 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4154 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,(R Z5377 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2272 107),Z6384,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3061 60),(R Z7297 u16 16),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z615,(R Z4795 u84 84),Z615,Z615⟩,⟨(R (R Z1677 u88 88) u94 94),Z5763,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R Z2485 u104 104),(R Z6546 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3376,(R (R Z7385 u16 16) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R (R Z7675 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z995,(R (R (R Z5094 u14 14) u22 22) u78 78),Z995,Z995⟩,⟨Z1967,Z6092,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6781 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3862,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1275,(R Z5198 u84 84),Z1275,Z1275⟩,⟨Z2178,(R (R Z6270 u16 16) u104 104),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z6995 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z495,Z4232,Z495,Z495⟩,⟨(R u60 Z1432 60),(R Z5408 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2311 45),Z6422,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),(R Z7315 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4909 u14 14) u78 78) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,Z5843,Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z6616 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R Z7410 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7484,(R u65 Z25 65)⟩,⟨Z822,(R (R Z4954 u22 22) u91 91),Z822,Z822⟩,⟨Z1841,Z5990,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R (R Z6670 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3718,(R Z7745 u95 95),Z189⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5131 u14 14) u78 78) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2015,(R Z6148 u104 104),Z2015,Z2015⟩,⟨Z2779,(R (R Z6828 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z353,(R Z3992 u22 22),Z353,Z353⟩,⟨(R u30 Z1319 30),Z5286,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2225 43),Z6324,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7152 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4733 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1517 u94 94),Z5619,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6468 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3262 u95 95),(R (R (R Z7342 u16 16) u64 64) u88 88),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R Z7589 u95 95),(R u1 Z43 1)⟩,⟨Z883,(R (R Z5060 u14 14) u78 78),Z883,Z883⟩,⟨Z1883,(R Z6028 u64 64),Z1883,Z1883⟩,⟨(R u113 Z2603 113),(R Z6712 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R Z7768 u64 64),(R u65 Z231 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5151 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2055,(R Z6188 u88 88),Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R Z6863 u104 104),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z381,(R (R (R Z4141 u14 14) u78 78) u91 91),Z381,Z381⟩,⟨Z1349,(R (R Z5362 u84 84) u91 91),Z1349,Z1349⟩,⟨(R u43 Z2243 43),(R Z6356 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7238,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R (R Z4763 u14 14) u78 78),Z599,Z599⟩,⟨Z1591,Z5709,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6508,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,(R (R Z7370 u16 16) u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7650 u88 88),(R u1 Z91 1)⟩,⟨(R Z957 u23 23),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1936 109),Z6064,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2660,(R (R Z6767 u16 16) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z286,Z3826,(R (R Z7836 u64 64) u104 104),Z286⟩,⟨Z1218,(R (R Z5173 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2075,(R Z6238 u16 16),Z2075,Z2075⟩,⟨Z2834,(R Z6921 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4164 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z5384 u84 84),Z1418,Z1418⟩,⟨(R Z2294 u124 124),Z6392,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7302 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4851,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5775,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z6554,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,(R Z7390 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3671,(R Z7679 u88 88),Z158⟩,⟨Z999,(R (R (R Z5098 u14 14) u22 22) u78 78),Z999,Z999⟩,⟨Z1976,(R Z6100 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2718 113),(R Z6792 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3868,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1287,(R Z5202 u84 84),Z1287,Z1287⟩,⟨Z2202,(R Z6280 u16 16),Z2202,Z2202⟩,⟨Z2867,(R (R Z7026 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z505,(R Z4274 u84 84),Z505,Z505⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R Z5456 u22 22),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R (R Z7319 u16 16) u64 64),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z751,(R (R Z4913 u14 14) u78 78),Z751,Z751⟩,⟨Z1778,Z5956,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R (R Z6628 u64 64) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R Z7429 u88 88),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7442,(R u1 Z5 1)⟩,⟨(R Z774 u95 95),(R (R Z4920 u14 14) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1784,(R Z5968 u16 16),Z1784,Z1784⟩,⟨Z2522,Z6646,Z2522,Z2522⟩⟩,⟨⟨Z164,Z3680,(R (R Z7686 u64 64) u88 88),Z164⟩,⟨Z1004,(R (R Z5118 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1989,Z6112,Z1989,Z1989⟩,⟨Z2731,(R Z6805 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z334 87),Z3878,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1304 u91 91),Z5241,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2210 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2888 u88 88),(R Z7057 u16 16),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4336 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1467 30),(R Z5493 u22 22),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),(R Z7327 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7511 u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R Z827 u78 78),Z4985,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1856,(R Z6006 u104 104),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3737,(R Z7753 u64 64),Z194⟩,⟨(R u87 Z1071 87),(R (R Z5138 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,Z6158,Z2022,Z2022⟩,⟨(R Z2786 u126 126),(R Z6842 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z360,(R (R Z4052 u14 14) u78 78),Z360,Z360⟩,⟨(R u30 Z1325 30),(R (R Z5321 u22 22) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2230 107),Z6334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R (R Z7176 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z568,(R (R Z4751 u14 14) u78 78),Z568,Z568⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5653 u91 91),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2357 109),(R Z6480 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,(R Z7348 u16 16),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R Z7612 u104 104),(R u65 Z64 65)⟩,⟨Z907,(R (R Z5065 u14 14) u78 78),Z907,Z907⟩,⟨(R Z1888 u104 104),(R Z6040 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2614 113),(R Z6725 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3800,(R (R Z7805 u95 95) u104 104),Z244⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5158 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2060,Z6208,Z2060,Z2060⟩,⟨Z2819,(R (R Z6873 u64 64) u104 104),Z2819,Z2819⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4146 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1358 u94 94),(R Z5367 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6370 u95 95),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7285,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z608,(R (R Z4787 u84 84) u91 91),Z608,Z608⟩,⟨(R u30 Z1636 30),Z5726,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6526,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,(R (R Z7375 u16 16) u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R (R Z7666 u64 64) u88 88) u95 95),(R u65 Z116 65)⟩,⟨(R u87 Z981 87),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1955,(R Z6078 u104 104),Z1955,Z1955⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6773 u16 16) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3832,Z7843,(R Z297 u78 78)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5182 u14 14) u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6248 u16 16) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R (R Z6931 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨Z474,(R (R Z4169 u14 14) u78 78),Z474,Z474⟩,⟨(R u60 Z1423 60),(R Z5393 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),(R Z6402 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7307 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u109 Z660 109),Z4864,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1749,Z5797,Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7395 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7449,(R u1 Z18 1)⟩,⟨Z809,(R (R Z4940 u84 84) u91 91),Z809,Z809⟩,⟨(R u107 Z1818 107),Z5976,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z6655 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,Z3688,(R (R Z7711 u64 64) u95 95),Z174⟩,⟨Z1008,(R (R Z5122 u14 14) u78 78),Z1008,Z1008⟩,⟨(R Z1993 u104 104),Z6120,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u62 Z2751 62),Z6813,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R u30 Z1308 30),(R Z5253 u91 91),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2216 43),Z6300,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7067 u16 16) u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4492 u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1477,(R Z5592 u91 91),Z1477,Z1477⟩,⟨(R u109 Z2325 109),(R Z6452 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R (R (R Z7335 u16 16) u88 88) u95 95),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7530 u64 64),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z5012,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z6014,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6694,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R (R Z7758 u64 64) u104 104),(R u1 Z206 1)⟩,⟨(R u87 Z1082 87),(R (R Z5142 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2047 u104 104),Z6174,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2792,Z6846,Z2792,Z2792⟩⟩,⟨⟨Z369,(R (R (R Z4125 u14 14) u78 78) u84 84),Z369,Z369⟩,⟨Z1336,(R Z5351 u84 84),Z1336,Z1336⟩,⟨(R u107 Z2235 107),Z6342,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7191,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4756 u14 14) u78 78) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1576,(R Z5663 u91 91),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6488 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3315 u124 124),(R (R Z7354 u16 16) u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,(R Z7633 u88 88),(R u65 Z68 65)⟩,⟨Z928,(R (R Z5069 u14 14) u78 78),Z928,Z928⟩,⟨(R u45 Z1898 45),Z6050,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z6742 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3814,(R (R Z7816 u64 64) u95 95),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1193 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,Z6218,Z2064,Z2064⟩,⟨(R u87 Z2823 87),(R Z6885 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4151 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1365,(R Z5374 u84 84),Z1365,Z1365⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6378 u104 104),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u107 Z3037 107),(R Z7294 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z612,(R Z4792 u84 84),Z612,Z612⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),Z5756,(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R Z2482 u104 104),Z6542,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3372,(R (R Z7382 u16 16) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7672 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z992,(R (R (R Z5091 u14 14) u22 22) u78 78),Z992,Z992⟩,⟨Z1964,Z6086,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z6777 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z305,Z3859,(R Z7848 u64 64),Z305⟩,⟨Z1254,(R Z5195 u84 84),Z1254,Z1254⟩,⟨Z2175,(R Z6254 u16 16),Z2175,Z2175⟩,⟨Z2853,(R (R Z6981 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4186 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1429 60),(R Z5402 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2308 45),Z6412,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3143 109),(R (R Z7312 u16 16) u95 95),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R (R (R Z4905 u14 14) u78 78) u84 84),Z724,Z724⟩,⟨Z1768,Z5819,Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R (R Z6608 u95 95) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z7401,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7479,(R u65 Z22 65)⟩,⟨Z813,(R Z4946 u84 84),Z813,Z813⟩,⟨Z1833,(R Z5984 u88 88),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6664 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3712,(R (R Z7742 u95 95) u104 104),Z182⟩,⟨Z1015,(R (R (R Z5128 u14 14) u78 78) u91 91),Z1015,Z1015⟩,⟨Z2003,Z6132,Z2003,Z2003⟩,⟨Z2772,(R Z6824 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3978 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1314 30),Z5268,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2222 43),(R Z6318 u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2916,(R Z7129 u95 95),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z530 43),Z4596,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5600,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R (R Z6462 u88 88) u95 95),Z2329,Z2329⟩,⟨Z3258,(R (R Z7339 u16 16) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7557,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5053,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,Z6022,Z1877,Z1877⟩,⟨(R u49 Z2587 49),Z6702,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R Z7762 u64 64),(R u65 Z225 65)⟩,⟨Z1128,(R (R Z5148 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨Z2804,(R Z6858 u95 95),Z2804,Z2804⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4132 u14 14) u22 22) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1343,(R (R Z5356 u84 84) u91 91),Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z6350,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2982,Z7200,Z2982,Z2982⟩⟩,⟨⟨Z594,(R (R Z4760 u14 14) u78 78),Z594,Z594⟩,⟨Z1584,(R Z5697 u91 91),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6502 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3319,(R Z7358 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3603,(R (R Z7646 u88 88) u104 104),Z87⟩,⟨(R Z933 u84 84),(R (R (R (R Z5076 u14 14) u78 78) u84 84) u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1924 109),Z6058,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z6764 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z277,Z3820,(R Z7832 u64 64),Z277⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R Z5168 u14 14) u78 78),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2068,Z6228,Z2068,Z2068⟩,⟨(R u87 Z2831 87),(R Z6900 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4156 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1385,(R Z5378 u84 84),Z1385,Z1385⟩,⟨(R u107 Z2273 107),Z6386,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u60 Z3067 60),(R (R Z7299 u16 16) u95 95),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z616,(R Z4798 u84 84),Z616,Z616⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5764,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u104 104),(R Z6548 u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3378,(R (R Z7386 u16 16) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R (R Z7676 u88 88) u104 104),Z139⟩,⟨Z996,(R (R (R Z5095 u14 14) u22 22) u78 78),Z996,Z996⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨(R u113 Z2712 113),Z6783,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3863,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1276,(R Z5199 u84 84),Z1276,Z1276⟩,⟨Z2195,(R (R Z6272 u16 16) u104 104),Z2195,Z2195⟩,⟨(R Z2864 u64 64),Z6997,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4268 u84 84) u91 91),Z499,Z499⟩,⟨(R u60 Z1433 60),(R Z5411 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),Z6424,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),(R Z7316 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4910 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,Z5856,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z6618 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R Z7424 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7488 u64 64),(R u65 Z26 65)⟩,⟨Z823,(R Z4960 u22 22),Z823,Z823⟩,⟨Z1847,Z5992,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3719,(R Z7746 u95 95),(R Z190 u84 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5132 u14 14) u78 78) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2017,Z6150,Z2017,Z2017⟩,⟨(R Z2781 u126 126),Z6829,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨(R u30 Z1320 30),Z5287,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2226 107),(R Z6326 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),(R Z7158 u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4735 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1518 u95 95),Z5632,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2334 45),(R (R Z6470 u88 88) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3263 u95 95),(R Z7343 u16 16),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R Z7591 u104 104),(R u1 Z44 1)⟩,⟨Z898,(R (R (R Z5061 u14 14) u78 78) u91 91),Z898,Z898⟩,⟨(R Z1884 u104 104),Z6032,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2604 113),Z6713,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3769,(R (R Z7797 u95 95) u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5152 u14 14) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2056,Z6190,Z2056,Z2056⟩,⟨(R Z2812 u23 23),(R Z6869 u104 104),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z384,(R (R (R Z4142 u14 14) u78 78) u91 91),Z384,Z384⟩,⟨Z1353,(R Z5363 u84 84),Z1353,Z1353⟩,⟨(R u43 Z2244 43),Z6358,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7246,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z602,(R (R Z4764 u14 14) u78 78),Z602,Z602⟩,⟨Z1625,Z5711,Z1625,Z1625⟩,⟨Z2435,(R Z6510 u104 104),Z2435,Z2435⟩,⟨Z3323,(R (R (R Z7371 u16 16) u95 95) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R (R Z7651 u64 64) u88 88),(R u1 Z92 1)⟩,⟨(R Z958 u23 23),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,(R Z6070 u95 95),Z1939,Z1939⟩,⟨Z2666,(R Z6768 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z289,Z3827,(R Z7837 u104 104),Z289⟩,⟨Z1219,(R (R Z5174 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2102,(R Z6240 u16 16),Z2102,Z2102⟩,⟨Z2840,(R Z6922 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4165 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1419,(R Z5385 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2298 45),Z6394,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3076 60),(R Z7303 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u45 Z633 45),Z4859,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z6556,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R (R Z7391 u16 16) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7680 u88 88),Z159⟩,⟨Z1000,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1000,Z1000⟩,⟨Z1979,Z6102,Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z6794 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨Z1290,(R Z5203 u84 84),Z1290,Z1290⟩,⟨Z2203,(R Z6282 u16 16),Z2203,Z2203⟩,⟨Z2868,(R Z7030 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z506 u78 78),(R Z4275 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R Z5463 u22 22),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R u30 Z3177 30) 62),(R (R Z7320 u16 16) u88 88),(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩,⟨⟨Z752,(R (R Z4914 u14 14) u78 78),Z752,Z752⟩,⟨Z1779,Z5957,Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6630 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7430 u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7445 u95 95),(R u1 Z8 1)⟩,⟨(R Z775 u95 95),(R Z4921 u84 84),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u43 Z1789 43),Z5970,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z6648,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z166,Z3682,(R (R Z7687 u64 64) u88 88),Z166⟩,⟨Z1005,(R (R Z5119 u14 14) u78 78),Z1005,Z1005⟩,⟨(R Z1990 u104 104),Z6114,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2734,Z6808,Z2734,Z2734⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨Z1305,(R Z5247 u91 91),Z1305,Z1305⟩,⟨(R u43 Z2212 43),Z6294,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7058 u16 16),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4352 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1468 30),(R Z5494 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R Z7523 u95 95),(R u65 Z31 65)⟩,⟨Z828,(R Z4991 u91 91),Z828,Z828⟩,⟨Z1858,(R Z6008 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6688 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R Z7754 u104 104),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),(R (R Z5139 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2043 u104 104),Z6160,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨Z363,(R Z4060 u84 84),Z363,Z363⟩,⟨(R u30 Z1326 30),(R Z5342 u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2232 107),Z6336,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7178 u16 16),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z579,(R (R (R Z4752 u14 14) u78 78) u84 84),Z579,Z579⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),(R Z5655 u91 91),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u109 Z2360 109),(R Z6482 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7349 u16 16),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7613,(R u65 Z65 65)⟩,⟨(R Z908 u22 22),(R (R Z5066 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1889 u104 104),Z6044,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2616 113),(R Z6732 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3810,(R (R Z7806 u95 95) u104 104),Z247⟩,⟨(R u87 Z1186 87),(R (R Z5159 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2061,(R Z6210 u104 104),Z2061,Z2061⟩,⟨(R u87 Z2820 87),(R Z6877 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4148 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1359 u94 94),(R Z5368 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6372 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7286 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z609,(R Z4788 u84 84),Z609,Z609⟩,⟨(R (R Z1650 u16 16) u64 64),Z5738,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6529 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3352,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7667 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1956,(R Z6080 u104 104),Z1956,Z1956⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6774 u16 16),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3833,Z7844,(R Z298 u78 78)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5183 u14 14) u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z6972 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z475,(R (R Z4170 u14 14) u78 78),Z475,Z475⟩,⟨Z1425,(R Z5396 u84 84),Z1425,Z1425⟩,⟨(R u45 Z2304 45),(R Z6404 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7308 u16 16) u88 88),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u109 Z663 109),Z4868,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6568 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R (R Z7396 u16 16) u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7451,(R u65 Z19 65)⟩,⟨Z810,(R Z4941 u84 84),Z810,Z810⟩,⟨(R u107 Z1819 107),Z5978,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z6658 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z3694,(R Z7726 u64 64),Z176⟩,⟨Z1009,(R (R Z5123 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1994,(R Z6124 u88 88),Z1994,Z1994⟩,⟨(R Z2757 u22 22),(R Z6819 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z342 87),Z3884,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,(R Z5257 u91 91),Z1309,Z1309⟩,⟨(R u43 Z2217 43),(R Z6304 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2893,(R Z7108 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z521 43),Z4553,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1509,(R Z5593 u91 91),Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R Z6454 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3238,(R (R Z7336 u16 16) u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R Z7544 u95 95),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5013,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z6016,Z1866,Z1866⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3759,Z7759,(R u1 Z211 1)⟩,⟨(R u87 Z1083 87),(R (R Z5143 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2048,Z6176,Z2048,Z2048⟩,⟨Z2793,(R Z6847 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z372,(R (R (R Z4126 u14 14) u78 78) u84 84),Z372,Z372⟩,⟨Z1337,(R (R Z5352 u84 84) u91 91),Z1337,Z1337⟩,⟨(R u107 Z2236 107),Z6344,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z2962 60),Z7192,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z589,(R (R Z4757 u14 14) u78 78),Z589,Z589⟩,⟨Z1578,(R Z5668 u91 91),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6490 u64 64) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7355 u16 16),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3599,(R (R Z7637 u88 88) u104 104),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R (R Z5072 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z1904 45),Z6052,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u60 Z2633 60),(R Z6748 u16 16),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3816,(R Z7818 u104 104),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R Z5165 u14 14) u78 78),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2065,Z6220,Z2065,Z2065⟩,⟨Z2827,(R Z6889 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4152 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z5375 u84 84),Z1371,Z1371⟩,⟨(R u107 Z2269 107),(R Z6380 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),(R (R Z7295 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z613,(R Z4793 u84 84),Z613,Z613⟩,⟨(R (R Z1674 u94 94) u95 95),Z5757,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R Z2483 u104 104),Z6544,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3373,(R (R Z7383 u16 16) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7673 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z993,(R (R (R Z5092 u14 14) u22 22) u78 78),Z993,Z993⟩,⟨Z1965,Z6088,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,Z3860,(R Z7851 u64 64),Z309⟩,⟨Z1255,(R (R Z5196 u84 84) u91 91),Z1255,Z1255⟩,⟨Z2176,(R Z6256 u16 16),Z2176,Z2176⟩,⟨Z2856,(R Z6993 u95 95),Z2856,Z2856⟩⟩,⟨⟨Z488,(R (R Z4188 u14 14) u78 78),Z488,Z488⟩,⟨Z1430,(R Z5403 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2309 45),(R Z6418 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7313 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z736,(R (R (R Z4906 u14 14) u22 22) u78 78),Z736,Z736⟩,⟨Z1769,Z5828,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6610 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3420,(R Z7405 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7481,(R u65 Z23 65)⟩,⟨Z820,(R Z4947 u84 84),Z820,Z820⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z6666 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3713,(R Z7743 u95 95),Z185⟩,⟨Z1042,(R (R (R Z5129 u14 14) u78 78) u91 91),Z1042,Z1042⟩,⟨Z2006,(R Z6138 u95 95),Z2006,Z2006⟩,⟨Z2773,(R Z6825 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z3980 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R Z6320 u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R Z7131 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4624,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5602,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R (R Z6464 u88 88) u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3260 u95 95),(R (R Z7340 u16 16) u88 88),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R Z7568 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,Z6024,Z1878,Z1878⟩,⟨(R u49 Z2588 49),(R Z6708 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R Z7765 u64 64),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5149 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2053,Z6184,Z2053,Z2053⟩,⟨(R Z2809 u23 23),(R Z6861 u95 95),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4138 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1347,(R (R Z5357 u84 84) u91 91),Z1347,Z1347⟩,⟨(R u107 Z2240 107),Z6352,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2992,(R Z7201 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z596,(R (R Z4761 u14 14) u78 78),Z596,Z596⟩,⟨Z1585,(R Z5698 u91 91),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6504 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3320,(R Z7359 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7647 u88 88),Z88⟩,⟨Z936,(R (R (R Z5077 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R u109 Z1925 109),Z6060,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),(R Z6765 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z283,Z3823,(R Z7833 u104 104),Z283⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R Z5171 u14 14) u78 78),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2069,(R Z6230 u64 64),Z2069,Z2069⟩,⟨(R u87 Z2832 87),(R Z6918 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4160 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5381 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2275 107),Z6388,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7300 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z617,(R Z4812 u22 22),Z617,Z617⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5769,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z6550,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3380,(R (R (R Z7387 u16 16) u64 64) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R (R Z7677 u64 64) u88 88) u104 104),Z141⟩,⟨Z997,(R (R (R Z5096 u14 14) u22 22) u78 78),Z997,Z997⟩,⟨Z1969,Z6096,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6787 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3864,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1279,(R Z5200 u84 84),Z1279,Z1279⟩,⟨Z2199,(R Z6276 u16 16),Z2199,Z2199⟩,⟨(R Z2865 u64 64),(R Z7000 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,(R Z4270 u84 84),Z500,Z500⟩,⟨Z1434,(R (R Z5443 u22 22) u91 91),Z1434,Z1434⟩,⟨(R u109 Z2313 109),(R Z6426 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3153 u126 126),(R Z7317 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4911 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,Z5903,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6620 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R (R Z7426 u88 88) u95 95),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R Z7502 u88 88),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),(R Z4961 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1849,(R Z5998 u95 95),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3722,(R (R Z7747 u64 64) u95 95),(R Z191 u84 84)⟩,⟨(R Z1067 u22 22),(R (R (R Z5133 u14 14) u78 78) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2018,Z6152,Z2018,Z2018⟩,⟨(R Z2782 u126 126),(R Z6833 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z356,Z4020,Z356,Z356⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R Z6328 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R (R Z7162 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4741,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1520 30),Z5638,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6472 u88 88) u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3298,(R (R Z7345 u16 16) u95 95),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,Z7592,(R u1 Z45 1)⟩,⟨(R Z904 u22 22),(R (R Z5062 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1885 u104 104),Z6034,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2605 113),(R Z6715 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7798 u95 95),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R Z5153 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2057,Z6194,Z2057,Z2057⟩,⟨Z2815,(R Z6870 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z390,(R (R (R Z4143 u14 14) u78 78) u91 91),Z390,Z390⟩,⟨(R Z1354 u94 94),(R Z5364 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6360,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z2996 u124 124),(R Z7249 u95 95),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z603,(R (R Z4767 u14 14) u78 78),Z603,Z603⟩,⟨(R u30 Z1626 30),Z5713,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2456 u64 64),Z6514,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3324,(R (R Z7372 u16 16) u95 95),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R (R (R Z7661 u88 88) u95 95) u104 104),(R u1 Z100 1)⟩,⟨(R Z959 u23 23),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,(R Z6072 u95 95),Z1943,Z1943⟩,⟨(R Z2675 u124 124),(R Z6769 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z292,Z3828,(R (R Z7839 u64 64) u104 104),Z292⟩,⟨Z1220,(R (R Z5177 u14 14) u78 78),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R Z6924 u16 16) u95 95),Z2841,Z2841⟩⟩,⟨⟨Z455,(R (R Z4166 u14 14) u78 78),Z455,Z455⟩,⟨(R u60 Z1420 60),(R Z5390 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),Z6396,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7304 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4860,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5789,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6558,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3390,(R Z7392 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3674,(R (R Z7681 u64 64) u88 88),Z160⟩,⟨Z1001,(R (R (R Z5115 u14 14) u78 78) u91 91),Z1001,Z1001⟩,⟨Z1986,(R Z6106 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z6796,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨Z1299,(R Z5204 u84 84),Z1299,Z1299⟩,⟨Z2204,(R Z6284 u16 16),Z2204,Z2204⟩,⟨Z2871,(R Z7053 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z507 u78 78),(R Z4280 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),(R Z5482 u22 22),(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u30 Z3178 30) 62),(R Z7321 u16 16),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨Z755,(R (R Z4915 u14 14) u78 78),Z755,Z755⟩,⟨Z1780,Z5962,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6634,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7432 u88 88),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41250 ok41250)
