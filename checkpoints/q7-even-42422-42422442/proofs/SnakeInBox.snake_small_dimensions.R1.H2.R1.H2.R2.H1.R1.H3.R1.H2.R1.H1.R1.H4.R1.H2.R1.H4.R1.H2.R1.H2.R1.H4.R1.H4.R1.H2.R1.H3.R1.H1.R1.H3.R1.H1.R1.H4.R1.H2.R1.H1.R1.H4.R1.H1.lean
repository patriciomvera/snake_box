import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s39946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 97867272749106) (lf 57349)) (node (lf 123705863954585) (lf 878307491996762156) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 8264916056523206393896) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1062937482117349384) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454791) (lf 3162411) (lf 11006312484) (lf 92918464454791)) (node (lf 97318121824421) (lf 1080980469741125716) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 1080969471201902644) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 10738565132) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3318163) (lf 1071960076816597034) (lf 1187857)) (node (lf 11879637135) (lf 7822284257551779889168) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192721) (lf 9372081019704308629600) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167084) (lf 792721504877281294) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116558434312338) (lf 954852740864573456) (lf 12751192120) (lf 116558434312338)) (node (lf 31339638579237) (lf 8855392002071987912728) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 1098994319367241776) (lf 1630359) (lf 1630359)) (node (lf 112434676543674628493180980) (lf 846774596413046804) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1335443) (lf 3178761) (lf 129754989854828) (lf 1335443)) (node (lf 352291) (lf 105557613084724) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 8855301938875533361192) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 6494019600652427411464) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 134151425392676) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 1144046259834699888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663115) (lf 1135023662652096564) (lf 1663115) (lf 1663115)) (node (lf 15638257833) (lf 6494019602851450667020) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520417992845) (lf 3309929) (lf 855780690384846896) (lf 88520417992845)) (node (lf 1071961176731369638) (lf 9372080975723843518480) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14027399313) (lf 1098994316951322636) (lf 14027399313) (lf 14027399313)) (node (lf 17114718439) (lf 936852086116188174) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 864780748853870616) (lf 1044949475376562256) (lf 1253401)) (node (lf 4228325399) (lf 9297915704756752678942) (lf 4228325399) (lf 4228325399)) (node (lf 15101272217) (lf 134154579509304) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 107762072190996) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 16375873652) (lf 11074084997)) (node (lf 125905692565637) (lf 900825489529700416) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295834821) (lf 1135001672419278892) (lf 14295834821) (lf 14295834821)) (node (lf 1876069) (lf 855787292420718600) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3227973) (lf 882808892198256678) (lf 1155085)) (node (lf 11068532859376786292772) (lf 7379409277394614468624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15906414733) (lf 8855365002464456196160) (lf 15906414733) (lf 15906414733)) (node (lf 7315742763) (lf 8560081960708442816524) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817673) (lf 3228021) (lf 9002866888664269963312) (lf 114909770817673)) (node (lf 11216124835161333661736) (lf 9297915701458217795608) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135043605) (lf 14161510560) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 1044923084413141012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972865490711134356) (lf 878296495940796446) (lf 127556503011396) (lf 972865490711134356)) (node (lf 35737953542185) (lf 1080950779504132126) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 1827004) (lf 1826971) (lf 1826971)) (node (lf 16980599019) (lf 1098968479770247204) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 846773497975144484) (lf 11208351879)) (node (lf 31339370061863) (lf 954873085252239432) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 9298086849239174463532) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 846758103201513484) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 3244369) (lf 9002803834970951778346) (lf 43432789794823)) (node (lf 130304812916909) (lf 7379472327789397770256) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 9298113886230101524552) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1062952875548573708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3408255) (lf 1098981675117740082) (lf 12013756563)) (node (lf 132503030833321) (lf 1080947480969248792) (lf 132503030833321) (lf 132503030833321)) (node (lf 729111) (lf 1098994318561935396) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 7010510426915794632724) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1288081174635470862) (lf 1080971123556745246) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16912982188) (lf 9298086841542593069086) (lf 16912982188) (lf 16912982188)) (node (lf 1843421) (lf 76974940848136) (lf 1843421) (lf 1843421)) (node (lf 139104127525053) (lf 882798996190953514) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1062947379332612146) (lf 1106053)) (node (lf 106113677861009) (lf 954857689941966892) (lf 106113677861009) (lf 106113677861009)) (node (lf 1441187619047669808) (lf 864783491727261736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 738665109437841416) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432581) (lf 3326251) (lf 1044938478649671716) (lf 84122371432581)) (node (lf 128104984289447) (lf 1144030864524427348) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 954873077803057204) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243881) (lf 738667308461096972) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 26939175854089) (lf 3473761) (lf 104465013653546) (lf 26939175854089)) (node (lf 16040468623) (lf 9371810759746200797200) (lf 16040468623) (lf 16040468623)) (node (lf 14027448521) (lf 122604673761288) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 846766899428884494) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1099008059235991608) (lf 1237015)) (node (lf 64324987412517) (lf 9298167903037351002136) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 122607492333618) (lf 6510288981) (lf 6510288981)) (node (lf 16980549861) (lf 97866467393556) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 872488965) (lf 3326217) (lf 1062953976402378814) (lf 872488965)) (node (lf 1400995) (lf 113262784528436) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8855364989270316662824) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 6567833598545164107784) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3506491) (lf 93469628776486) (lf 5033271307)) (node (lf 1053936882281627786) (lf 6198790635077291409424) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513099) (lf 1144037459110920244) (lf 15906513099) (lf 15906513099)) (node (lf 132506789388457) (lf 7010528436916257636364) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97316511015049) (lf 3244397) (lf 855787295105073200) (lf 97316511015049)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 87970863112212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 12617629710) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 954852741401444376) (lf 1062977068025610344) (lf 10330573011789929414664)) (node (lf 4228276263) (lf 7379472335485979164702) (lf 4228276263) (lf 4228276263)) (node (lf 761931) (lf 116011228954686) (lf 761931) (lf 761931)) (node (lf 16510779624) (lf 134150351650836) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 1026913085091496068) (lf 954868685058244672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 7822284272944942678060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1062952875280138248) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887652990688889487364) (lf 3375433) (lf 12617826342) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 9297870661063897497616) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963874826322060) (lf 8855392024062220468288) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 846774595876175884) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 114361021104176) (lf 7674566190327676371080)) (node (lf 91882494649641645356941328) (lf 7379472332187444281368) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726246480931749908) (lf 134154579869812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 10738630676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 107212987334686) (lf 129756331606096) (lf 10671579283)) (node (lf 11511056563710483300376) (lf 7600923336363444011038) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056395) (lf 1062965523690389572) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 801732003874881574) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3490079) (lf 9002803831672416895012) (lf 1122313)) (node (lf 57728185999399) (lf 1135017070347386952) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9298113870836938735660) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 738678309214519308) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3424597) (lf 7010564482205951082538) (lf 87420906365067)) (node (lf 130303739076749) (lf 9297933711458680799248) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 9372081006510169096264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 104463000387596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704425491) (lf 3539327) (lf 104465550524466) (lf 5704425491)) (node (lf 106114751733905) (lf 7822284261949826400280) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038938879508502) (lf 122606955462698) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 846770198366470164) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 9298113863140357341214) (lf 4362592287) (lf 4362592287)) (node (lf 2072797) (lf 720657313366704136) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 11409817642) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 127554087092280) (lf 1597573)) (node (lf 864779649745617040) (lf 1080958479508570156) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1441187619047669808) (lf 1008898681950601256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 8707601867903835865096) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92919001391241) (lf 3211569) (lf 12617809956) (lf 92919001391241)) (node (lf 128104447385737) (lf 1135030264486920288) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1144024264971190324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 7674584201973245181964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361882121) (lf 3162467) (lf 9003074050948594499626) (lf 44531361882121)) (node (lf 12819193999) (lf 8265096187314162008080) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 950340894631034892) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194347) (lf 846770197963816974) (lf 16175194347) (lf 16175194347))) (node (node (lf 253975) (lf 1144021517400522768) (lf 936853188714823742) (lf 253975)) (node (lf 64325255864341) (lf 9372080980121890029592) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 1098994319501459506) (lf 6510288921) (lf 6510288921)) (node (lf 1135041812513980628) (lf 9932570644) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 13959954512) (lf 1409392645)) (node (lf 55528357437477) (lf 116561319460916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7231916385199915925512) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3408193) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 59926672416811) (lf 7822104113566684741648) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906463885) (lf 7600959383852160712768) (lf 15906463885) (lf 15906463885)) (node (lf 16175145161) (lf 9002776796880513089548) (lf 16175145161) (lf 16175145161))) (node (node (lf 114910844559503) (lf 3285391) (lf 1062952877964492848) (lf 114910844559503)) (node (lf 35737416605713) (lf 8855148807692109463576) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 950367283447365652) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913489) (lf 738678309751390228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929301) (lf 1080953530968047640) (lf 15839232108) (lf 88520954929301)) (node (lf 11437512784544570687510) (lf 8855211861385427648542) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007691) (lf 127557510332520) (lf 1007691) (lf 1007691)) (node (lf 16376463576) (lf 801730904363253796) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 7231862348606289805445) (lf 3473689) (lf 765702100364902436) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 1080969474624847936) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 9371810775139363586092) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3244363) (lf 130853024677926) (lf 95117487743109)) (node (lf 130303739125925) (lf 7084306408210998558736) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 103363488710668) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 130853695766576) (lf 7674638256168252833928)) (node (lf 16174686381) (lf 8855211858086892765208) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 950357388916310052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 738671706507608084) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 156136825323532) (lf 900827138461597726) (lf 130857722298476) (lf 156136825323532)) (node (lf 172631513350186) (lf 9298023791147809767454) (lf 172631513350186) (lf 172631513350186)) (node (lf 1810525) (lf 6124949611188743929864) (lf 1810525) (lf 1810525)) (node (lf 1711436586065690716) (lf 1044926383753330726) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 7010564478907416199204) (lf 40134926082057)) (node (lf 57727649128485) (lf 954876383787122766) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 801728703997820940) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3408215) (lf 103365501976618) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 927820693310439440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 9003074034455920082956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801155093) (lf 878288798419763216) (lf 129754318340146) (lf 46732801155093)) (node (lf 8855301943827363070096) (lf 9371810764144247308312) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023641) (lf 1004400585250062384) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 6567833605142233874452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 1008913530189774888) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956063) (lf 9371954882630858309662) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 8781316786604770230280) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 855780696961564720) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 104466222415934) (lf 1597575)) (node (lf 8265006124671624741008) (lf 1144008874291871788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 7379562412976084877352) (lf 106115691323553) (lf 106115691323553)) (node (lf 876647) (lf 846767998537875464) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3391797) (lf 114360215797796) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 1135039060579942512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7181295691) (lf 1135020364117164084) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 6494001588452941152268) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389090457605750796) (lf 3506535) (lf 7010564485504485965872) (lf 10035389090457605750796)) (node (lf 16040583335) (lf 9298167898639304491024) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573265) (lf 122604942196748) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 96766553096206) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 774708756306296856) (lf 936856487249707076) (lf 10268893319)) (node (lf 4228325427) (lf 7379454321087469649950) (lf 4228325427) (lf 4228325427)) (node (lf 1777877) (lf 14161510456) (lf 1777877) (lf 1777877)) (node (lf 2023667) (lf 1098981673104474132) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 15570567272) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 138549404860468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868501719538221060) (lf 864785690750517292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990851) (lf 7010564463514253410312) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3522881) (lf 103365233541158) (lf 11476787339)) (node (lf 26941055082509) (lf 9371630615761105649680) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832771213) (lf 9298059838636526469184) (lf 14832771213) (lf 14832771213)) (node (lf 8855486620552901755048) (lf 846773496364531724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97317584773261) (lf 3457393) (lf 7231979457584931782704) (lf 97317584773261)) (node (lf 62126769446953) (lf 756688303771942936) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 122606956314666) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 801728704534691860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307817394325) (lf 1144021517937393688) (lf 127556100358206) (lf 119307817394325)) (node (lf 3825639449) (lf 900806791724957726) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 134154580099188) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 882795697656070180) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 9002776810074652622884) (lf 4765048839)) (node (lf 26940786663461) (lf 1144019869408149568) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 8855337969871575646252) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 6272559594774731063308) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3457359) (lf 7010555475006696325162) (lf 774698310208405636)) (node (lf 103915728511141) (lf 9297915697060171284496) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 9372081002112122585152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 855787292689154060) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3506557) (lf 1062947375842525234) (lf 10403094675)) (node (lf 12953460881) (lf 900803493190074392) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 116011094540324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 9002749779680795328532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 156136825323532) (lf 954870333990141982) (lf 156136825323532) (lf 156136825323532)) (node (lf 12886450348) (lf 8855337962174994251806) (lf 12886450348) (lf 12886450348)) (node (lf 8389369941) (lf 846753704886501384) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 792727003643379754) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 103365099323428) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 1135020368882270286) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877768) (lf 900825483422728244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 882793497290637324) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480971) (lf 3359067) (lf 882808892466692138) (lf 10671480971)) (node (lf 12819243179) (lf 1134986279256490000) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434513) (lf 9372026969911710318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 720657313769357326) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235091) (lf 107212047810576) (lf 127555966140472) (lf 117108257235091)) (node (lf 12013813906) (lf 9371846792941266337816) (lf 12013813906) (lf 12013813906)) (node (lf 1728663) (lf 122608164405296) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 8707655917696434176020) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8191210140627843072142) (lf 1144021519011135528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 774711498374479912) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 1062946279820984368) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 103366039699506) (lf 90117)) (node (lf 106113677910161) (lf 900814494413422636) (lf 106113677910161) (lf 106113677910161)) (node (lf 139650863194270) (lf 8855211866882985787432) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348688) (lf 10738532360) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001325703) (lf 3195179) (lf 855787294299766820) (lf 92919001325703)) (node (lf 92919941079177) (lf 1080980471888609364) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 1135012667535654964) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 6272631652368769122316) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3375457) (lf 1098981674580869162) (lf 9346855575561)) (node (lf 16040468647) (lf 8265006115321614434320) (lf 16040468647) (lf 16040468647)) (node (lf 12396644407632502259728) (lf 9372081028500401651824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1957999) (lf 87970460139534) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 13153894456) (lf 954846693886673028)) (node (lf 31339638579221) (lf 9298113859841822457880) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 14161412144) (lf 2023575) (lf 2023575)) (node (lf 16980549875) (lf 7010564470111323176980) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597587) (lf 3211529) (lf 130854501482606) (lf 1597587)) (node (lf 417827) (lf 107215269134388) (lf 417827) (lf 417827)) (node (lf 106115624206496) (lf 9298023796645367906344) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 765686707202113544) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3326265) (lf 6494019617145101828134) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 1144030862041055284) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 6567806579146423091212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015053) (lf 3342697) (lf 1044931877552980016) (lf 97316511015053)) (node (lf 1071953479747289230) (lf 6198817661073102192664) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 16175079633) (lf 14161117196) (lf 16175079633) (lf 16175079633)) (node (lf 16040911055) (lf 1044938477173276686) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 1062963873886077008) (lf 31337759285257)) (node (lf 7986470969) (lf 9371702681051725103134) (lf 7986470969) (lf 7986470969)) (node (lf 1777865) (lf 134155384815672) (lf 1777865) (lf 1777865)) (node (lf 16577896681) (lf 127553281785876) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 774711505958748292) (lf 900827140743299136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15369576645) (lf 1144008871808237612) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 882808890184990728) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957195) (lf 3260741) (lf 936852087726800934) (lf 1140957195)) (node (lf 11068532859376786243596) (lf 7822131135164449013776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906611341) (lf 9298086860234290741312) (lf 15906611341) (lf 15906611341)) (node (lf 7449960523) (lf 8707655913298387664908) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559497) (lf 3277173) (lf 104465416306736) (lf 114910844559497)) (node (lf 11216124826914660876304) (lf 9371702677753190219800) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 14966816928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1062937482922655764) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 972861642219094152) (lf 86864908541982) (lf 129755526299716) (lf 972861642219094152)) (node (lf 35737953542169) (lf 1134993975837884446) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 1062972120357503038) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 11007164452) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 7010555471708161441828) (lf 13355835527)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 9371873825534146887724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 8707529812508821061644) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 3342673) (lf 96768432144426) (lf 9961376916589078724614)) (node (lf 130304007577741) (lf 7822194185559232315408) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 9371900862525073948744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 1071960074803331084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 12617924658) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1134990677303001112) (lf 106114751766673) (lf 106114751766673)) (node (lf 974919) (lf 1099000915631702052) (lf 974919) (lf 974919)) (node (lf 1085497268139327664) (lf 6494019607249497178132) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10551960982613777367054) (lf 1134996726899245086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138551351550124) (lf 9371873817837565493278) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980386013) (lf 720654014831771656) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 1044928582776586282) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 11946688562) (lf 1138821)) (node (lf 123705863905425) (lf 954870334929666092) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047669808) (lf 900812289283096616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 846766899026231304) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454789) (lf 3391789) (lf 1062952877159186468) (lf 92918464454789)) (node (lf 128104447402121) (lf 1144030866671910996) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 1008916274136809524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 846766899294666764) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3490145) (lf 8707746001783609655338) (lf 44531361898505)) (node (lf 12819194023) (lf 7822320286348798918672) (lf 12819194023) (lf 12819194023)) (node (lf 15101206735) (lf 116011094310920) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 90169483231246) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080579607) (lf 1134996725959720976) (lf 15838576696) (lf 2080579607)) (node (lf 64324987412501) (lf 9371954879332323426328) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 116011094655026) (lf 5973385289) (lf 5973385289)) (node (lf 16980549845) (lf 855765297222058004) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 12751994942) (lf 1409359877)) (node (lf 1466531) (lf 116553870114851) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 8265096200508301541416) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 792708304966385672) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3522875) (lf 792724797640802342) (lf 2885804043)) (node (lf 1417261) (lf 684626311687372816) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 1135039055815114804) (lf 14027415693) (lf 14027415693)) (node (lf 15638241481) (lf 7231889365801174908940) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697059465) (lf 3342701) (lf 882808892869345328) (lf 114908697059465)) (node (lf 35737416605737) (lf 7600770210677578252312) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 122606285127700) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 104463134605326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 954870333587488792) (lf 1071984267280367720) (lf 10330573028832560988180)) (node (lf 4228177943) (lf 7600833264370896437278) (lf 4228177943) (lf 4228177943)) (node (lf 1007709) (lf 116011631607876) (lf 1007709) (lf 1007709)) (node (lf 16510779608) (lf 747687708834709540) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 91270471270436) (lf 11074183301)) (node (lf 1026915284114751620) (lf 954870336271843392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369674949) (lf 8265006130714777223212) (lf 15369674949) (lf 15369674949)) (node (lf 7315693637) (lf 1071960074534895624) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 3408201) (lf 104464745218086) (lf 95117487743115)) (node (lf 130304007577771) (lf 9371657637358869921808) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298791052) (lf 9298113881832055013440) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846266603) (lf 7010564465713276665868) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 127555160834096) (lf 7674638247921714299016)) (node (lf 11879686313) (lf 7600833261072361553944) (lf 11879686313) (lf 11879686313)) (node (lf 121510330671253) (lf 1826976) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 6272631656766815633428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579275) (lf 864780749256523806) (lf 130855843250256) (lf 10671579275)) (node (lf 4228276267) (lf 7822284265248361283614) (lf 4228276267) (lf 4228276267)) (node (lf 1663131) (lf 1099008065611399276) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 91270202982438) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 96768029491236) (lf 22541666230281)) (node (lf 57727112241161) (lf 1144024267454660680) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 747685508469276684) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3490133) (lf 8707664936990316838954) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 9371720687753653223440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 8707800028486463782924) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893637) (lf 734170311808974864) (lf 114361155321906) (lf 1677893637)) (node (lf 132504104607913) (lf 8265006119719660945432) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777875) (lf 1004407181917274154) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8707628896098669903892) (lf 16443662515) (lf 16443662515))) (node (node (lf 88521357582479) (lf 774711505823563816) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 9371900839435329765406) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 6493920521460625080328) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 801737501433020464) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 129753110380600) (lf 1138823)) (node (lf 1008894837821472912) (lf 1080971124496269356) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926222979120) (lf 1080956277062271016) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976446263456) (lf 90169080578056) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110511187435657) (lf 3244337) (lf 8707718976887310499876) (lf 110511187435657)) (node (lf 128104984289417) (lf 1144037461594194016) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 954876376337989684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 8707601870102859120652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398541) (lf 3195235) (lf 129753781469226) (lf 44533509398541)) (node (lf 16040583339) (lf 8855391997673941401616) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595529) (lf 116009215295500) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 93468018163726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 188423) (lf 734173610880778264) (lf 1044939579771912254) (lf 188423)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1099000916571226162) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 882808890990297108) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1062977066146562152) (lf 2483134469)) (node (lf 55528894341157) (lf 123156241842228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8560081958509419560968) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3440961) (lf 96768163708966) (lf 11476770955)) (node (lf 24741897609229) (lf 8264825971336519286800) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 7822320312737077985344) (lf 15906513093) (lf 15906513093)) (node (lf 16175145129) (lf 93467883945996) (lf 16175145129) (lf 16175145129))) (node (node (lf 88520417976457) (lf 3342703) (lf 1071960077219250224) (lf 88520417976457)) (node (lf 62126769446957) (lf 9297870665461944008728) (lf 62126769446957) (lf 62126769446957)) (node (lf 696403) (lf 1062965520469164052) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 747685509006147604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 1080971123154092056) (lf 15973449838) (lf 84122774184073)) (node (lf 11437512784544570589206) (lf 9297933719155262193694) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12765696389844770111562) (lf 129756533588076) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056315) (lf 90170691354660) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 846770199440212004) (lf 1006706695)) (node (lf 15503532199) (lf 1080971125838446656) (lf 15503532199) (lf 15503532199)) (node (lf 5302198343) (lf 7600959372857044434988) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 846754804666581004) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940485) (lf 3293515) (lf 6567833617236861780010) (lf 9731940485)) (node (lf 103915460059277) (lf 7822176171160722800656) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523139599) (lf 9371954901322555981888) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 855760899175546892) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3416479) (lf 134152230699056) (lf 3422724115)) (node (lf 12953460905) (lf 9297933715856727310360) (lf 12953460905) (lf 12953460905)) (node (lf 8117540287063797563540) (lf 1004400584444756004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 846766899831537684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 19059671060) (lf 927831144039825438) (lf 134156257230956) (lf 19059671060)) (node (lf 172631513251882) (lf 9371810767442782191646) (lf 172631513251882) (lf 172631513251882)) (node (lf 6510321749) (lf 6272523563778688778248) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 1062940782262845478) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 8707664933691781955620) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 1008919579315667022) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 9298239971626505338924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118569510) (lf 87970325921804) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671497359) (lf 3424599) (lf 1062942977796014122) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 954842291477315600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 9298167936022699835476) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177957) (lf 129751768203276) (lf 16175177957) (lf 16175177957))) (node (node (lf 5704425477) (lf 774708755769425936) (lf 134152364916786) (lf 5704425477)) (node (lf 434227) (lf 7600959361861928157208) (lf 434227) (lf 434227)) (node (lf 1777815) (lf 116010288349232) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 792714902036152340) (lf 2007157) (lf 2007157))) (node (node (lf 8191075032088930599054) (lf 1080971124227833896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516127) (lf 9298239963929923944478) (lf 516127) (lf 516127)) (node (lf 1843423) (lf 738678308946083848) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 882802294725836848) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 107764757299268) (lf 1204363)) (node (lf 1008911880453030032) (lf 1144021519279570988) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115557105825) (lf 7600923341861002149928) (lf 106115557105825) (lf 106115557105825)) (node (lf 942183) (lf 7010510420318724866056) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3424565) (lf 127554355527716) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 1144046255204073507) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12175328513094792527882) (lf 1144027563506122804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789404873) (lf 846767998806310924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389090457605750792) (lf 3178857) (lf 8707664940288851722288) (lf 10035389090457605750792)) (node (lf 16040386703) (lf 9371954874934276915216) (lf 16040386703) (lf 16040386703)) (node (lf 132505178595473) (lf 116011094343692) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 103363622928398) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 878296495538143256) (lf 1044942878306795588) (lf 10671546515)) (node (lf 3825623079) (lf 7822176178857304195102) (lf 3825623079) (lf 3825623079)) (node (lf 14564368537) (lf 116011227922488) (lf 14564368537) (lf 14564368537)) (node (lf 2089207) (lf 12617678868) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 1071986464424575084) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 138551552344116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 954857684640104492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 97865662087176) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3547567) (lf 1044926379994841126) (lf 11476885643)) (node (lf 59926672416805) (lf 6346391609265000529936) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513037) (lf 9371846814931498893376) (lf 15906513037) (lf 15906513037)) (node (lf 1925227) (lf 7010555458514021908492) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 3482023) (lf 8560145030894435418160) (lf 114909770817677)) (node (lf 62125695639569) (lf 7084306412609045069848) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 122607358967856) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 87970862792724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307280490633) (lf 756694358199435294) (lf 129755123646526) (lf 119307280490633)) (node (lf 4362543145) (lf 927828389891833886) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 1540179) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 936838893184614436) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 93469494558756) (lf 9597689991)) (node (lf 31338833174565) (lf 1144021520621748288) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 9298059827641410191404) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 6493920523659648335884) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3490127) (lf 7231916403891613597738) (lf 1171471)) (node (lf 97318390243469) (lf 9371702673355143708688) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 7822347338732888768584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 882808890453426188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3539325) (lf 1098976173398360114) (lf 12013707411)) (node (lf 16174817457) (lf 927825091356950552) (lf 16174817457) (lf 16174817457)) (node (lf 729171) (lf 122608164306980) (lf 729171) (lf 729171)) (node (lf 1085498367919587504) (lf 90169885884436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 1302559) (lf 1302559)) (node (lf 138551351550124) (lf 9298059819944828796958) (lf 138551351550124) (lf 138551351550124)) (node (lf 761941) (lf 7231754255613330292744) (lf 761941) (lf 761941)) (node (lf 139105067180221) (lf 801734202898137130) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 1044925280483213348) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 1144027568137027662) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 927847081589604404) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1044923083876270092) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 3391835) (lf 936852087995236394) (lf 10671480967)) (node (lf 11879669903) (lf 1143993478645448720) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192777) (lf 9372081013107238862932) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 846758103335731214) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235077) (lf 864780748316999696) (lf 130854501072952) (lf 117108257235077)) (node (lf 16241811618) (lf 8855364980474223640600) (lf 16241811618) (lf 16241811618)) (node (lf 2023647) (lf 950363986791481392) (lf 2023647) (lf 2023647)) (node (lf 68727329169461) (lf 9002803822876323872788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 864785690750451747) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7084324435803647606824) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 103364831543304) (lf 1843297) (lf 1843297)) (node (lf 140204578889967) (lf 1071953479075741744) (lf 140204578889967) (lf 140204578889967)))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 855781796473192498) (lf 90119)) (node (lf 123705863954577) (lf 900827139401121836) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 9297933724652820332584) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370119) (lf 3244331) (lf 882808892064038948) (lf 110511187370119)) (node (lf 128104447402149) (lf 1135023665269669972) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 1144019866924613684) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 6493992581253686394892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3408225) (lf 12617859114) (lf 26939175854093)) (node (lf 12819243151) (lf 8855301925681393827856) (lf 12819243151) (lf 12819243151)) (node (lf 12396716465226540187664) (lf 1004392885984198664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826572574827) (lf 855771899660582926) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 116558232961156) (lf 1008913528579162128) (lf 13959299128) (lf 116558232961156)) (node (lf 64325255864371) (lf 9371900836136794882072) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002143725928598) (lf 14966718512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 8707664924895688933396) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 134153036365940) (lf 7158066364012550996100)) (node (lf 1351843) (lf 109964249595956) (lf 1351843) (lf 1351843)) (node (lf 106115489988768) (lf 9371810772940340330536) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990885) (lf 846770197561163784) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3359035) (lf 846770199574429734) (lf 1006739467)) (node (lf 15772000427) (lf 1144052856904466556) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 1080987063388209204) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 765688906225369100) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697059469) (lf 3178861) (lf 1062946276330897456) (lf 114908697059469)) (node (lf 1071961176731336846) (lf 6346391613663047041048) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101206673) (lf 14966423564) (lf 15101206673) (lf 15101206673)) (node (lf 17114718415) (lf 1062952875682791438) (lf 17114718415) (lf 17114718415))) (node (node (lf 48932092846089) (lf 900827138058944536) (lf 1071971073140834384) (lf 48932092846089)) (node (lf 3825524759) (lf 774706000816341022) (lf 3825524759) (lf 3825524759)) (node (lf 14564270233) (lf 1728568) (lf 14564270233) (lf 14564270233)) (node (lf 16443580633) (lf 9003074038853966594068) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 747687701855387684) (lf 10000375941)) (node (lf 1026915284316102818) (lf 927847087293972544) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490495621) (lf 7379562415175108132908) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 936852085713534984) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140957189) (lf 3293509) (lf 1044938478783889446) (lf 1140957189)) (node (lf 97318390292645) (lf 8264852992934283558928) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791108) (lf 9371873836529263165504) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449960491) (lf 9002803818478277361676) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844690577) (lf 3342709) (lf 7674728336952530599984) (lf 114910844690577)) (node (lf 11216124835161333661712) (lf 774702702281457688) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762089264516544363790356) (lf 116011631378500) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 1071944682177413140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972865490711134344) (lf 89620801290270) (lf 130855037943876) (lf 972865490711134344)) (node (lf 31339638497305) (lf 1144001175226843166) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 14161526846) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 765703206855852070) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 57727649128487) (lf 1080973872671359048) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9002677717688710758412) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593089371192508422) (lf 3375445) (lf 801734195918815274) (lf 9961593089371192508422)) (node (lf 103915460010125) (lf 8264916043329066860560) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 9371954905720602493000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 12617613324) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1220629) (lf 3473791) (lf 8707718984583891894322) (lf 1220629)) (node (lf 132504104607917) (lf 1143997876691959832) (lf 132504104607917) (lf 132504104607917)) (node (lf 581655) (lf 14966620196) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 6567806583544469602324) (lf 1990771) (lf 1990771))) (node (node (lf 88521357615255) (lf 1135014319085289502) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 8265096195010743402526) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 846754804398145544) (lf 1810645) (lf 1810645)) (node (lf 1139548161054703804) (lf 1062942981286101034) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 12617777208) (lf 1204357)) (node (lf 123708011454617) (lf 1008900885470511148) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926223028280) (lf 927833887449972776) (lf 175926223028280) (lf 175926223028280)) (node (lf 8302034753247350751392) (lf 7231862342004387381256) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110510650499205) (lf 3457325) (lf 1071960076413943844) (lf 110510650499205)) (node (lf 97318121808009) (lf 1080987068958376032) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 1080973869248479284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 7010501415318493364236) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44533509398543) (lf 3514795) (lf 8707908131370195288106) (lf 44533509398543)) (node (lf 11476983951) (lf 9371846788543219826704) (lf 11476983951) (lf 11476983951)) (node (lf 16174948559) (lf 122608164077576) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 6494001589552452780046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 204823) (lf 1135014318145765392) (lf 15972810808) (lf 204823)) (node (lf 31339638464533) (lf 9298239960631389061144) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 950363986925699122) (lf 5973385241) (lf 5973385241)) (node (lf 16443547861) (lf 1062930883168108564) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 1062957274937262148) (lf 2483101701)) (node (lf 29140078370853) (lf 116559171977268) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 9371900844932887904296) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 846773496096096264) (lf 1990887) (lf 1990887))) (node (node (lf 5033517067) (lf 3350935) (lf 846773498109362214) (lf 5033517067)) (node (lf 26941055131685) (lf 7379382255796850196496) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906463941) (lf 1144046255204073524) (lf 15906463941) (lf 15906463941)) (node (lf 15638241449) (lf 8560054939110678544396) (lf 15638241449) (lf 15638241449))) (node (node (lf 97317584773263) (lf 3162479) (lf 936852088397889584) (lf 97317584773263)) (node (lf 26941055115281) (lf 7822131139562495524888) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178546321) (lf 950356288330924052) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 127552879132686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 1008895936929988632) (lf 15570796648) (lf 10330573028832560988168)) (node (lf 11437260579666500304918) (lf 7822194193255813709854) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 680011) (lf 116012436914256) (lf 680011) (lf 680011)) (node (lf 135256306680024) (lf 765702107344224292) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 6494019616045590200356) (lf 13221666949)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 8855301941074556616748) (lf 14295801989) (lf 14295801989)) (node (lf 7315693605) (lf 12617580552) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940491) (lf 3424585) (lf 127554489745446) (lf 9731940491)) (node (lf 103915460059301) (lf 6346436645261274316816) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970471896088716) (lf 9371900858127027437632) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 9003074054247129382960) (lf 7674638256168252850316)) (node (lf 12953460909) (lf 7822194189957278826520) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206549) (lf 1004396186398179364) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 6493992585651732906004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86871821664394) (lf 878307491057238046) (lf 129757942218856) (lf 86871821664394)) (node (lf 8254906411) (lf 8265006123018195828766) (lf 8254906411) (lf 8254906411)) (node (lf 2056347) (lf 720652915320127496) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756268) (lf 103365234393126) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 801730897383931940) (lf 40133852274697)) (node (lf 31339370061861) (lf 1144024269602144328) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 765699906978791436) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 3539285) (lf 9002812842170206535722) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 864770297587728400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 9371900865823608832078) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 114358605185036) (lf 16980484331) (lf 16980484331))) (node (node (lf 3556974613) (lf 878285499884830736) (lf 127555295051826) (lf 3556974613)) (node (lf 132503030800529) (lf 8855301930079440338968) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827033) (lf 14161362986) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014166282391) (lf 864783498371137576) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592287) (lf 8855446048566051340318) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 846758102933078024) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 96767761121328) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 134151156957240) (lf 1204359)) (node (lf 1008911880453079192) (lf 1135001675037114412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421873) (lf 1134999473396023336) (lf 106115691421873) (lf 106115691421873)) (node (lf 843877) (lf 6494001586253917896712) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3309873) (lf 104464611000356) (lf 110512261177481)) (node (lf 792726454291169416) (lf 1144037463741677664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443753096) (lf 1008919572671742004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 90169349013516) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44533509398537) (lf 3228003) (lf 134151828045866) (lf 44533509398537)) (node (lf 16040419471) (lf 9298113855443775946768) (lf 16040419471) (lf 16040419471)) (node (lf 114912858284177) (lf 122606285062156) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 6567833601843698991118) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 1071961177536184382) (lf 10268893331)) (node (lf 11363446580124630417428) (lf 756691602306826270) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101272277) (lf 14161428530) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 936852086518841364) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 1071984265401319528) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 123158389325876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 9372026945722454507560) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 96766150443016) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3473729) (lf 801731996895559718) (lf 13624254603)) (node (lf 59926403964965) (lf 8855121781696298680336) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 8265042170506912530496) (lf 14027366541) (lf 14027366541)) (node (lf 132506789159081) (lf 6567833600744187363340) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3375473) (lf 1098981674983522352) (lf 97316510998665)) (node (lf 62125695672337) (lf 9371657641756916432920) (lf 62125695672337) (lf 62125695672337)) (node (lf 679955) (lf 116009483894820) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 765699907515662356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 1134996726496591896) (lf 16376103028) (lf 88520954929289)) (node (lf 4362543157) (lf 9371720695450234617886) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 129757338894444) (lf 1827037) (lf 1827037)) (node (lf 8523849851) (lf 103365100175396) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 7010528450110397169700) (lf 2617319431)) (node (lf 1035920284480454790) (lf 1135012670153392192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302181895) (lf 7822320301741961707564) (lf 5302181895) (lf 5302181895)) (node (lf 15906709733) (lf 78074720927756) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021453) (lf 3342667) (lf 792726996664057898) (lf 11611021453)) (node (lf 130304812884139) (lf 8264898028930557345808) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 9298239982621621616704) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1062926485121597452) (lf 16040943787) (lf 16040943787))) (node (node (lf 10109185075051545919507) (lf 3441021) (lf 103366038847538) (lf 10109185075051545919507)) (node (lf 11879653521) (lf 9371720692151699734552) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406036) (lf 116009483042852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 7010501419716539875348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 19059671052) (lf 927848736225869854) (lf 19059671052) (lf 19059671052)) (node (lf 1414197357364789290) (lf 7600959365160463040542) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 8389402717) (lf 6493884492663606050824) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585663037532) (lf 1098969579281874982) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 9002812838871671652388) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 1080977171206242382) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 9372026947921477763116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 103364831576076) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3490135) (lf 1098971775351849002) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 1008885487811067920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 9371954912317672259668) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 130851279847436) (lf 16980517101) (lf 16980517101))) (node (node (lf 5704687637) (lf 878296495001272336) (lf 107764756545592) (lf 5704687637)) (node (lf 417811) (lf 7822320290746845429784) (lf 417811) (lf 417811)) (node (lf 1728711) (lf 122607358115888) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 846773496901402644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140627843104918) (lf 1134999476013858856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1040447) (lf 9372026940224896368670) (lf 1040447) (lf 1040447)) (node (lf 1827023) (lf 747685508200841224) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 936845490254381104) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 114361827065936) (lf 1335435)) (node (lf 303139) (lf 105557411659811) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 7822284270745919422504) (lf 106115624304816) (lf 106115624304816)) (node (lf 843843) (lf 8560036922513145774088) (lf 843843) (lf 843843))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 9003074047650059616292) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 1144046257687216240) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1695947) (lf 1008922871206674484) (lf 1695947) (lf 1695947)) (node (lf 132506789404841) (lf 8560036924712169029644) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389090457605734408) (lf 3211625) (lf 97868346441776) (lf 10035389090457605734408)) (node (lf 16040583311) (lf 9298239956233342550032) (lf 16040583311) (lf 16040583311)) (node (lf 15101206729) (lf 950363984375562252) (lf 15101206729) (lf 15101206729)) (node (lf 16175194319) (lf 855787292823371790) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 89620398637080) (lf 1071964476071067716) (lf 10671546503)) (node (lf 7986421811) (lf 8264898036627138740254) (lf 7986421811) (lf 7986421811)) (node (lf 15101272265) (lf 129756532932664) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 8707718968091217477652) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 15839002732) (lf 9463472261)) (node (lf 95119098552453) (lf 139648916504628) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 1008900880973856812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 103363220275208) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3178821) (lf 11140530214) (lf 13624500363)) (node (lf 59926672416781) (lf 711647909451644944) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611397) (lf 7822347334334842257472) (lf 15906611397) (lf 15906611397)) (node (lf 7449976939) (lf 7231916387398939181068) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559501) (lf 3506545) (lf 8707718983484380266544) (lf 114910844559501)) (node (lf 62126769446929) (lf 8264898033328603856920) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 116010423418930) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 103364831641620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720660063086346376) (lf 878294296917508126) (lf 130854635290686) (lf 720660063086346376)) (node (lf 4362543129) (lf 954849988058710046) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 1728700) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 1062939682751217700) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 6567833613938326896676) (lf 11208302727)) (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 9371846803936382615596) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 6567707499954620760076) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 3539279) (lf 8560081977201117233194) (lf 43432789811215)) (node (lf 130304007577765) (lf 774698304234946576) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 9371873840927309676616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 936852085981970444) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3359103) (lf 11945836594) (lf 10403111059)) (node (lf 16174686353) (lf 954846689523826712) (lf 16174686353) (lf 16174686353)) (node (lf 729159) (lf 950363985986175012) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 6567788569145960087572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288081172555022350) (lf 1008913529518686238) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16913006781) (lf 9371846796239801221150) (lf 16913006781) (lf 16913006781)) (node (lf 1024093) (lf 8559919828922833928200) (lf 1024093) (lf 1024093)) (node (lf 139104664527037) (lf 93469226237994) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 1062939679261130788) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 1008922875703066708) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 954868679756480564) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1062937482385784844) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892837519) (lf 3440987) (lf 1044938479052324906) (lf 13892837519)) (node (lf 16040468651) (lf 7379562399781945344016) (lf 16040468651) (lf 16040468651)) (node (lf 53331750363153) (lf 9298240000213807661152) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 738678309348737038) (lf 15906676909) (lf 15906676909))) (node (node (lf 83572884127876) (lf 878307490117713936) (lf 1540152) (lf 83572884127876)) (node (lf 133052920774802) (lf 9298086838244058185752) (lf 133052920774802) (lf 133052920774802)) (node (lf 1826967) (lf 1004407182319927344) (lf 1826967) (lf 1826967)) (node (lf 13724936101522781798452) (lf 96766955749396) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88521357598865) (lf 864785697394393132) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 7379472340983537303592) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 936836692550746120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889919) (lf 1098975076840013872) (lf 140204578889919) (lf 140204578889919)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1148553160883421374) (lf 1044932980823097394) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 927848737165393964) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356228145) (lf 9371720700947792756776) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709890896033) (lf 6493992579054663139336) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110512261111943) (lf 3309867) (lf 936852087592583204) (lf 110512261111943)) (node (lf 97318121824393) (lf 1135023667417153620) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 927851479636181044) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 6567779557548658819084) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3440993) (lf 8707718980185845383210) (lf 44531361898509)) (node (lf 16040583345) (lf 9298023783451228373008) (lf 16040583345) (lf 16040583345)) (node (lf 12396716473473078722576) (lf 1004399483054063624) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856897103) (lf 10738581518) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 116558434312324) (lf 1080953530431176720) (lf 15570108472) (lf 116558434312324)) (node (lf 29140480991253) (lf 8855446045267516456984) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 116010422566962) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 9002812830075578630164) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1540256) (lf 1089541)) (node (lf 1368227) (lf 113260637044788) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 9371846801737359360040) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3391803) (lf 8707628905994274553894) (lf 2885787659)) (node (lf 129204227498123) (lf 5829855753602429288464) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772246155) (lf 1135030259721961524) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388489) (lf 846770197829599244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520417992841) (lf 3195245) (lf 11811618864) (lf 88520417992841)) (node (lf 1071961176328683662) (lf 711652307498156056) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16174948497) (lf 116009215361044) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 1071960074937548814) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428896601853558792) (lf 927848735823216664) (lf 13960183888) (lf 10330428896601853558792)) (node (lf 7986421799) (lf 7084324430306089467934) (lf 7986421799) (lf 7986421799)) (node (lf 1777817) (lf 1826872) (lf 1777817) (lf 1777817)) (node (lf 135256306680024) (lf 129752305074196) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 846768000416923684) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 927848738507571264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 7600923344060025405484) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1044938476770623496) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020038157) (lf 3342661) (lf 1071960076548161574) (lf 3020038157)) (node (lf 103915728511147) (lf 8855148803294062952464) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280788394124) (lf 8265096213702441074752) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7181262891) (lf 96766418878476) (lf 7181262891) (lf 7181262891))) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 8707746005082144538672) (lf 6493974569610265067656)) (node (lf 11216124835161333628944) (lf 7084324427007554584600) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 129757338665068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1098966279941685268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972865490711117960) (lf 86865915314206) (lf 127557308317776) (lf 972865490711117960)) (node (lf 35737953443865) (lf 7379562407478526738462) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 14966833214) (lf 1728667) (lf 1728667)) (node (lf 1144052860663513322) (lf 792724804620124198) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 8707655926492527198244) (lf 13356032135)) (node (lf 31338833174537) (lf 1080973874818842696) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 8855392013067104190508) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 81373255860236) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052678) (lf 3391829) (lf 846774597889441834) (lf 9961593097067841052678)) (node (lf 130304812884133) (lf 8855211853688846254096) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 9372026963314640552008) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590572) (lf 8707718963693170966540) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1677893651) (lf 3506559) (lf 9002866889763781591090) (lf 1677893651)) (node (lf 132503030833297) (lf 7600923333064909127704) (lf 132503030833297) (lf 132503030833297)) (node (lf 974871) (lf 116011094556710) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 765693304271880212) (lf 7852679219) (lf 7852679219))) (node (node (lf 88521357615247) (lf 1144003926154002462) (lf 88521357615247) (lf 88521357615247)) (node (lf 532543) (lf 8855392005370522796062) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 78074452492296) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 1098971778305130538) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 104464342564920) (lf 1335429)) (node (lf 123708011454609) (lf 1008913530458210348) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 954855485616848936) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 8560027915313891016712) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001325701) (lf 3178801) (lf 1098981674178215972) (lf 92919001325701)) (node (lf 128104984289445) (lf 1135030262339436640) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 1135017065582231604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040680) (lf 7231862344203410636812) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 26939175837705) (lf 3539297) (lf 127554758180906) (lf 26939175837705)) (node (lf 16040419495) (lf 7822347307946563190800) (lf 16040419495) (lf 16040419495)) (node (lf 14027448465) (lf 9127485448) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090831) (lf 846767998940528654) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 188435) (lf 1144003925214478352) (lf 16375513144) (lf 188435)) (node (lf 64325255864357) (lf 9372026936926361485336) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 1062972119552196658) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1098959680723943444) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 13154648132) (lf 4630585349)) (node (lf 24741763391493) (lf 116553870237748) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 7010555456314998652936) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3375425) (lf 7010555472807673069606) (lf 9597722763)) (node (lf 26941055131661) (lf 7600743184681767469072) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624713357) (lf 1144052852273938484) (lf 13624713357) (lf 13624713357)) (node (lf 128108474212521) (lf 8707628891700623392780) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114909770817679) (lf 3244399) (lf 1044938479454978096) (lf 114909770817679)) (node (lf 62125695672361) (lf 8264852997332330070040) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 116011094409236) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 129751902421006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560971784) (lf 1008913529116033048) (lf 1071986466303623276) (lf 10330573028832560971784)) (node (lf 11437512784544570687526) (lf 8264916051025648255006) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007699) (lf 122609506680912) (lf 1007699) (lf 1007699)) (node (lf 16510681304) (lf 792723705108496420) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 6567806592340562624548) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 1008913531800387648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 104462731952136) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988683) (lf 3457353) (lf 129753513033766) (lf 11610988683)) (node (lf 95119232770189) (lf 756683905725431824) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298741900) (lf 8855446067257749012544) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726059) (lf 97865930522636) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 129754184122416) (lf 7674638256168252850312)) (node (lf 11879686289) (lf 8264916047727113371672) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 1004399484933111844) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 6567779561946705330196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 19059081228) (lf 900809546275553310) (lf 130857453863016) (lf 19059081228)) (node (lf 172631513350194) (lf 8855301933377975222302) (lf 172631513350194) (lf 172631513350194)) (node (lf 9224371956932425629850) (lf 6051162634893771505672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065756252) (lf 855775199403425830) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 846774597486788644) (lf 40134926016521)) (node (lf 26940786647049) (lf 954876381639639118) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 792721504743063564) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365063) (lf 3359063) (lf 97867943788586) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 900799095143563280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 9372081009808703979598) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 127552744914956) (lf 15906726061) (lf 15906726061))) (node (node (lf 5704458261) (lf 734173610343907344) (lf 9003074055346641010738) (lf 5704458261)) (node (lf 132504104607889) (lf 9298023787849274884120) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777863) (lf 14966669354) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 93468420816916) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014166282383) (lf 878307491728326696) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 9298167906335885885470) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 7674512142180183867400) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 103365905481776) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1310776) (lf 1335431)) (node (lf 1008911880453079184) (lf 1135014320024813612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 1144006672784982056) (lf 106115691421857) (lf 106115691421857)) (node (lf 876645) (lf 747672308692598792) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3375413) (lf 107763145932836) (lf 110512261243017)) (node (lf 1044931881915957412) (lf 1135039058432458864) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 1080977167783411764) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 6272640659568023879692) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389073414974177288) (lf 3457383) (lf 801737494453698608) (lf 10035389073414974177288)) (node (lf 12819161231) (lf 9371900831738748370960) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353743) (lf 116007872430092) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 846773496498749454) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 12752224318) (lf 10671562903)) (node (lf 11363716797751741415444) (lf 7084306415907579953182) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564368585) (lf 14966734898) (lf 14564368585) (lf 14564368585)) (node (lf 1040503) (lf 1044938477575929876) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1099005863165591656) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 131952334995508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692805) (lf 9372080988917983051816) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 846774595607740424) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3506497) (lf 846774597621006374) (lf 10403045515)) (node (lf 59926403964941) (lf 9297843639466133225488) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611409) (lf 8855337980866691924032) (lf 15906611409) (lf 15906611409)) (node (lf 15638012073) (lf 792710503989641228) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697043081) (lf 3408241) (lf 12617908272) (lf 114908697043081)) (node (lf 35737416572945) (lf 6346436649659320827928) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 122606553661476) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 792721505279934484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954912905) (lf 1135014318682636312) (lf 114361960628286) (lf 88520954912905)) (node (lf 3825639465) (lf 864777994169122846) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 130856045215854) (lf 1810643) (lf 1810643)) (node (lf 8389615723) (lf 855774099891798052) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 8707628904894762926116) (lf 2617368583)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 6912794631) (lf 8265042159511796252716) (lf 6912794631) (lf 6912794631)) (node (lf 16443580645) (lf 720657313635139596) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988677) (lf 3359055) (lf 846773498377797674) (lf 11610988677)) (node (lf 130303739125901) (lf 8855193839290336739344) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 9372026958916594040896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 9395699724) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3473789) (lf 855781789896474674) (lf 10134659219)) (node (lf 16174686377) (lf 864774695634239512) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 122606552809508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 8707601874500905631764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 156136825323532) (lf 954852741804097566) (lf 156136825323532) (lf 156136825323532)) (node (lf 139101174472877) (lf 7822320294045380313118) (lf 139101174472877) (lf 139101174472877)) (node (lf 794717) (lf 630578718380752904) (lf 794717) (lf 794717)) (node (lf 139105067245805) (lf 11141382182) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 97867541135396) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 1080977173353726030) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754491495030974873608) (lf 9372080991117006307372) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577798375) (lf 855771899526365196) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892722831) (lf 3539287) (lf 11408965674) (lf 13892722831)) (node (lf 11879669927) (lf 1080943082922737680) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412305) (lf 9298239993616737894484) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091565) (lf 134149814779916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840614172431630340) (lf 89619861766160) (lf 114361826410552) (lf 83418980840614172431630340)) (node (lf 942131) (lf 8855337958876459368472) (lf 942131) (lf 942131)) (node (lf 2023635) (lf 116011094638640) (lf 2023635) (lf 2023635)) (node (lf 64329148440629) (lf 7010555462912068419604) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140627843104910) (lf 1135014319756378152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 765699906710355976) (lf 2089183) (lf 2089183)) (node (lf 14093884494345342271550) (lf 1044931881311469616) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 127555966599272) (lf 1597579)) (node (lf 319523) (lf 105564055535668) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 8265006128515753967656) (lf 106115624304800) (lf 106115624304800)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 129753378816036) (lf 7379454317793297612932)) (node (lf 1400875) (lf 1144046255204073539) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 1080980466318344244) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 91268860657676) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 3228009) (lf 103365904629808) (lf 79724190736521)) (node (lf 855780697633505422) (lf 9372026932528314974224) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16174948553) (lf 1004407179904008204) (lf 16174948553) (lf 16174948553)) (node (lf 17114718443) (lf 882808890587643918) (lf 17114718443) (lf 17114718443))) (node (node (lf 711652314142883974) (lf 107212584681496) (lf 13154877508) (lf 711652314142883974)) (node (lf 4228325415) (lf 8855193846986918133790) (lf 4228325415) (lf 4228325415)) (node (lf 1843417) (lf 129757338239032) (lf 1843417) (lf 1843417)) (node (lf 17114783987) (lf 104463537258516) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 15973220462) (lf 10000343173)) (node (lf 125905692598437) (lf 139651063988276) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 1080958476085526572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 9127264264) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 855787294433984550) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 7084261372214724771856) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 8265069192104676802624) (lf 14832672909) (lf 14832672909)) (node (lf 7315742795) (lf 7674638245168773726220) (lf 7315742795) (lf 7315742795))) (node (node (lf 97317584773257) (lf 3178869) (lf 8781505959779352690736) (lf 97317584773257)) (node (lf 11215908654132547092496) (lf 8855193843688383250456) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 14161281080) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 855771900063236116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969714099905612644488) (lf 774708756708950046) (lf 134153170223166) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 1008893184392462366) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 1540191) (lf 2056415) (lf 2056415)) (node (lf 16980599027) (lf 1071946882005975076) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 792723698129174564) (lf 13355786375)) (node (lf 57727112241189) (lf 954873083104755784) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 7822347323339725979692) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 666609714423037964) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3211601) (lf 8707655929791062081578) (lf 43432789794827)) (node (lf 103915728511117) (lf 7084324422609508073488) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 8855392028460266979400) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 1044938477039058956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013723795) (lf 3383707) (lf 855787295239290930) (lf 12013723795)) (node (lf 97318390276241) (lf 1008889885857579032) (lf 97318390276241) (lf 97318390276241)) (node (lf 974937) (lf 1004407181514620964) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 747678905762365460) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1288081174635470870) (lf 1080953531370700830) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 138551351550124) (lf 7822347315643144585246) (lf 138551351550124) (lf 138551351550124)) (node (lf 15101305045) (lf 8707493781512778776584) (lf 15101305045) (lf 15101305045)) (node (lf 139104664395965) (lf 103365502828586) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 1098968476816965668) (lf 84122371432583)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 1008911876090232884) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1098966279404814348) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 1062952877561839658) (lf 7600770206283894702214)) (node (lf 12819243175) (lf 7600923328666862616592) (lf 12819243175) (lf 12819243175)) (node (lf 62127843385361) (lf 9372026976508780085344) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980484269) (lf 765699907113009166) (lf 16980484269) (lf 16980484269))) (node (node (lf 954846693886673028) (lf 927848735286345744) (lf 1062953972912341048) (lf 954846693886673028)) (node (lf 133052920774802) (lf 8265096191712208519192) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623)) (node (lf 13724904574675183108148) (lf 801722101290909716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 106113677910169) (lf 864785690951942188) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 7822194198753371848744) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 1044923083607834632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578824383) (lf 11812470832) (lf 140204578824383) (lf 140204578824383)))))))
set_option maxRecDepth 524288 in
private def p39946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21844ae92c2a5c317bc97053118bba4b6a962c5dd25894c3e2f992e6a61b072c07481f2a6170dcc1e752cb8b1a14cc9655309a592151a983d1df260b1034981c90b2603243445b52ff8b461ac43d752fd92064bee4af895ca5f31ac43b152f78f6a477c481895f12ba4bb297ac10303a14bce2f486f50fd14bc63da92ef8bde1e5c1f787f2a5db17bc3cb83f90fe54b161f892c4a5734ae45ff878b07c14bae2c88600a5d311045fe52e78b32177c30752e58fe64b8e4ae895f115e1032970c5d525264b444a8855f12a6241430052df8f724b762f8819106e60fcc1e788a712a6218c0ef52db8f2e0fbc96852d98be64afa966c95312a14b1e2f883e903bd25564aa88e90a8d4af648291dea5731dcc96392cd257a4ae460048eb91d624344ac87cea5734b642cf85db0a664ae42a3858b23ea2ff296cc59f02de2cdc10692d78bc2183a95ec5db0a661dcc2c492bd0a8e05d45fc52bd8b124af460385db11ce254c48285ef0c014b560b2816f166e4ade2d392b6a59b176c29987730be630042c492cd257523a64a488e8a59b17e45c9857d0ada4b1c95e8c0702ca05bc59b81c1082e0fdc6e352c7a57a301c5fd92c7172617e45fd92bd180e0fbc96652c787e24b1a969c5db0a664b4a966d2c71726176c29987730f2e4b446028bf9259a05d460092d38b12151c90191dea5a317bc3da92930fe62544967c95312c14b362cf85db0a661dcc94f8bf9040205d41da8b370b1a0634965c54703564b26473895310994b1e2f785db0a661dcc5fc817503a6215c42c89531292218c47481df0ac2151a962c5ef0f6a4a4c4a8895310c62584961c1df0ace1fca95ec79b0bee176c2998773257a30143ec8bf907b2200c0ba83e507fe105c5c985f1257e30042c4854723ba4b06473895310c54afe2cf929ea57b1f241f052bb8a8e4ae6474894910b2074a95bc1ff256b065c0e052b38cea20028fed1fd12a14ac63cd85f70d3218fc3e2870d10014abe29b878d0da618fa956c3b517f14aae3b987cea5531e0c3c4863ea54f243443452a5a3be4a8e8ff81d2a543254c42b529f8bc6183a94ec5830f554a6e1f691e9081a4a66430929792be22ba94ac5f70f36200a949c7b50f9d4a468f4928f83a64a36430928b92be215290dc5f324354a262cc87aa846f00ec11b48778bca11042a9468380ee21dc4a588208d031a0c340858480cf089c3418066a50f08a405982d305514a1609180d8a5071b3c05982d705514a0619f923fa47e21ba93fcc3907762fe2913c22b244d49f6362927aa42715bc2b89212a4f702ac15052798bbe155293bc5a30d6e1eb221fc429087d49d6267886c918b24044625273a47a21b2938c4b10986173a937c7dd07c549b60ad926b808a05f2934c6c10dcd499e16482a8a4cb117401252638852150421e526190de48fc1a04e8f84563a3a92fc5970b09497632b86b8a4b701342a78184928b1d1c35c406780ce095240dc81b12891ea63d485710f61247e4a3891ea4b31b24380482d929a20b292bc5e90fcd495644288132431202e4058006a4a7041419f525190ee252c927c88f067d203e4078006a49b198438049419282251c494524b8fc21f6c8ec5249a4660d1a8eac4290c9e150421f4853844a475240fc4bd095a173a3f6c81f10a51f963f285bb0fd9491e0338584928719d435c4781885210fc3c088c3126324c44a146e38dc60d04922d23f124d2056461881512861dfa921c225008e0b94121480d8d82088440648819102252c45e5241905a48fe4a68890901b029c406521d844a4872406c6e5124a203444082a09257206c495523d929621da91dc225009e199c1245239876a0d0243dc9250dc9204e409887aa46f10bc03184e10cfa118a366c6cb0d9a173a91ac341246721dc4a5888ea463246c3475225844a4892917c87911072534441482b899e20aa916c42d009e199c227522b8b32155a267c94b1101132626785b9099120c648088309183251c4605229844a013c333824690e324a436cc94710e108ee3268037047502f636c80bd0551489e0ad837f8ed60dfa912c6650ed60dfc006824aa44722f40ba843e922b204c48a861ea4431b9490fc8811296249290ec37906f60034312824aa437177c2ca860ca433088402b824ea42f257c430521580aa19ac12752138be6182440085c909c5233e49d88cea42317cc29b85950b09383e13282591c1d483e2f9859f0c1d48362f9850b093a13928fbc5f523ed482e05982c901b148263698726a3d747ac0fd849583960092247c4950ade123a369c6d30da2173a903c5a5038548162d281c4a407241434bc95311cd1a5634b86150d2948062eb81d10bfe47fe42b91fd92a624128fdc4a509d5236e3ce87990f8218fa40ec81d11b547e62fa8459093a142427251f788b213a28fac5f30a3a178430551f3893a13128f8c86112be212a8f7c5a70389237e3f981c790d224344b341bd838e15cc0de40bb81760aa2283c46d0876141c45f894d11bd47b633486c50e1547ae0cd81c903f51bb637686fb0c7d47a62f891e2a3cf0ed41f38373076147962bf8571012e12428f1c3ed23b94786398872d2351477e2f585890ba618028eec19103bd476e2c885fca3b302c405a85cea3af18dc31191d58096092a747c15b06f9383610e82369bb73834019802d1bb5383674780291c19) (q (ReplayFast.packedGroup 6 0x5d40e945558bae215448191df189214dc3c58554a82f17c4a0191dd18a20f9494a541589f613d46229413a3f2311aa08c1752575503e27686f50ebd205e0038901102d50362eb936d8be24db2a05c18b03554ea629b85e727515026049852d029d501e9b28902a80b1d1c3f245558bce1552a01c5f107f247722aac1d302ca1552a00c90512a6215c0ea53e392924f8a421c8bb10852d262a880a1169238d246bc95f11ad4ffe19c833715cd2d26035806f16914ff68ec93fb807a03620d7c1af0ac2069a984c7730f1630e4624816d0a66176c2c69309035d4fe61028adea7ef1e6c98e87a726ce4ac29f6c5f727d94fd62d581d2a7e705940ba938d18c94fc69bf88b2a71b14dc9c653ef8ac2157c1d9535d8a6e4d7243bc53710ed4fb638d8804927324ec49c529d8ae64a729f5c5e90dea1f8a9f4c79d0d321e9a9f3c18d27054f962f487e2a7c722cc20953e183564f7e0b68c38a7bb1dcc3c58c4318d605b4965538d8f164e329cdc58d27354f6e2f487e8a7b31bc431f53d79216243445b8412a7ab144c8fb53d387d2062c94cc40d25324b1a9e8d2cd11614f3e2ee816d17fe4d040d553cd8f760fdc46fc5ef11bd4b962f792e4a79712742e753c98f0e18fa9cbc5eb0baa1ed49cb53c790aa07529e2c85d121a256246fc8df03bd4e862fb93a0a7874a6420853c1a52e103a9dfc16503a54ef60499204a72717cc9c953bb811201fc01253b986de10929dbc7b911d54ed61d883cf2767227c9d8c953114d22764af889ca75f1c7c9d648ef92be23bc2b453ad8f3e1e8431f53aba60610429d4c59b0aa94e9e2f985290b3a182a45cc8bb11714e964b288d9927623629d1c6f50a4e132a9d0c7bd10054e7e03681aca73b0cf4209539b82de06aa5fec5f107f22ff29ccc49d09c54e5e3f992fd0c014e4e2978610a68b0f9c20645fd8b1e13ec2fe52ed81ea47e2603c67b0d7130068ec802497271efc3f34acd8bc21746291860a8aa34d1460385ef0ba215445668c01040e2e4c1fc91dd10d224344b387bb25d94e3e352928b0c7d2ffe0b681d2966f06340d44acd959a2cdc9a28c070bde4e3c5c99387159a2cdc0c59345180e17bc5ff53798aca06a22e8c5d118024b9e2f9859f25ad17465668b370ba22e4c0c59345180e4b562f785d725d62ffe481895f10c20fe40ef49eb80da06a22e8c55113d617e49c78c010b3e4b9c30787ab17fe174496a81d310ae254c4b09378a71f15445668b370bae4d1460385ef25d6240c4af895d26f224144a9885713d61eac2cc8bff25aa074a9bcd345180e17bc3c987bb07ea1fca945c6e90f821f8a602c65b0489300e0e9928b12b92b369a28c070bde4e3c5c983f9159a30145fec7b526f24772566d38f172627ac9a28c0707f21ea42a885ef23ba21844af8903272608341048c01159a175c9ca8bfd0d62300c2808602a72b163c27e85fea7274d1460385ef271e2e4c4f585a70f560fe42bd91dd10c2257c42a858303824afc0b28c012723175c0e9538f8aa24d1460381ff07ea0fec815538d8bce15529c5c0f723f14e264af895d25dd4e1e2eb92eaa6f703cc10d4bf9915e22dc4af890d10c2242c5fc81dea4f314dc93c536da5d6062c48781df10d722ec43552ada01a40941c78fb497f71784292860c8aa32fec2a88b37077a4e1a2a8c55118024ab45fd9345180e08049bd8b928aa32fec9a28c070aa22cdc974c3bd26e515462eb8bfb13d61ea49a28c070bde0fbc2a88c050f6a4bbc4ae895f12064d5c3008c030b1e4db22a8c9eb0b4e1eac2bb85d717f64d1460385ef27122e4c8f4886112be240c8ef860117fe163c2f392e90aa14e269a28c0717f60fbc2eb92ad0bde07f456687bb25de25744af88af10aa240c20781d50226180a9c3d345180e4dcc5fd52ad97f64ab480b5385929222829c1c5d70b224bac0d59381920e4dfe4a4884ea6fb1e743cc863ea6f71eec8f49379838e4bb29bbc95312a21f429bac7b525c54dce3dd92e2a6e315a4425895f11dd4b8e1f792e325dd4a5e94b895c881722bc205534b8bde175c9a5536f8bee0ffc0fa85cd10054db63588bfca6274c4c430536b8b2217ac99e81dea6d31f143e1863ea6cf14ec3e18770a45714dc915536592be21848f4536381ea13929b0c5370bca15529afc5370aa94d762208550a6b70f9c20753598a1e127426353578baa17ac4578903129e103c301873b0fa14d5632a8700a6a7125c26653518a6e15429a7c90d12154d164f5879b268a1eaa9a6c15b06f14d2e2c893050c014d2632c863ea68f06340d553458b4e16642cf8b3717fe4cec600534383a64d06950884ca67f062c94781dea67b47c40d5533b8ba6477c482895310ae4cda99cc18b258d4cde0b781d2a6630f9420740a38bee100438d88068143028400480a2a5631a9495852b990c2257c457840e928b19d432a894497f3158430049eba57227ac99886250ed609145fc9335a2c642441c0917ca6671a1c3d75331a57227ac1bd8bf9265f0dcc8b1532d8f0a1e34995c71f0e4218fa994c71b10014c9e3d987cea63b1e6c2fb87830f121ef498e532582de4aee29992baa647195c3c8532186e621a41e7890d11514c7e3dc87cea63b200498dc70d0e2618fa98cc5eb23be240c4af886123b94c5e2d381c0a62b0ee41d852c38bde4b0a989c95f12054b0e300890312be) (ReplayFast.packedGroup 6 0x2552994c7730f5530162f5938681df147490d40e981d203bc0124a1b8bba5042508c5eb0c0107664a9885703b1225e4a989510f9d069e2a885551436069c50885990b3e168c44b490b8a4a08422e8c5f10316077a0d3ca1b0ba21ef40d385550aa24a541f2890b0b0e16642d183bb0bae17ac602833908124c0c3004c0596a2319ca378c5892171ef494a83e50bae17ac1dd8c05081222c445b8953121a215c48581d302ca4e349c391df169930161dd87bd252a0f9419c8b5108022ec40c5936b02ca05bc9c68c669437169c5084a13844a3012508c5d10f7a4a542fb879b10020c1c2aa855107b2284419c91369423069c2e88a11142621a63de85f70f36200438f872125521eaa2e8c5550aa2286c43485870b32167c2d185d1112d21a62a885550776155450d8551034e4ca49b98c7516aa31c419c886907ce1022434d3e1115e22cc4af894910c2213c8f48bb5040a2bac035946d10d206ba9d5c3d9232d4ca61dd85eb23c631d45aa833927ae4e1a984c16526bd286e2aa8551077615540d38a1b0aa24c2463a8c7106725104a1c8bb4a6134dcc2aa4a1b8b4e15542a883bb14354aee3e087bf0c7d49fe28784c49437175c2aa81a70aa2478c63a8339082622c445b8953121a215c48581d323be21a60b28868834f15542a881a70ada15c42c385a70b32167c2d188970ba21ef499448cd92922332450d4050f51225e62b8c65169e01c41e3946c8ba317441e392bb16a917468f19470834f50ac2aa85510ba24e9c44b83bb114231c45a783eb274e283c506818d14322b9419b806b081251b44598c6512924e344278165034d2866358852d06ba1d8c3b086f10dd21c5c453c63f25521e643d348a18776175c8f18b550b220f9c50c8a1b0d6206349ee93e90f4e1e644508aeb066e01ac20493f103592286296835d28d21d8c38893d8913f1bc4a3348978ba24e9c2aa855124fe22846388c3d07d64fcc3cb944d06e6229c452895312be22c444f889708120ebc980c259072949fe93f85509143175c8f18c4311420f9c94881d3176a21749808a1914364bb4204833715d522860b2817510d34e3463545d18aaa154443483bb261222842aa8551275650fc2f185f90ba1503e4a9816510ae074a9d5c3eb0776315c5a7807128da31949c68165035e213c4a488b308194c262eb91e318ba2d54a388071271a0594a3551e387d651d2434c5550aa20eec2a88555261221a4450d43518e121a62a8855526124eaca1a83eb0bde2ebc43491e306524f0a434cbaf07d61eec2f784030f2e478c0c8886310ca21a44a98949121a229c450896707a20ecc3fc829f049a1c0c19053ab8aaa154498483eb2882283450792ed15ca0cdc20488af12be2294a268c3ca6130eec1f385d70bd64c24a3a8c5d176a163c9d58aeb06ba51e4a079476a8f3163c2eb85eb0e3a318c2779477a80e17fa984d4770bae163c95d8a1b14324c249d5c5eb066e4eac9ca547798ba51d63dd92bb0abe4b92a39d4310811217e45d885ea8e32d5462e8c6b28df01c4a36c5db02de51ae9a181aea74f178c9d3543f8bc650fa570c07115c151a6296835d0ec21d7c35394678dd218faa32c7bd2711514e4af85ef12ba1fca9f0c5f3253d4e262fb9328a6132bac976c52728914aee2eb85eb0f7618049c489028aab4aec625859f23ea4bb495d8c4b0be6167c2f18555168e1544622807127c21ef43cd880128a64c24a31c3c51871514e3f187a70caa250a9f0c551188a15546288b470b260efc0c693e128be212a976d2bb1896167ca1a52bb8aa2155495d8c4d28a631443de8b4728c631142c885d70bd60efc0c693e11096213c4af894910c2241ca0b91db174e13d42808c4725da2b7aa31c5d70bd613ec8ed890512a6215c5ff8c38a8a72d1ca28c5eb28c24e1a95dd2bb18a250ae3de92bf8bee1e6c99452bb8f762d1c2c885d70bd60fd41df8797031a4f84425884f12be25244ae89070ff2476c38184ed281e0d7456f93950dea311435887588aab169c95f879b0aaa312c8ee87730f1630e4624944b0bb647d495d858b188947762d387aa8aab4afc3de929508022e9c2f587bd252a0f942d391dd10c2257c2aa52bfa8a631342d3855118a2514462585f3257e082c56f8371067647d4622806f0d163144a208ba707ee17cc95f820b15be169c2f1860b09da100c7179403036e21849c6895f1892162ca1554619206517e4af895d28ab1eec2f783f528a94b3e96788a6a8bb175ca2dc7bb28b30fdc961d2c328af15842af88dea8ab1e5c3f954538b4e27f4500945528a650d462554558b4e1e6c98e87aaa8a73144a28c5d70b4e30e4a2581d310aa513e4af88a5289b1eec1fa930aa89705940ba938d189151260fe81970bf20d74079814f03e601fc04481c909294d4e39f84d70dba4d4a9b1c5f908b214549b1544781ea311aa22c5f90b7a10040fa544381a600922a2c5330a8951062fc85e30b42080430753e3a7c6213aa1fc5f30c1e182c2978210a87b176c0b792caa87701bc08e543987da50ca93fc3c124fd50de2c286790d7150d62f185f30ba150ce9b2840aa8634a84458542f8bb64cdaa16c45308f150ae464883d08f2046c228845301b64834623542982ca509e2cc938ca84b0fb4a0654238bb64aeaa10c3bb06721042a0fc78b187550763d786790b09506e3cd87aaa833))) (q (ReplayFast.packedGroup 6 0x1c43008c4d267e049c099938309e213ec6238c4b241a179424e805f28e2131a9c1c55507c6469a9a9c03f0086154a99fcc45189a18042cc8e5109f648569118c4aa3d7112c9a84e0f8a4248543008551168e486c62591eb0d62383c0348c05264b241c9bf92af8b3221dc933c16528c606ba8f5c6012436312c2aa8c4d24ce40c46269415023e47aa933d21b1896166481884f5188e110422c848ca42b1484300859913fa280490a86b124ce04fc3b087630d924abc220935d09161e1422d863ea55f197432f87a724f715fc24552678d62383a90ac6010b32488c2aa9215026647aa911c5df0c15485662685550c0215446258215287e51a490a9149027247aa90ac279230948063cb87f08f971b743e551eb8bca11049ae84c9098e197424f87009c1f11042474bf98bda4d4a50cc785255d257e214922283bb17b40ee49538b364f1a283c4290a0d25362d18a189297176ca0849498bd64e0a4a3c5f1267d24ee2ed9324926717ac5fc47818c9e1e02496c5f923d5249e2f59200924717745ff480d856e2032195c32b27fd24662f59394846f194c11b49178452499a489c21f24f52446325843e921b098c707490184d6485211dc21d047507862f881e08c0b17ac302424f843e093a150c221054110ee214843a887b10a421e4439885210e226cc5ed09b1151e29985468a8714cc2a145498a661522301c5eb0c051fce2f787f2917717c40ee41e38be2078a3fac5ef0fe91fc62f787f08ff317bc3fc44dd8bda137226bc5ed09ad136e2f684da8473087411c4235843a08d2455c8bb115523d648688f491a72434469485d921a2172408c9471021211e4a38846904b251c41248f7929a23da407c94d101d22fe4a688be90df253443748f3929a249a339c93b0ce5223649d888c908324ec42048d59292235244dc949113523c64a988f082ab254c0aa489992a62262445c953111522b64af88f2914b257c4524819915a206247fc8ad126523f6456892291c722b447148c7915a231a24dc901093520e64808838904f2404413461f9296187a405c94b101523ee4a5892c9067252c4194673922e19ca47cc9190ce5187e488861e91ef244c30f45b391fa16ca47ac8ff0b6523ce47c85b291e323ec2d9456991ee15a246ac8f30ad1234e47a856891a323c42b4449b91a6126a422c8d10935206646a849a82ab21140aa40079032001a408c811000d17f62f585fca8f306440efc5f103bd51de2c885ff8bd617faa3ac01b06f94d762cb85e526b94d9e0cb81f48fef17bc3fb52b38bee4aca5fdc5f317f54d36115934ca53f17dc94f51d58072475293ec22124f90dfe115837ea3f717d48fd424b844a092a124c2250491113e216844e8ee314ec3b840bb845202ea0b1c53d02c509161128244848f08941234243844a090a12ac22704a918462f986108c1f17cc307460d8be61832305c5f30c15156629b85588aa714dc2a945578a6e155a272c5f509c9184e2f9861288c710bc23142a984520aa2273c5f509cd138e2fa84e289d317d427444eb8bea13aa404c5f7101120062fb8800900b17dc402437d84560df21bcc22b06f10dee115837a83f317e40fc41f38bf207ca0fac5f903e907de2fc81f6900717dc40148078bee201a427c59d109d4a563de92948f3f1e7c9b3528384524a0a05ec2290179511ea238c4ca8e3010c04f546f8d0e1ea29c7c7ab0f524fa43cc938e83f717e40fd546d88b61612a34c5211ca1519e22c85150925511e27a941501ee311aa1fc4f5288e50528edc18d0b2217ac0d6938123b550e624e84caa86f168ca1ac6b10f4d504e01e8098a80b050405052b38f424aca8fac6010b3247d29fcc68708f54f9e61c81a70aa20f8c1db917ca7bb4ec443153c7838207140bc93baa61b17e4986538797fa31428a2c5411b0125563bd895490c321844af93c6909f17cc2f0851d0c191806427860112bb168c8fa4601989215446258601168e05bc3d8c5eb077e4f9a300c1a7189e31244278c4b0b1217ac2d185dd0c02240c4af88610f624e1c0b2895d0f364f749fc87730a821eb48a28ba7042e024c903818907e6077a8a2cc4d0aa2065c0fe81c315be0dc424284890a020cec8a253f9989617ac0d38c4f189216242ee8601120a25464a9895127e7177498f53dd8b4607040de8189032e024c5d38adf03ba037406d941292bb312c2c48c4f0bba17ac300890312be25749c6d45518a14e1e6258589189e215e2ee85eb0c0224144a9885727b11ec662581a7189e312442793870d621ec2473c5830f5d1ec62c485dd0bd6168c300890512a6239c29985470ee61ec2427cc49034e313c2ee8551188a4e342d3859f168e312c0b780710bd6213a9ecc5dd03a54e36624938d27b22b345a4c5e1189a17cc2a8860b0a4a2b7c1b8833b1691232e465884d035215940c58479174e13fc9fc53d998924e340d38c4f159a4f749ec4a1b8ef6286a9eec551188a082c56f806f189a0cec1b88201174e17cc5fe8c510f361ebc3d58d831c6a195c0da9436a7b3312496b938c92ab14cc2ee8954a5af17cc96b52eb8ee61ea2566c5f31599213e97589071292213c1df81aea733196c35c538d989617ac622858b034e313c2ee8601120a254c42b81d3270f05d461c53738f6a17743e7536b8b1611e4228856308a61fc462387030a1a4e624aac7cf02ea) (q (ReplayFast.packedGroup 6 0x3740ee54d9a9b252dc9068b4727be182430394db18922d1c0778adf188a01b41f18e4d1f364d4ca6fc09b29bb00540be54dba9b23114a5b920d0a16311c22985ed168e4f7c62785dd0b2603bc56f806d0c12313429994db18a21ed438488cb0f261fc44b1818d11a9232e2c987ab0f5e1dcc34388cb0a8d536ea5b8b4729b231142c9920d0c121e6c994893aa9b3483428e94b6a9af236443354d5a576173aa68c54703521dcc2b294d10f51534e3da87f0a9a31a1c23c54cf8afe1ebaa66c5c909961314024844ea997131426484a12993011406c54c7893e18faa62c49f0989530e2d887f0a983485ca01470f8e1e18faa5fd37103511c3e251870f09c552f635e86430d221b94479891ca41b4834a5b48cb8d2e232aa5dc01b02f952e643281dca96f03bc10d54b58b32509c3c5816526a206a421994b38aca11d2a58c01301354c263b99308a95f116427254ada7d252ae95d87e6a9531e4c3cd939718a1526e3b9949aa94f128426354a588a61362a51c57303f54e36200938ca94319743d6549f8cba1c02a4dc4330a85525e2f1948ea3e3167c5fd40efa3e2178407784ed291f167c305544781ee139a8f8c05f288e0db462580ef09da2d1ca4b8c4509de311c24e949b291e01a48f88c4f0dea17a4265811f293147c624e93df23e152760c588baa91f175c2c8814f01b603d45d3818b291d526e0778c4b292e31142778c47093a511c276821501ea526638e84e6a92f017ca238c4b01de13b45a380950d6a123c21984411892174c2c891df120a1a5ca4ac16f0a89524e3ed85cea923175ca47ca11291b240c90b88baa88f312ca2380eea3e317542c8948d01b603d45d3818b035247c445d5467812a519aa46c4e70e061c6462887b51422240c48392fb26fe1fc42b381a8a5fb4bf450854678b461adca33548b8d2e241450852af8e1251f4628481d89ae1cfc40e893c81df4abc077548982b207caa43c19b004952163da87f2a907172c2755481a7ea1f3aa3fc0f3028d51f62009294a3b7476c0ee80db06aa051a9ffc5a30d6e4ffc248547b80d211d2a38c3f303bd51a634387ac966f164459b40ef81de40c2493c9271176030406d8148a8c7127427146138b3e184a901c5ff2406151aa1fc19b02c5505e36c8e0ca5934b240d45415912a0cfa99fc6d505514c9602792158cce092a5a4c7bd100103be5a4933f01de2d1c2c8932517f3175ca3b4b499692166490a8b4917f203bc5a3859128ee4c96483937f2447488c99281a8a7ff15fc3d640ef81de4abe957933ea78f505ca0187bd18a14e5635b87a8a64b06345a352afa4462d1c2c885d728ee241c9bf818d03560ee461c44738f5a10cc3438472a4474f7c5a340ef969201a402f8b470aaa31142c980ee97f316642eb921481df2d242cc921500d2017c2fd8215168e4f7c8ed80ee8aab11042aa4b4997f22d245a38c4902de176c2c68525166e312a5fcd22316922d1c624816f0bb6163459bd477120e4dfc59b4b49968e31240b785db0b1a2d2409d85250a42143c2938c4b042a31146238c4d28ee114c48286970a8a11bc0c6816f0bb61634a3b89050d2e151c3b985450866242449c92a11206235c2f5853311de1e4c9ec8c4f0bd24abc628870917f14abe2f485f9252a1ef43d581e90fc615ac933c4a90b9d2d265a49223989648362cf91f58bc2182a5a4cb47189205bc2c68b4923b703044934b49968e05bc2c685db28ee241434b854500be01a42198555188a11bc26486dd169103be07980ee96932d1c2ed9477121224e42fd821500be03cc0a5832906da1d1462645558d6e123a077c3550295017e300859900be2b7c5a480ef09da486c62584fd0a0213dc6228441189a311c358852988b2122a077c551168e017c56f806b0aaa313c2ee860123b603bc2948c450b261794291850d1896311ca3b8453120e23349bf84750866499a294cadf00d614a49e340ef969215445a3805f15be01ac2aa8c4f0bba18046268371067637e405080ef272a4aba8edcb490aa22d1c02f8adf00d6155462785dd0c02486c6fe8c4b01424c94a3b4b4980be086c8ed852323ea18042cc8b48a3b71804707c5992445017e90686010b32017c62585df0c1d017e2aa8b470aa2313c2ee8e0f188a01c402f84ed23b5017e9068551168e383c62280710aaa313c2ee86010b32486c62593ff09de311c2f2849d00be131c9338553018221340b281d880bf4834300921b1896383c62293ff09de311c24e8551168e01c42268e03013e016c02f84e4a82305949b053ffa41a180490d8c4b0aa22d1c7078c4500e2155462793838bba476a906cb471c1e31142a880710aaa313c2ee920d09da4e0c29793c79896476e1df91daa70748345a38e0f188a164c2a880710aaa313c2ee8601189a1a2c9c1843309da17942929267272b312c9bf890728ed4e0e276847b119a241c2ff933f8a4a312a906cb471c1e311430085990aaa313c906933f2446312c10a84ef188e03d424e84e70e061c6462887b5180a240c97d9200a67f48345a38e0f188a164c2a880710aaa313c2ee86010b324cfc093813f2446312ca3b8907119a4dfc9c1868708f211ec22884530866311c93385b909c94e0e622859300e21d8c9c185e524cf16649338552a7073114219847508a2114c25684e5188d4cfe0388e50a41b15445a38e0f188a) (ReplayFast.packedGroup 6 0x512e37691e5a5761f8a61ccc4d00be063c6258c4f0baa512c0b2817b18720f8c9f391e5188a17f448292a1259a534c3b99480a9a745f43d491b50d5a0e3c1259090a91724149cad2a1259a52028f2c59b0d6e4e543d7854f23c9512e0c7938d80be166c2f293610aa61e342268c3907c6092c7cd917d071a42429b5d34f0c05020e041819929e14bae37a85270ec54ad62d38609255f160c0e052318b4e4e3a8f9c0490cc6113a4ffc0dd03c118262d386b30f5d063e9578c4b0c12063a4fdd48b0a8d249e227865f0995182662491df120a1a5c62485d302ca16242a3877329c61802234c1fb01f303e407d8024831f249c0c792af0c123114625805f0dea17a423484ed09fa13bc56f8c47093a21ec2658049089e1964333860101220db414c875d0636053a493cc4f189654146244469831e4abc2348c4a8d7f143424e949888d331242c485d30bfe240c02f85a7124e2b7c95a85890ba617fc4819217032240c428681dd188d063e9578609188a312c62485d30b12477c48289070d2e2334a838adf09fa063c02f85a70d7e11a421985e90dea21ec623845308f201a403785510d66239e47394f090f714348f946bf80be169c3438c3925d6512c2a3446980be30e42d3944b0a89063e0c78c4e886f187c43d44358d7e22b20c7cc4b0c123114957950715be13f462491df120e2334482869712064bec2e9858900be169c9f382570d66085c0cb94f100d2020c047819318a2063ca6941938f361eba0c7c5f909fa477c48388cd12064bec39485eb0f6a4dac3da8435086e017c0cb85a709fa477c487884312064bec48285d30b1214cc2f589ff13fa27ec5008469271a24b406d81170186225c3b987ad0f2623bc3f88193031e19a44059230a9a7017c2d3854308ea1dcc228856308a61eb4623879b0a1a12742718c510e06534aa83cc4923be240c90b805f03fa2e9ca8293c7189d54162c49503943630e2a7bd3130bfd526e04881bca55f526c9578c4b0c1231146268c490ba617f448292a1277e53daa80c7030e123144a7ec7bd29f71e6c40054f7989a31242e985fd1206485c02f85a7278e4ad695a8ba6a93731346258c490ba618246228c4f0bfa241495092af00be169ca4d8ba7032e52a60e0816527b1526e6258609188a31349578c4f1892174c2fe8903120a1a5c2c4805f0b4e485ca54949b02ca4ca42a3549b80be169ca4d81c0924f017c2d38927174e18040cb91db81220712493c05f0b4e485c62485890c0202440e281bd031205948ed89270a1e311a8edc05f0122485c8ed52af989218246228c4b0b12313427d85d30bfe2414a0792aea9eb13740848742a55f017c30094f50122085c041808f036a53dc6258609188a313427d8c490b12174c2ff890325f627f450094fd189618246228c4d09f631242c485d30bfe240c97d88d713fa28046238453255e137406d94faa9ff15bc2c081c2a9ef18046258609188a313427d8c490b12174c2ff890325f6017c4fe8a0129ea01a40da8091011e020c10b94f7188e53f607e94fba71a24b2a7cc797290953de6258c4d189e182462284fb189216242e985ff120e233448292cd08a611e434392eb27e548063849200a9eb017ca7894f5032e040410b54f580be3124625858915be07f45d38c4d0c12311427d85d30bfe240c90b94f1031251c2a79c6ad0c7d53c62d381c2a9531e6ca5483f918a153b62c181c4a9d3236448454e5832e0712a65c56509b118266258c490c02017c04b85d30b121adc50889050d2e18240b285470a8a1dcc21993fea937017c0cb8ba727bf0fcca3c52238e1213742b288ba968f10cc2a2471fa5f6235c3da87090fe2158c26e4609a936481a303c7210e3e4aa223dc5230c21017e30392e700bd03be2cb85e70dea147c43b84412995017e23d8c4901de182402f86b30f161ea2077cc4f168e03bc56f8c4b0c121644a768bf9120e4dfc9ef8c4500da488aa5ac57f09d54f7e625860929da4f7a304c47b189218242f38b4701de2b7c6258c4d0a022fe448385910f164d74622806d296918265a380ef15be312c6268501189e4f7c622806d08f631242f28bf9120a175c2c885990c1253a42199350a7bf2d1c6258bf9120a11ec624935d0c131dcc96692a11896175c5a393df290111ee5a3816f1896175c2c8847b29da2fe4482869729ca151a23dcb4702de312c2eb859101de2b7c02f8c4d0a022fe448289070d2e23349bf85470ee64e54622806d08f61a1c30454b5919a4dfca5a54ef87ee1742469c5ef031a1e5c46989670fe153b627680ef15be13f427b8c45188e116424e871d09c54e9626b93a50fe153ae9a9829c8aab147c2aa54b9831603740d4937f297153a662585ff120e1ea446693f8a9cf160c0fa54e580be1dcca71c6b30f51538622980dd29c252e2964d2c90a8d53864668478a6f3233423a447b88f611e42a09378a937168c2c085830922526c3d654d98bb205c43bd8546a41b1e2c9a84607a41a03bc10d85230c0d52fe2e484cca96f165c3c6844726a1232e06084cc8c132d1c2c688e925d6151a303d4d9241a52dc3048607119631243c5935109660f643f248cb968e52dc9ef920d0a3a31142858c4708a617b42c980ef15be01b429988cb0f260634a5f48cba96e176c5a393df241a147462280ef15be01b430488cb1899536e02d809a83bb)))) (q (q (ReplayFast.packedGroup 6 0x119c101818d02de176c4b992f5129a1dcc2a392c90d2e01ac48285510bfe0dac35984ed0dea1d8a4a6c7a90d621a643528a05140625324b9c16f0bb625cc3b992cb07722b724b9c97512e62ea63d486990d4a253695d93ea88cf084c0c694d10f521acc2a883bf02de176c299939b109621349bf8697120e15142ff92170bde1e5ca0188ef137e2704233894d175131b69d08c4b11da017caa58c6caaa303f48fc554b831a05bc2ed954b28062ec41018ae725ea3164aa8877325960ee461f55518f521adc2a883bf28d701aca35554b831a05bc2ed886310ca485c34b937f120615142a3939b035217fc3b983bf08da1ea42a886b718b154fe9bf890723bd4e8602f88ed18961ec49d0933b141e28344508c70a74331d49d094d18ee624ea97ac06d123213f4a684b4f8b461ac424548ed80be2d3c4768b4d25ea081c5d6818b1412282c960951318d54bd61038bad18d24bd45fe8c6aaa074fcca38d2cd10c54f1e4ac885d12454bd61038bad18d22d2e2ee93c691db017c5a58b4e91cb062c2c6816f0bb64b242a388e511da485c42f92f511752eae45688549697081c5d59471164a540c5aa9403254e259c1fc87970fee1c245a585e30a16523aa81cbab28e2266c4cc92c0a8e3311c9c6c16f2a95311e1038c47137e27045da92c18bc64e32623d471031616340b785db0b3e311c94a93a107ca1dcc0ef92c10a8d51c62f1820f12e625d4575938d8b3e4e325d5c20717562c945a985db17fa2d549e3c59f27be506c43187b90ee6225a5d5c207041e4f1c2c685330b3e51c45d987b50bc225743058ba90a162eac384845311a551c62c6816f28e2062c5fe940310ca25749bf9502a8e32ff457453c782de081c9e3953f176a0634a388854a78f167c2c6816f0bb6081caa893c70a8d554647288ed242e217c9ec941fa7be2eca623c5e112ba182c62e850b00da52e46314b4f80be311c5a7941eaa13542442a541f98ca175c5a68c4b1422240c48292fb2542507ca2a8c6aa83f4e845ff941eaa9f030c21d88c7000d553602380d8aa9319543f253a1a52a105c3de9256969f017c62393a12a922d3c0b7954718e2552e2ed8c0328a955268ef890325f6551c99d945516a9551e1ff9294a743176c9d08b4f175e05bcaa0d28f27bd4e869d08b2502de06344a483b917494e868ef89032676485ca0193a10f362d529a4c0fd09d5315e44482a0988f550402f87b1175a080c6328ae30a022d346028905259a240c97d8c691412282c623855128aa4fcc63587730f360ffc40388030f521f143e1867529e51ec6aa0805f0f622d3c5a98b2523be241496692a112064bec2f5899b1332176c29987b928aa4fcc0ea87d1115a2d543b980c10dba125c3cd83ff100e200c2dd87c50f861ea4266867526912d1e26f853095cb1ed44aa47b1aa82312c02f87b1175e31bc1018ae5031a05bc2ed93d9127621643b9937f11d24e6c0d48545077e01a403684330aa24ffc62b47b182de176c02f8c05120a241c34b937f0a8e1dccaa3954915d206343d88949035215440368b4718b555260b7953caa8f05bc60289052542080c9ec8bb2a49b1b3c9265541aa8255165a68c652a870fcca065541aa7254045a7553fa7b231daa9ed3d92a7747fc602553982de176ca9bc3f3128d54d6a6b84dcaa67167c56648a18f7a4c743cd92951002105c45055318a1a1d7aa97c383079d534648289070d2e23349bf94d0aa5b0ee40d5552ba3be54a6a608902aa4f1434273552580ba504aa91c4310b9d54863cb83f5272d547e38d8806aa3b534c508406f80de046aa8dc5d30bfd546638c84e2aa2f071c3fb55158316544e3cb93cca71b1ef43cd92951002105ca0d87af0fd21e243c1867527195446a7b93deaa1f1dec98f550d8d0e1d0aa85c3fd0e4a201aa84d21727bd541e33a9368aa0b200c403941b0f5e1f143e186750cae18faa81c1a900da316aa38d21728e154068ef94d387e6240c90b9478a743500c5aa93a129970f94a3c53e7808e092a357c6a30d5e18fa128c25105294f1e3b9941aa71b1b2431f538787fa200a9c1c6b70f5d2d1e03481a3168e4ffa908c247189f19ec0048254989b09bc8934c4b98962d342c88c64989716342c48b4e9893231c43a4c4795c62d346348c6515bf01ac9c1471f9002200c38183e515be13720c7c7090f6a4bec38f87f501b60f940fc406388c6161202fc06300be063c622c5a125ad30e60ba8f9a974f06449e64adf91ba21ac0f04a018ef605d47cc49fda99622ea0c9d1d901b1018e0c7805f0b422b34626818f00c6178c02f85a10c1608045d3820b15be25742858c45188e0374229818f0bc6017c2d0860b09da540426e88dd10d64f1a031c05f031e08045d38c4f270e017c0c78201174e082c56f81931c1e142c62380dd12ba16843cd83e31e524e343d781b1242219e403184628c03064445d4193989e017c0c78601189208045d38193270d22ae1e788ab12b5064e02f818f0b421e6c3d786b7188a162ca81418f9872017c0c789fd1402312c0c95231a3fe2842628d34f1421312e2f3878b2461155605780d88327313c62585d50aaa31142c78a11120a4b349f38c3900be063c2cd86b3032631443da92ab0f5115569f3805f012e30e42aa818ea90311642714c3980be063c2cd8c390bce1e2c9a889fd1402112c3d587990f3a) (q (ReplayFast.packedGroup 6 0x15cb23564980ae093ab23c66d049d5916362962eac871bbc31f564180ae19ac127563f8bae0742b1ec9032a371624a8d563ba802180ab1cc5f30bf2085ab1bc7970b124e5ab1ac825112558ce12786912c6323f443f562f8156588eb11833ea4eb49d4150562d8b42183a1d7c5a70f5d0eb61d78567075958ae1569629805a3832438c8710dc958960539624ac4f00cc70656258d8a0d0cb11cc3b0541588602b9620a4830d0c92080c8ac4319ac919c3432466093ab0fc6150c321b92b0ec0772c37231c4145619814e0a82b0bc3b9076155961fd9564929305b41e28948ac2b16841058bfaac27168410681c0aacb080cab241f183e207ac2115611871a0e0c82e560fac1e0e341c19072ac1f41f41c39158ac1b3d247e1838d202d582e1c69184a41b16642f3920cac13112c26254d58bd25352b03c4850cb2010c22754a18caa5282b02c58f09de17fab01c159016e0092b00c58f0c0957fe4b2896711b24d3c26b855d0bfd4c162eb9305142157f62c784fb15c140ee75c9061057e44c281ac6ad0f593fee81d8ffb0e7240d2afdc1330282131aae1c00f003a036270ac65f0cc61f92703ce0704e2099413e8e049c0f381c13b825f1c29439e87391369c0f570c70350e7a1220ae47724ec9a0de439c1598ec8abcf579c84855f9a10e0acc76e55e1abf2578475382b51d15578615b95e0abf33b8484582b321fd57de15b91a2abeb06dc04c55f38cc2091aaf8d3df13b1480e2c49202abdf0f2c88255ed9086243aaf5c1ff03e9280e2c48a02abd3142c30555e79dca0acc88255e5841a4f82af1c6650489578615f9052abbf011c1214ed987963b62aeec0b3267d45fe36a9286a19745a41cd90ca9da745fc6368ed2abb7450c1cc911cabb34764a64509da23a449c1c283830702454c7be94cd20d541a6112822920b5416682c909d056241a2aebd06b1d2a0af484f55d587963fa2ae9d0172ba30e047e155cfa1ee0e0482d55cd817a1b54ae5c0bb0b9d572688495c7a2860ab415882af212a46ec6368ee8ab8b0ea485e55c384d6410aae0d00f07023edaadfc28d048555062eb9540ab7b447483b82bb22e156ee1f99168a09f413cadd911b055a41caaddc2b1056a41728adc01b0309413e87590d30576413a83ad1d92b3203627c3d35103093d3e8ad8f8720ea0e447a74f87871e0e347c3515ba2b63dfc1c9906cab73198412255b7808a0612adac04d00491e3e2f386f10f1e1f8aad9c4db0b5217fa3d0c805100e1e849b455b182123c1aad7c04b0ab156b6025804f0aa556aea948a10ab5313bc5fc45f190ce236443285f101ba114c46a85ad09b107660ec8862ab4f16c426b55a597fa2f02acfd3512b3e4d7aad1d34127b156869af935102b6567e026817cab3b0fcc8cb551787f2545ca01559b8d6a124a43bc5310b2f165c43b5599808a01242a940e9aafe03a2acbd2bb0fd14eb632a829881d303a424ad57f03f207dc0ce849481e34eb440340eb81d603c40125595811602040124c6d808e31b2ac9d369275f200c9d78804ab231644508558f91fa21d2ac6c4f515c155861019560ab17172426255898ae616042485587887622fc41a5585aafe0de2aa2c0952a89560e9899476ab031e5c9cb557f8392066c0fa49fb8ba627eaabecc49087555ee2968150a87f0724a1f557983162ea2abbc5e92aeb1bfc3f4554f818a553aab9c69100ee55c64138920aadf2414602556d831a2ea2ab5c6f70fd155a62e48804aacf1c243fb5487833a521aab2c0f303ed558ea2693b112c25152ab0c3fb2abf03cc0fc54e7a9ce183c2b8857326dd539e2de85bb07fe539caaec3ff1005556e1fd81f888f7178423d555982de3d22aabc7b90fa1555690b92fb28aa4f7c5e2515f86e60fcc8af5553aa6a078aaa5c7032a930ff440348eb91d6151aa6cc6d9105d4ede2c685d90ef64edca6c55458d6a14b4247553f8ae6183aa96c3f317895346a68953f2a5a435aa9fc2ad05723a9aa96c2b31d71534683094d120a5548615682bb21fd53be15a9130a9a30abc74554cd809652e6332824aa89f0fcc80241abaa7e06aa9d9c6f705d94cf60c5933d0ba1121e03694b888ff121c23f85848cf319e433b8584a7431c9c19152f58ba6151a391c72309cd4b2e32b9548a57b46d48b18389212131d63cb8ae195c217fa636c66105d2092a625c46f205d311ea2f894e876306341b983f50f2e51349d983b09877220c44848ed8bba0752450c5010c05119e02f88ed08ce319ca9988a095cf0ee49e748a198ce2d346259545175a22845734ba982da2522450c18d1412282c4508c6b18761ec4a27884a95cf2b9c6334b5192561b92573cc6918ca312c051952118d5028e3cd80a2940b133c15047b182da54b2233c8ed08ce1ec4a998b5091cb4e9c2f185230dea5334979487b8dea21ea3d8c05f08ce23b4a99858d02de081c1078ae71762062c3d894ef10ca4dfc0d4806d12ba31623d8c20f15ce081c5d887b1188e31ca3d8c8e50ee6167ca0d8bfd18e9119e476805f0f62119c5028b5095c3514c4814a058bb628145aa8b45289a05d40e98a0d90ba22a2502c99b13322282501d3132a35119e3d88c4b2742119c6364973a5424af20c3c5e90dea13120c0c187001a06024a6c06b15c1119e233818d129a0ee461e494d941a283c0b785db25961dcc5d4446780be) (ReplayFast.packedGroup 6 0x5949c85779808a05fabbbc34f00bd237646e886b11755dd632f8700ae5b15fc2b886b52e595dce3b98556aee318ac3804cdb99b613ec2778cea99b7337c27a8cdaaedf0244bb740bb8d9e02eabb7c36d02a15db691d84ccaed71b74b5582b7057a4352475c5d911d55da69a785fca6db17549b653dda7ba0f42bb3c52702a15d96207943103a9249e49384c6aec7149490d57618c3e24fabafc52709915d762258558aeb7149c0a65759893a143c26556eb9172103ab74c33d081d0cae19596eb2dd22b5ababc331081d5d569f980c112b221744765753818e0752ba8c3330825112637087cc80a311249a995992b5a014295cd2b903bd5d3e3dc96ed0f9d5b4e19e80dd2da54de6285860c96f74de44834b738baa2842557caaf09f213fc5b94aaf955a13c45574b7796ee2dec2798ab4ae9b256c9f9574b880a0f7481349579272255aba4c52d0ec55d1e7ff8e0304de3f0aba2c33908255d0e7638e3502063c62ba0d1691f3e0e1c84a53c3a7860782b9fc59d0a22182ab9ec29f07a15ceea3893dea4f3165493c57398b3a1164288848ca4cb10bc932573791661042b9ac34b00bd5cce98d88008a33146490d48eb82e223aab98c2ad21215cbe48080550d055cb604a8492ae57011cb8348ab91564c7ab94c68104a94e8611393a09eb318e431a84311eb15c9e1469718aaf7024cabd57258e922002b91c06d1c0516ce46a85b2ae43012c12443d58442088c1ea571f80965c3ab8ec0bd0b9d5c6e36782a8ab63380cad88ffe8ed31da43e3445d88ba021c24844d981ba1362b8bd71720255c6633282db2ce15c5e7a181a31c015c560c581dca31b449c8c68733230d15b62b685ceae270d6c212571180d2053ab87c66104955c361b78422ae171b741785709a476123ab83c66504915c164329402ae070ff48cb570188c213aab7fc7bd0fd1497e2fa845924bd5bf68fe931eadf708b484856f988b61a12b7bc3fd2a3d5b661ad84208a27144cb6c56f587fa1072076c45901d95bce1a6841cade34d4c0df56ef83164f32b76d3d1081d5bae19583310aa15ba619c83330aa15b9e1f496d2adcb2ed463180dd15d54e8631882290c6e4e82b71c2a90c46092ab70c42f0a721612b6fc0cb01a2009282cd0592dbb5b7415d82ad22215b768a682b521c1442e76285411cb5436e86d82bd055e442a86dd147056e436ab6dc56b0af20702957c571255d44d689591350a823dd289cc541227101f602d803d013901ee03d800100f95b6638e9480adaf278c4f28024aa7f07dc0fc85bd2a7d52be28a94ae89d303dc39284e8ac430994b1055ab8bae56aa3d8c18d0f6158ae1579618abeb00fcafa52038ba6480aa77c26f2c5514d615694ee82ab14d40aa449b8856126a422c42b108920662158818ad9717dcb6556998cc65a62a92c2872a4957a62f095e8abd7065caf555bf808256fab6ac59f283508de10e8236922300d4488569b8b2a5a6aaf2c5a12bc9539e10394e6a5834b0496c55a78e12569c3fa52c38f6a0fc496156bd879e22a49d892a712c25af2b69d2b903c15b462fe84fb121224e43a256cf841a4c3a92fc53724bd5b360fe8197038a4c349dd56cb8a7210bc2d3879b0b095b261fe9294ad8f16442c68a7ead8b15ec2e748eb8ef623aab61c5950bbe4d42b60c79b075d5afe1fe84229f1f1484b564f598f8e173a719cf4f1f1e0e047ac4e1d851a091a703c52d2d5924367038e33121a41241378e1cab13562490255f9abf243eab5ec3f70fe6159c0ef56bb87ae0d8c21256b98022007c06c8527030d5adeb5a90f305764352b5ac2ad056a4492b59c3f713fd5ac62868186ad5f13b40c3c42d0862061ab56c42d085e024c2d2848cad573adc76a82b11d495aa6218842f2a3138ce7038e3320ca09748584b4f885a10bc5a756a78ba65004a8d56a5851e59eab51c5990aa55a860cb9316ad3f2fe48ff8bfe9407280c0ef569d82ea176c94849178b4e506a252c0b3122d03b607684a509c914a62898528ad37177c2a956998a9e113aa79c6a129e524ee2c6893a8da319d4368863ead2f167cb4ac79b2a091f5619a96948f9b1f342d587d4ad2b1b843a056939206485c3005691812e1adc14e53138c064c4c0f0568faa52180ab46c5ab26d95a2e22784c4ad1330941fc8b96ad0f1c5c388863ead0b0bdc342568386320a6ab40c99b13825034507523380ae48ca480c21f120159fe9398238aa4b04d4a92567d826e03626dac229055218d40124d798432352a6adcdb51af20aec6ad55f3808e57ca69dc5892b5534e669b8d3b055a34e2b3dc65b2ce3011c1234d6f8be615f42fc856d2ce207026a3cd371a8e0aec69d4d259b0a34941578d6eacf3196c14896778082091ab35c28b2cd559d6439882700e5589641388729a9f0abcb124d098ea60dc2683c67f04a934166848d051a9e09cc6834d0584f209b46824d099aea355c1378d08ace7122404e5671842e04cc0e1566f8cf60952b36c3e707ea0fcc5e9423b8db208ea406c64b101959ae33d966980ba0952b33c6c10541599635e86e4a3db13548f65663807e0272b30cc3b0689597e081805300e5071e0e387f8a47f48fc9294ba78f2e2e9ab2ed2732c95596e2c78cb2a8b317743dc9458acb30154b23565781560a82b2ac109067d594e2448530aca31b14150564f8e6659363348690ac97))) (q (ReplayFast.packedGroup 6 0x94042848ca5eb059497a58a58f760dcc9da58a3832e0714b6698a18256627e0e481f2a0033cec9a69000a94f0834b164051812616942f284410b2e1484028848d02f2499406694a6abab40acaea900ab13b0ad4934589b8a821e063b38780b13362641c6838722b962667c883811f11625e12e826f216562567a49893870e402ac48d0911f360e1c8b1588f9c9a11bc8cf588d8e661ce48e8588b82b20732a46d48d0c055a4e2eb96930c056226112822705295896b128236b10f4a844828602b10b082404981bcabdb57b408c52aba55649e2c41d61b08754dbe0ff81970f364dbac40c1c50382016c01f9602b0ff0104c3ec65b04913fc67f883a91fd561eea4d809110a60a52c3cc53d0a6e0612c3bc3fb0845524e3f09492aab7065c0ff955aade3166c0bd96f0b0eb1dac1bd5561832e5582c39c197261a07cc0a781c927754f262f3878f27921f8ac38c0530052040c03b586f8c8619ac23887370d2161b632298551201603627b9834a07740ecc0646d78dae0aa2c35c373076e42d2a29c7b507e24ae4207856728a561a646b92fb09b55e262ee92a1259a4f64bc4931eb0cf21544a793d927e65e260b29788afdf1e743cc863f25525fbac32d6a30f21618e166985306fa006cb715861814a032204fc05d0506027a83dd05f20f60994822585f9ea20e2c83f503bb0be40ec15c8ee0b0bf0afc15d8eb8b01b422cc06903a9f733f0479885411f716176340806287671e5c1d9585bad0e1d6a4fec16d128d24f646b921713f924d649a893d11ae4d3c30186050b52157426b58598bce1ef43f14fa99f52463c1c690a0a98705640be45638a6e14ec3c844db89ba136c2b194c291bb1c74bed456589ee159448188dcb0af065c10081f8b0ab21e445f843ab0a7003400582cd055218cc1be495f8c96257ac28c0290c86613e237843ab09b0b44b87584b82025f7465a84ff199d61261f793c125e1611e1f68191257161162978612b0871e6c30453d7867a4f5c45058418b162552968c55f25a160fe0b78946b0730fc4c1c583d8f7a1c94a7d583b876a1022a2bd31d2f091aae355869f26d1315e3dd94570c09206640c8c56b073485c0f058378a3e1ac437a87588acb235c90b856480df0cdc03748dd8c0618142d488dcb06b175430144d9afda240c26c5833920a4b34c18c5d52fa547ae3c6859923d54fb61fe93eca5eb162497a45438b12150ab96c52d2e5901f608f807ca9eb13e4a7a50758a6e41d24afc03512bd4b0e2ea92c28be313cc2f84ae7831a2b9a964c58d2591141e0178506aeeb5dd4263582f8f365bdaa5ad4b5100d60b63b084b30eb560ae2b187f8b053127c36d56fd8baa5bf45b958278f164d72c12c6b70921608e3b58790b04317548fe54cf8ade533a46fc19111bd535e27b97ed2c79136606e84f7303a18142d4855d03c2535c26c48dd8ac2037446e84da961f180c8ef8b0eab67200c1f280dd09ee56cc2b0855d2aa5607e1da840cadd75bac4874663ac0e010c22786630f59580627e9600b03b13dc30197ed1205606e37c851f0995606634f845b0915605e3798762b02b13d43014897912e22c2a29d453115d604e38197dab0231ed4c07c3b525c5603615e8e8ab0171e743d758098ef61122129c2530535601e9c081a8b00b1b3c38057f38a9e5fcac01c65d0f215ff6bfe9136aebb52e4bae824ab00310c421684ccafff1ed43e857fd85764242bfdc7252fb55d86bb0877cab4f1fdc2b195a6af7347e41848508ae031274b804cb199625ee465b4cb189f632c20d6c06b03595fe695385d0a5ab062c96a48df8f2e237abfbc59926c15fd6358848ea6d74dac4b357f3a93e13320d6c3bf03595fc633184c4afdf1a943d457eda42e27fabf5c18b03c54c0e28093030c0913a628a84e881db14540764b0f89ea2c3abf4cc9309ea327a05fc4a1017d5f9e26584cd088614c2a91c5392a455f962808604afc71b64b1357ddafba2bf42808cb6afc31334264849d0a615f7e82d909f056e3a52beec4fd09f62c12bedc0f70a1e5f6624e84e6afaf1bfc3f551fda3fa1f422a1c5d30a855f5629e853b06f95f4e3dc97d18dc21f42be7c49d0a1a132abe6c0690385549e24e9526a79717d49e557cb889a154abe4c49d0a25488e06e9222af8f10ecbe2c8bf1239159606e81dd0aca1372a40c7250a1312742849480ab672004401870307ca56cc0f049fd81ba27f2be1c0dd117656ce433921711b2240cad95519893a1434a8c57c18a3654629d1c5e927452dee2778b7b2c095ee627d97b8996313d4658482f905e0322600c57903323002a76c57129d95efe0b78546af7b003c010817caf770c6c14d57b989de3302bdbc00d0c4a0df2bdac2b51fbd5ece7e182591fad15a622985af0ad15ec6972978f08195ebe0ad97ad80960612b4cc04d2d315eae199840eaf530afc7fc57a189f65e82bd3c4fb0c095e9614d82950d52092abd1c667089d5e864819600af3f0c543ae579d91fe21fabcdcc51116d5e662f480d50dfe5d62bcbc04b04855e562778a02af27380c7e1825d1fad01462d2817b00a15e469df935eaf1f22c495093f4af1b24cc206578ba80e477a9c9c5e327255e263b99278af0f098cb2c53438bb64e6c0b7934289d3116427457858f7a4faabc1c5bb10055e0637c836705e95dfe0308254aefb197c32e9350aef7) (q (ReplayFast.packedGroup 6 0x3f847f18fdd1f8a11bcc2881a300aa231c41480789ce7095c1558e57325239f473c8dcd2e120a043258e7b1cd639cc23780550346620c03c57b5af6a4082c9dc66b31fd380670082b71bed38760208e1cb2733fa41598fc2b26f3f7c1598fb4b26b58c43495933904248f44805931a06611bc8164e6db26239b41568e68b2630ae41578facb25f5f1434a592d8ede0df2c95d92b057a0adc7ec592b9fca0abc7fc59299cde39f41588e6cb24f02448f7521f8c9a487cc4e5925881a22cc9bf9346b2470f0c5d4563b8bae031cb1d44db90d625a443388d901ba1c2426d4c49989208daad7c04f2b5d55ae1eb956ab243176c0b783e9128d647e1b48091028d078e0c8879707f2078ac8ec45309e613729fbc5a727ed646e1f8940ca6a7083c90740e981e603a4acc9353028d6466a9d9390af7f176cbdf5569a7e206baa5ad5692969640e2f0850b098d514e2ed816f03a14b1635b9902a51f081c9f04bab8bde176c299942f0f762eaa428c16f0bae164495185fe8acf17741f8945310a24b142b3810507224a3c0f059178b42178c305878b241a47743d4879d0cb212cc8f25915a42e077ac89c1d33223215495092fb120a1fcc2af8a10b21f082c96c456787e2075442a921725f6077c2b39484b21b06f49578489075d642e1ac8422a8770cb4a1d59098b4e5b32c50c19703fa4c34c5093baabdb57b430157cdaf9a046aa22c19704025112c83c3fd0b4e5412bbdc90525425deac82c09103855cde9bf9736b207168c2495881832e6202b90c6652e415e0e3cd9783241d613e322984eb20348f426792190c32244ac7fc24f2c621a3a6edc02f1bb563f62f2844109895dc620080fd101217242e684eb0b0207ea8aad4d105d6017a5d7d6cb14b52c9659291552ee22eba8aad155261d572e05e86cf2b9563ee25987e4a2ab2c948aa8bb52c2e2e92c7cc78b0fcd455620284670bce2c9494a87bd082e1f9c5d2878706e60ee41bd9154aee32e94a90c59128d33014483942da6fe1ec2208c3ef252e104293ac6c1162e029c93a45f1852606f20f1c5f103c54b261b98bc0a27f1decc6e432b8656017c89f8c21066a2b4289fc32d065e2c1289dd13b227e1cac89e51e184be423a600cc011f5d413615b904ca1171884bb84c019fb20acc73748cf832a3002428c3f10f6a4b942b392988bdb114c2f685930a6605bc2ed92c903521dcc425885111de233c3c994692859418683091e123421cac8d15061a34a46ac39b91ae8a6b4184a90853521ad4186830908b0562414ac77c5990bce19dac73d17d2122096c8645489832e0714b6681292911637e3a792b0b06f072c0f957d181b25c962f491d8ae130a3c509555388a613cc06e9552adb30ebc32b8916aa7b0ed494d490d8a5a1ac4b84890caa3b176ca0c53798b4e4e0a98ec5d725214b0616c95be962f193415f9626962b178c98e4b118bc24de2585c5dd2fa12c061df917c95e70fecb6c4ac382da54f2558c20725b1260e2ee89fc93032bcc4c08b0b1602637cab18b1693032bcc5858b011306260455883b9031a54745618ba92c2e4b7c5888b1725822c52a8ecaf3156206341dc8b0b16022ea4b0b8b1129ce2c5aa31c5d72a392c4e3dc83ce961f460420a912696172c3c58998ef31ce5c9458b83ef0f2e63e458894631422163c5858af3076a103445792fb0fee1c0cc1b5463ae4a518458b4b0fae4a2c5ca3098e72e4a2c5c1f7879731f22c4430185fd161e13b4585845928c647e438180fd0fee2b0c4b392a723d1636e1de934aae4b63bcc738b11252a0f94b928ac331b6503455858f9b1ce175c5884c518abe3142c7bc3eb081963a69d889610fe5639ec738ac331d24a6a98ed31d292d5116a22962cb1eb1ed4c6b58f38a165f62c40c2010b426204c2b58f18f2e0fbcbd858e7ae4a2c5cc738b1528824ba45585725a8fa63ba98ec7bd0f365c9498e87e2b1df639c58a52b1a5621f0ca7d5881b10207d2c76d3f331d71dccb6a58e9876a2bcac73d8e515e55e6e2ea85912f3662aac72c3b507ce638e3dc930b276222c49a258e187ba45f2ba2c3c12e89637e9b78ac3122e260c4c098db162a637c58883fd2d2d637e2ea87b90ee65cec3e748ab8f7222aac6ec7b906e622aac6dc91713062604303c79b0c0e2d2233bc7e70f521eac33b92bab1b306640429204b1af0ef49715297a52e5152c6ad1b1212254a615a910498af54a462b48e58a461bd42f187e90fca23942e497f0902f49f440b8886a8670ed4a1958d38de618fa5bdc58f08a62deac68c6550f51033e06780d700494dee0fa937b03f5633e1a088931026592a92ad255122563363cd8806b19713042ac58c99e7a40941c8900cb18f196422756578d82595ac62c46d087520562a0881524c5141639684d50a09630e1c3838b1f81630631586b8acbb1be4264516190361dfa032c06704aa01942c2508facba08e2837c013001602727cccf991ea6423c1c5906e9f3345847c083891f3145861c9838722c162fe3979664b17b1cb4b324fa1806e00ec7d058bbb17600dc01d8f92b1773d4c01c9084b173054c0bb5625805e589403b58b780160a8c12358b58c8e08e2c59c25b047162c643f8889049e001415058afa04e40acc56c4151ffd62ae1de9344a68f0ef49a358a98a5616762ce860ab14f082cb16539f8b264e7a932c5a524ca) (ReplayFast.packedGroup 6 0x42ee06998c68ff31e5c3dd944d259e1fe285ac6090d660d5cbf786e90e221d6a43dc5e910f542ae82283872169151e2ec85469c2f1e7434c87ae9c1338ac70b82591c1140de1ad9876a05b22748f34df38bce14dc906878b284e1ea4944842d0cb20134bde857b0f3a1e64a61863f257637ca808c7bf24ad401e01f94de9feb179c2cc878b271d3fce10493b89fcf024c9de98d9037a0654ada4fe386b65afa7f0c3bd031a4d0a7efd34127353f7610491da9fb7070c04882168d4f1a9cc0b4fd98032008c0cf96e09fab0ef4b9b939e9fa71e6c2d186ab0f5d3f4685d82712155151e2c585469f9714842654fc98f366334a8388029f8b1e6c95883ae9f7f1e6cc8345298a5231827ddd20d0f16179c70a94ac9f5b07e40fb85830b9a55727d5c01f00460734a914f41a89a22a442e951c9dfb56e4af187e4964b10142338207164939ee2ed983e9ce701b42f64e6b8f2e06441f698a49c03157c9da4dff8f0a4c6a6fcd381268d37ce36687e29b9b19543a387009913015c90c80e3107221f2461c5cf0f7a48220c9cfd31f86064c64482b705623bfc7f98e790556011ca5c96a50f511a4e0d1802b00f11a3633586912c62486225cc72d0cda1354072870b11fe20ea0c9cfd31f8612e40c9902719120adc15882ab0d1a3fdc73d90110d26214c312924305023f44747839b200d1a4e1558047297240dc808806908663d040de81a307221504349468d99120adc36e82ab0c365c24c94461b855664fa25cc193204e322415b82b1055612e430d8df91b9a5a946ff461b855659e49608ff689733f4c7e14193a04e10cc64482b705623f4c155861b08ca11bc23588c31c0234d469b8faf1cd237cc7dd868d008a036425c80130036026c0dd8f8703260f82700c04b299a38047378df91fea04dc06c84b90026006c04d818503764d42700d4cd00964b046e68dfd0d1a036425c801b030a05f46fbc59b26a137d61cd8f3291873f4c64488c30c360aac15b8e6908d611bc1588faf0d1a37cc2328687007a0364009809b1bc74abc1d748c38dba3804a374693a4562d72346c135027a37f230dd02719120adc1588fd30c361a347d792431cdd1a3630d90270d1a490c64490270c361a3432582b70dba0aac70082432582091473f8009009637343108e57242a22f491e890104aa39aa346cfd30c36322415b8e690d263eac69b8d350c960c0c7df868d0876009c01780391be63cc409a805d2a4a02740d985a52e511a36334872b118a1a32349cfd30d2624c46f946938d263f4c64482b71cd204d47d982b71cd200f433582ab04d23eb490c85551df91a4e3358fd319120adc734864b0556009c0178df3026a155477e8e7304d21a4a30dc64b19120adc7e982ab04ae186c013802f118637d43358de31cd237cc09a85550d263bf26f1c8c31bea19ac12b864b056e0ac414686931bc5230e12b864b056e0ac47d78df9050637dc7e3866b0d2764d490c461b99120adc1588fd305561a4c30d866b1f8a3ebc7378fc7008e0a0ca5c8fed1bf23ff44618391070a4f9c79b8fd91fd53f16349866b0c36322415b8fd3055637d47e282811f9639ac02394b91faa230c1c8838527ce3ccc7e48fd98c4a3a3a7e2cfd30d2619ac3348fc48d27192cbe382570c961a4a7e2cfab06063efa6facfc51bea0a046f94fc5850e0a347d54fad8c966152780c03d026a15526fbc2ab1f5e39bc78080413281378e1558df31bf237346f18047250924864908692926311bc017986c8d1b248434648c38c9600bc13f843b1186231449889210efa1b8434a4c899fba40b46448fd31f5a1b741558fc51c023f9c12182450096010432d8f351bee56247f1839104fe068c59c4fc59fbe095c8168fe10c9632242328fd31f5a0aac7ec970925820a047f18df71f8a19ac7ed4fd99fa63eb48168fe10c96322423282570dba0aacc958fd93252011ca5c8fe727ce196c7f187390d2a247445f92151e6a5e8c6fb809726ba060290ac03924c540b67e98eff1f5932267e98fad19123f8477fc04f05564852644d02d1fa63eb4644828f1fc60a047e2866b1dfe190c12b8df708de3f6e349891d117e5e8a644d02d1fa63eb41558c892e123f8a644cfd31f5a0aacbcb8eff1bee3f4c7d682ab24523f842378f3504860034af182451fce18942a08c8907160df47ed4c8999121794ad7502d9fa63eb436e82ab325664a4023824305563f4c7d68fd91dfe37dc12b902d10a6196c3338fe31fc211bc39c984fb25e5e8e017984ea05b0aac7e98fad0dba64acc9480471dfe37dc79a902d1fc25e8c25f975ca2c34584424502d8056095c1558fd31f5a1b74c959929008e64f446388291fba068c816846f1fc664fe32d93e6b27b0aac7e98fad0dba64acc948047297247547f34eff9fa63eb436e82ab008259e47f18643327a64ac7ec99290e7264fc12b82831f8a19ac347891b247a592477f9941823e1552c9fc2ab0082090ac9ecfd31f5a64c615595beac67097c33580572c65064e3ec87df032563fe335805731fd301e1448c06b0a319ac02a98fea50b02bc942502d80f201ec02981010aaa3bfa7e9c2b51fd139ce7d982b51fb9380615595e3299a1994a5c93e704ae009c02780411ce664ac7009709050261447f28f43205a64c4b8b8fd30442029c214805500f220844058153244a4022c28c2b71e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x291c4ea969d14514ed68ee93158ee64fca8b6c3ef2b0141fe83f89d5032e5b2c53d916d14e24bdea3091dea2db05c4523842d241a29e4c088a28a0ff05c4523953d145138ce53c8a77a41a29c252ecf4f1c660e0c1c3907e909717cc2cf96e083570a44c3f4171a62a004431c80230c4e05c453981850356269caf296130f224a720d5d31514e205c4539859f145216349db87b114f2212c947921727be27520b8c0230c720df4514931514e200441b981ab134e060c0b8897f87723dfa0d5c1ab14f64c5453886390c4e4dbc48b96cb13aa1e440c483f312fe280a0d5d31514e2162451481ab134e297453c877b25ee27ec4ea8165256d297698a8a290356269c2fd897f28c245b24bfd6af14ee13ec2808a5d1f1e25fa0d5ca710b1205c40c683b903554d8ebda8fb4a6830fec101990aa67f05bc7cd5315945210b49068a79262a558c53d936f25be275298ad33f14e610b49068a790b324c5299fc42d0022008cb4d96cf02f94c564d385d5145210b4008802302fa5dcc637528d8b16286a8f2c42d02ca05bcb4d8a70a2db29c4a8d8a7290c3175c21183e510c21742754cea905720acc86c4ea99d760ab475451238bae5a7a7eac2d92bc53eee2f393509d4b062c9464c778bc6182a47fc8ff111112e635e84b898e71b349aa4c6f980a05b4a454c698cca608a631c2cd2dc50c46188841c98c31b04b154c5f820a3ca262dd30b02ea4fd262cc5012c75315675b8e89055a3a925a6cb4d18a710b49064c3f86e6402a5d9d2a111d92ec65b9855f29092d362cc8fba962b1be43af4ae381e655941ac831f064a072c99f4adda69e3012505c26d2165282633c87ac933745b48c3839b219926660cb9926929b17a49e548db86da1acc3b147ed83e6172c9b144118782104428b8569840a4b6228bc3c10822257496c82070402145c4cd8999034e15a45a6805f168a06041da81751f2117b69e094548ad3167ca4b85e311b5145e96c820700be0804a4b83bd0a2e15a42a89405129a38fa2b4d20d284e10b42cf94970bc65ef446d4517a5b2081c02f83bd0bda449c96c9497040e017c1de818d15ba2b8c5058a0918aa0cf42c9939f18ce212c3f68b150a2e4bec6358c5f0bde1e5c2b492ee95bb063496c820700be0ef49a145ed831a4b64103805f077a17b49a189808bdb0ca496c820700be0ef4a4b84ed0b3e2b34af4947d0bda316462e840b18a517b60c6806d1faa0fbc63585ed18c5236e906878b23d6236c25986a123c9236e906878b23d612cc3d388db0fc510461e08bb315ba1042592c59515992b76af28405157737cc233441188222ecc02f8abb020208440c883ed15ba0cf495c4add80be1684566953d187d2aee208805f2a7a2b74208805f17662aec105953d16892aee1e08bb30342310410849bf8a4a383a434d3f1273d10465d983c118b62c9410885a108222b345d8441180be1ca420883b51749104610885a100be2aec4e089bf082221a45da4b2587825794592440b867a0fbca0f840a98b70f04620c525292d2ece96c83c0975303f435f4b5384b6448a574d7bf292a193cbb04a1782de27aa50ac7bb26810f0650a83c116a654846204a1598c231ba294c18d06e64c521e0ca1517660f0402f8c6118de14a48ef890325f651549b78c76878314a46308c6f23be0f04a308c7687830f9c2948c6118de2ea457491df121e22e4207833d078231ca50ac52918c231bc8ef8903242e285c50a940323d231dc7df805e8a5331a46308c6f0bae4ed462d8597088205949518528a9c30ed49eb452998c231bc5d48ae90bae4ed462d859b0c06228427b852918e552b68ff81cea76b2ea45748c6118de580448292a1276a2ecca56890f1172310402f83b5268952b60cb8c6118de175c2cd81ff28df4efc0e053b598c22ea40ed93b5042e240c90b8a17142a500c7df8c76a76b240c90b946f0b364ed40e0546f98c25dec6374ba997522ecc6308c6f0bae534ca374ba99752558402f4ba9975252b463b4ba998c20f046378c4118e6175c5d4946f1766241448781fd254222e40e9974502ca526c2a854ad98c231bc2eb946f121e22e448292a11206229462081d307d61eeca9798f6a8df31846378a1523be2844634858f00a2316a294c6b10a514c6e27a94070c052ea6a9e8c4087b728442b092c687832ea45a998430aa231041e0840507b645f25d4cc6118de0ef40c68ba898c34b9c98d805f18c22ba410594ac98c353845d9931b00be167ca268c6101ba2b34639833d2dcd51362cf95e8a6374b9c103820f041a2ecc98d8ae916a6383ca26946f0b26121c2858c60a9c3537c02f92e7040252b65a983bd2959537e2cf820725ad52b6a5693d3176552b620283e3204e167ca56820526fe2ba4459939d159a31caa56d44d035e4b9c1028ae900da51be4ae8c5aa89b05b4620541fa5f6235c38484f92b4d2ea65d48c40a76b065ca0f441197620cf42085005ab8240129cdc19701e607ca4ffc33d081e0f94c4044db89b627fa9c0c7090f2e1fda9a0d3c10fe92c961038b25176514be2979496a6370844202846693d7164c4f552cf8bc2529a958d5ad29714a362c9806d29c1498e1138225052d1c3e2bf87990e1d491e923985ca4af383cb6186590902148c35c5215876e0dccc35906da0da096488b520382ea480a8f3d391251a077a8edc5891295) (q (ReplayFast.packedGroup 6 0x167ca4b851d1ce6290a0c3c1db030e07b62f0859f0be614e4011801f039a3d643cd8fd8830f076c2f9842d241a178ca4b81870a4a25b44c08fab0f7a176c4c883f713fa25e20c3c1710f92061c4ae81ed03160774432937f1132299c50b884a9133525c27685e30be6062c0ee886526fe03743e481db1f561ecc3de87cb14f2285c53647cb90d625a443388d90e120fdcc1584dc83db25740c380dd292e13b42f181db0be626cc4d284531f561ef44dc87092a6a5aca0f1c7cb113207b454589a702e248ac0c881e307d25854a9992b9131a0cf454c41e3832217cc1f485e3321e3eaca8987bd1322061cb6980dd10962a84533858b03c548ae2cf85f31fb21e6c5d389b88f9722642cf85f303da2a2c4d387cb1fb21e6c5fe89b88f9722640f68a8b02e206443dc83e90046007c0e687cb2da6077c95c886315d30ccc95093b1259a0f444eac7b90bba23b49ec87d10062029c064882b2ccd1f2e0c887b90f9217cc21684310a7227540ee85dd0bc2218c7ac92a1259a23b4b6a80c10ee61f2c26649e5876a4a6244cc9e503da2a2ca9e8a3483db27944d383e703da2ba444c8c4523cb2a548ded563146945b63bd92da988b080462249d5ac2a275289fc7bb0f722a92574c9af2a6626ca0f6c9e5134e05c457489af0b3e07b44b68e33840a2fea0f6c3971356176c19e840f2eca22bc45880c1283e4b344dc85e103da60044db86dd2aad2ba639489e502e218d431788990e4e2ba454a945512d222e4a1089f113325ba44c2499983fa2662574c20125b2065c44c8ae9154a1ee42ee931702ca4f6481f92a110be22c44ad840f18b71cbc3e84ae984021c2481f4a8b93ca10140b884310a72008c00f862f13ba17cc1f3953313c22a2c2f181cd1f56230c3de8ae913d12a2e4f28a8a95d3100c38491bc9517006400f801100465b5c4ee83e7151627644e485d9227d2a2e21696c30ee61774c6e89c893cb05c45458c5b22da10b457489e5241a27648ef890325f638cc4f091e513d24a541f289c9076a4c1a8f2c3eb270138cea158c57a8aa27a2574c1711516316c8b6842d18ae2ba43cd96cb03124b1c90b890323be175c8f28603241a51947194c5787d205c45458c5b22da315ca2d84f51506174c4254ae987d217ec2168aa5241a2ba28b6d22b032245b2915d339245651844f45339ad9606243cd85d522da48ac48292cd263e1dcc8ee522b8baa5814301980d13a213b4b568970a2db17543dc83e925324b1c95c8863242e4ec4966890326ae0f3c1e887d1263e477c3b383850d820ac44a0c6490efe25043724c5b9516269c0b8899518b61754a0396052456180a62dc9a7151626541f4842d136e45b490689ab0322280a545c9a7151622641f38c5b260a0ed44cf522b934a13b427a8b4f1365316e2c489ab0b1e2694008802302fa165a545c9a702e210b462d85d5151626e41f592e10ee65154ac089610b0e1624950933913552a2e2ea87b90b4e48ac481890525f64a8496687cf28aa1dcc9f88a8b2a1e28fa9f8c42d26734efc2ab522b8f72477c9158855114a4bec1f39455261628fa915c5a70baa581421681d30c0660340b284ed24562644b568a6ca457065c96d87730aae07040fe898098b7269c62d8aa5136e51544b3934f0bae47960b8960514d2180c27684f709ea2a0cb568b1ca2db05c427a8a831365316e216920d18b629e4ab18a3098b70f9c8ef8903120a229497d92a128aa316c51f4a8382e213bc27696af169e29a2425c42d1506483454c41ed8f3607b44254a67aa66257453349d5aa6626224d3c9a713a941fe2968b4e9897312c81c4e3389ea2a0a574ca9526322a2a53dc3bd27a527564ea8fe125d229e62168a8b241a2a92539c42d14f129c61e18ae893ab3f843dc89d531ea5e6c54a49d583420e5cc6b8a8a934f068420289a714e629dc4f28a71120a30144ee839713aa2762538c42d25424b34a1793d927e629c44ec4a778bee0684216801100461ef49068fab13b205fc2f1816f042a3d22539c42d07d229cc53b9921281a29e6548920d14fd29de3cd85f70342167c7ec4a73a672218c96698ed07d24db499c8863259a4a84216942f27b24fcc53f8a7182ca1dcc9154a4780da28a62988e50934f3f844d349d5b1d624ea4d3c9a70f36275442583bd07ce4d1445788b1114a4a8496681ed150e1ee42ee8b1311da248c9f983d10fa20ddc05382b70d821924502c77f140a24fa0f6d29503da4b624eac9a714fe5b1c51489d5150d28a6bcd8a7e940f0dcc1f39156934f1e6c2cc85f72dc210b490681a1080a0044011817d07ba154c2dd902703da200a1cbc42d0022008c0be969a82e310b40b88a47072e269c50391e5077a4d1445892a127b250bc71948eb8b1a23aa503c397134e05c45238a730b22281c53d8a2922da29e2514c397134e29cc602890525420e5c4d3842d285e29da503ca73072e269c0b88a47140e5e6c53c4a07872e269c2c88171148e275694a83e5077a4c120c3c523030d0e5e1cb907f14e608044ea930f14e127564ea8a7b02e2291c1f7907f14e608042d081970be64b6453c96e10f2652144b092a10bb251ba4eac3971133065cb654397a0fe29cc0b88a47085a27548f483ed10c64a8444c93f114e2177cb4d96c302ca1dcc51483b5252250cc0e783970bba030415c8a79140e1bfcc0053f182e2) (ReplayFast.packedGroup 6 0x1c0c3e58a4f135e551c4ee8fd9031a21462d1955314c51f2e2a983c903c605c4a7e87030f7a1e6cb6495b328fa273230fc5d717f2031ca00456581ba1eec30f455382e2061c0f683c90aca154a30fc4f90f9515962138565135e585c51a455393722a5427b85d710a10f260f6818702e20f2421385531372264454a861f10a35a7c51f461f89de13d4536907f1541154e0f6861f10a20044011817d0aa521460b8818703da187c4288011004605fc4b18913135625b43cd85f71fb226542d1819107e65e544d24913830e07b430f817110a20044011817f12c6244c0b7896512db0ffc10180f31f5925963cd85f71fb257c42d1921714c2240cad44913922605c40c381ed0c3e21443cd842707fa200c2e695652a6e27224b1c9af14fe05bc4b18f9107320ff47cf4963804618e41be8f88922707b430f8913004618e41be801102fa154c4d5837302ea3e22489c02303da00440be816d004618e41be83731f11154e3cd85f7085a16642a985bb2aba3f62428c96d130a109c4bc969f09ea60bc4c447f994ba3d3c1c2838930bd187e1e481e314b607b40f189a3030e293c0b884270c3e290c2d18c05120a4a84966855714ae4a541f2940d080229da2abc42d27b24fcc0b2816f0ee6155c525461f89de5a7c51143c983da061c0f18171085a1eec1e48a4f134616443cb83f5084e5634ac08a5314ae2a0c906885114950f261e494510c3e061c4c2934113b9187ea8a83c983da558c4cf41ed8792187c0f6936f122626441fa89630ff225e24b1d36f132205c4384855d1311244e30f81ed26de061c0b891e503fe5a840b2842709ee4a8c30141ed830e109c1e4817103da244c0f6881b030e0f24213817112c62614a2e899092c74f7c435896928aa607454a491393ba25c44f4856589ee19ca0f6c1ed0c3e15943bfc3fd2de5159630f96c900220f2400f80d90c6a0aa430f96c103da061c0b8877f12261c0c4b195e1141e25d42b289c092c75b040088627048e0a3cb7a49138c3e1e6caa4477f885a10c431a86270e021d446e684c70b7653ea0f6c61f0efe0ff400883c9003e07b406c877f0f365b0421684310c6a633494a88031b9a16ec26641ed8efe5b2c3cd861f03da169c21686390c4e0f5c3c88913082e06c440185bb0aa5244e30f877f07fa230e1a684228eff07b400f8023039a187c40d877f227e244c9ef93211185244e4e4956313d1228e754906320aa0abc746477f885a00442188539004648343ef87d9030a173c2be9317082e371a0f6c3c90c3e008c31c837d030e05c421680110c4e245c40d929d03da48341eb824b030a4c5c20b90953132228a0f6c61f122e4a743d4881b00320f2400f80ff0b4e18d4317913f1226105420b81c50efe59ac3938323053e0f4445493b1254e07b2489c917227e206c0c38427004618e41be88c306e60f3c8ab916711520e4442e81d2918728fc51d8bfd1391228e51a897909b2272240dc3f307ea27a23bfc5a70022006435986b1013a071230fc1e302e2061c1e4897d0c3e27340cb8baf149e13dc2138673a6d6515230fca4f07e613622aec1ff206d1266a7b81de879305c40f1818711860824c8583c902e2078c0c388c30c3e19cc1b784990022189c124855d07fa28fa2aec62f00320954011863906fa0dcc1fe89f90aba61aa339c3fd1541187e1f2861f030e05c40f188c3079208242d386730efe024c703920529ca06f40c489e102ca479a339c171030e109c30f83e50f2e1eec2c786728eff558c5124689885a0044011801f0032276490696d68ce713bc570461f830e05c40f188c3079218e4011862f00322a341b7849906fa09544f880110c4e28d412492148abb0edc83644998b4e18242c18fdc884f175c2ee85db14e50f261e485d7084d0f261e4818715162a52213c99b120660540b843c99336253c481818702e2078c8de85d728aa259446c84f52a361c242ff85fd2bfe15842ae849909ba068421383c91f1e10b4530920d14d10f26ab1945512c24ec41fa87bb07aa258c9c289650f2e4fccbe98b130fa20f441bb86df0efe24fc40d84cf0c3e228c48983b30ce61a241e44a8b82e2078c0c388c30e523e3c545499ba8be485c0c3872902e2078c4618f8f151629b43948639004618bc313801906fa4f7c4f4899904aa27e435c868b13352a2e104862f0c4e5b0435c83692d7d299e18388029187230c7c78a42918710b44618a57241a299c90b92fb15164f7c4e64a8b832e51545d74a67949e13bcb1e8a4a934f17343f148c3949e3e3c521858f09de230c4e685d52a21230e2ea87b9032e2ebc1fa8c74830f078c0b881871186269cb0a897c942f288cab18a5a934f269c62289cc934f17cc0ed80dd0c02269c52b85e3292e3eac27687b30f7a296c3e5953314a5269e3dc80dd0c02218c966953314a613e43e58baf0b064ed2461d2cf030d07b64b093df18ad06b61fd95ea830f05c40f18187035a0e5c46181ed29be2652461d4df13b107b60b8818703c606b41cb898d0022008c0bf85f3086214e400f862f00321784a99895d241e026c10381cd12e23eac4f089d102de07b43de806d118627a43848df0931b167c44cc20f17f506b62cf89cd13460e5c52581ad1c6625f20d6c58d031a05bc216889914ae4f6449d88590ee64dfc4f581a9035a290c03493ff13dd2266a998a5309f2))) (q (ReplayFast.packedGroup 6 0x592c879d79d0e15435e15582b110a63962865d1311d720adc86b5057aed65aac15790f29d5f5dac8924e939d260ae415e82af20ad3a4e7418e93055a3aba741c2b105763a0a858c65d0ac54266c1c8902a0ff1b14b2c922f054141ee014811100ed12e602b80a5097141b60ad817ea0cb442c75e4e6db042181262acc551cda417c15790509cdb0ae415990d4980339b46004a63866a298a831c38b313541562eb948c9c1300ec70450498052597a4fdc58913f541162ee97fe890f164c2434e6b876a39aa821c209323d40ce2c69494a0533d64a2b50138c966312804c79b2db13fee326989c9d7f194c75f4ff78562595a7f8c2d12499318ec298c629b9b1b246e64ddb80d2376a04fc041013d3f4616d96a49f6f0ba4af94fad8bca47aa7c7d6a902e13d66b5881709e9f10a4aa74f0589f2488a5bbc5e52eb92abe5578b769e070354bc04ef98bb2543a776c58f2f4d3bae025817c9d7f00ec21f4ea987fa1e6c9b785a7319a1c940b895050456089c4e283f32196460238ad50327bd11162848715093a47e42f486f510f6132c22284430aaa4aecab54e9183fe108a24cc5d7093139de19e92b9081e15849814e6987ca39a46548e732632328a739d42702ca39c60c891e69cd357949878b651cf6328a732c03d0aa9397e0b78b649cbb00f4059967c9c13194cabe82369c0f19347064e019c02536458b4e018066041c0644df982c20dfa6f8c2bb057a39a263ac26304c238225a9d11920e20ae47654ae38bca5f2a0fad2d70a6107c683e82bd1d1102ee05d85bd07f607dc0fa82fb03e120563278814846b2b8c11a907b04c209a48324ae395c63f44136827521612b8e822904304f6412211ac25904be2d4a05dc23501760fec114957f185636d400c80fb092902ee57180bb04ae08d405e800b05521b3c266922900865e4a571c235017602cc1fd8ae301b200f4023979298df38fc12e908098af17a41f04c2b8452002c00f80b909292fee12282430c46002c1544ad39cbe39941c28e5c95531934b1440bb81760fec17d8422875313dcb1d42d59ff60b54397873320650b567fc872b1fed067675f8e9105763baa05dc3fb2afe08d405e85f903ee07e42de85c70b9a072c05d8573032e0674ae68db5064a0d641a9835b2a7e154416a959900921314276929d0ee60ea4554893b15a50ea61d4963b16790ea649d861f18550b5605e858109d6132c298844509990b4e77691c9057e426211acfd7046a0b341fd957f18ad08d67eb8c7517f60c5416382d5059a0b4c15583fb2afe0de411a8e71075239da11ad57f06f21014637825b046a21bc4488df1073e3c126f8d2531fe131be7f6901318de3c0a63acbfb058e0b5416682d305563ccc18a8f37080a395c7a18f311df231be3268259247e589a11ac037046a2c5cb074bfb858e0b5416682d305563f5c1fd957f17f631d462b840504b237c472b8c6f1e8937c61c383fb2afe0de48054c759e6e3ebc1c68fec97f73ffc81f840518ae09645fd8e5718df3d0c58b872f24c1315e7db83a906f23ec25fdc259006e08d4437889106821cbc1bc9029075240225d7d7630bc2213cb454b4f8bae4c4a5a4c7252ee12b7e200872501fa52d2550c725032e100407e977103f615fca414a998b4e07fca724a8d8b1225524fec37307e606441dc89fd267a16ac70041d18bb603140b981d09517175c6374a838bca5fca53bc7092a2d29a62b88b4894c7031c08c49fb82de27ea489c19712252986107984489b713e426d4a5d8bb245b20e3c3f90f2e071ca014a47a806218c950951c94530ef49f19346944b1004bc14a0f840a483a4fcd4e92a3527ce28f8b4e93e31794b5149e98412108a4e0c5911bf125960c58964935f0cf4c2349aba9a6180a4d2c5d7266d266e0b289978ee6258a4cac3ff2bd526262b896f6926b07f40cb893492eb07f40cb93bc92db0f9cbb249638bba4f6442f895b263d24d6200955e922707f4aaf4851a13e3bcc15991128f9708148f84557a20a44dc15891b08aa7149c06a965c8793147c37c98fc83db030447641e3ad365334b61418780da24d42d18a4282e3078c0f683c90aa6214448987cb14ae17544d1817109ee51dc481921727be2734051817103c60f24489885103da268c3e58a5709ee061c08080110032155c2d1809b148e290a2abc5d528ee241496692a10aad24d6216842f00d201b4c128a4292270f2408089130aa605c442884f7030e18e4011982f07fa14c41be91b7230a0e648b549138aa61e6c2fb81ed0b465b8448980230032201c1ff819e9227154c3cd85f70b465b841e4810125fe10bc21681ed00320044489809909221a1c0b8885109ee1f2c38183fd100616ec4b189b3126a265a4b1c18909ee258c4b289e1137a24d619d89350e8525962c884f72f85258e27b842d086218d4317801904aa258c54c8adf13e5258e49a87430e7e0ca436e841d03e21334943831e9227168c9c148518aa61e6c1e4810103da061c0f18171002218e40118019149e26bc42883ff06fa244c2d18963270602624b1c5a3085a10bc317801909221adc4f8825500d6387c72783a91c75244e0c383c90202154c0f18a4f02e207b44d780110032026c53184f300da60bc51448518f3617dcaa589af13ba062c7ec83f310a11f2e2a9879b0bee0f240f6818703c605c494a94fd07ca) (q (ReplayFast.packedGroup 6 0x1fec3ff85cd03022e0c0ba8f7f1f060e7c7ae95050636528a355c6ab0d861ffc24d87c30f7a17342dd85f72bd6245cb6090090cea1e443fe887714322a3c4f1822511870dec1b983f30322455c8f3838d20e121de21696cb03625a8a3fec7ff0f7a108c20f834d07c11aae36180ff0ffe126c05487bd0b9a33445b787fd17a2065c9b381fb03fa2c1c3de8a5714aa1fec3e187c50b8a16ec2fb85a70b0a19f491b84e10c7e1aaca5b8cc30f4e332c27b877324051ff624d87bd07ba1ffc3e187fc8d8703fc3ff849b01521f0c3de85bb0d860f745b7858717a21ff61bd915e8d8703fc3ff87bd0b76529c4db89b52d2d03fe36180ff09361ef45478a910f864cac7d687fd19e5111e31085c50b76567c9a8801502ae111c03140ff90ee383c24d81a10f7a230ca73850b133e134407f499f82da27f45f040ff90ee4c3c0d0849b1186083ca7385bb0ffe5b543c6940702da1f0c3de932b002e089c00e82292f7a278c4c580ff01ba0c7c20d8efa918716ecb6a940701521ef452a932c90ef1ef424d87ff015221dc52a8a572d2d21de0b687bd29ce1ff44fe8be88ffb1634a8e942d10b11b0ea90849b81521ef4641849b0d862f0c3fe98cd0f7a2be42e695eb16c6539c65385d7147228ec3e185c90b761fec56f951f2656326427b8bf90c3e24141e092a10dfa074c0ea89a502ca0304650887709951ff63de80a919061734361956517851b0e24d87bd0152320c2e485bb0d86323c3fe88c316c6062c2c983f326a6329c24c84fb09de32ac64c97c10e3215fc4034947a9a617f2461c7fd0f7a02a464182090936107c211836307c11ff63de86c3191e02a464185bb15f21ff4a538ca729a658023fec7bd16c62be43618c8f03b6126c0548c830ffa329c10984fd0c3e230c1e047fd8f7a126c51c8a3b2d2d1b0e4ae83f30f7a02a46418ca70d86126c3fe894703b60d342108ea90425251e57c85d70782031c0ea88552fda520464c47fd8bae1ef480c8209128d1b0e3de85d7093602a464183e10d862be43fe894796c639ec4a38ca1121705942cb47fd86c627a2361c7bd0b9216ec9ef85d710c6485c950890303aa4e4406081650b2e3284a8d84ed0a02132c37c8caa89371ef405483fd190502a63de840507ba4ed405486c315f21ff465385d712162f0c1f4849b0ffe503449991b316c6103c4cf8cab0e6a26aa4cfc7bd147228ec7e2490b8f7a10044898b63102f16441de83e726091ff69da80a90f7a1b0c57c85bb141e4ed405487bd0d862be42dd8bc307d2629c5b18e7b137e3282361c7bd276a02a42e485bb09360f942008bc323d2218c90b92a112061ff43618ca68ffb175c73b89192ea607546558c8f07820304c0d46c381521ef49da849b08022f0c8f4886710821ff451c8a3b080a1f0c3e285bb241e25742cf9533191e57a465584ff193203740378c1529e64fc224dc7bd080a0f74a424223844617542f592a127624b34478975307a21f3c3e8842b0d8602b415087670c9222144438889122a126c49587070dc902a605487bd080a0f74a454587840258b2054c3e7133e161c3de840507ba4f8c8d987c306f6458c6df8dbb0f6602a42ee929b308e47a41cd886321924a8418b8c5f03a9161e3de840507ba1f0c1bd93b507ce267c8b1822327c646cc2c385bb138e17741ba890b0b42629c55e8acd17820cf489b976505fe0be418280c5018e030c86491051e52015c40b490ba76a17744e489c50f7a10141ee83e727c646cc2c387b3177e409c10b890b1f8a2f02485c90b0c06469c4828145259a316c89b499f8f7a10141ee91968153177494d984723d24a441dd886325424b3447881d50fa202a4018872f057a4902485c72d0e6a5bb43e8458792164ed43de840507ba1f0c3e283e70b0e0eec1de8b39133a267ca79902727c6085410d840101460d548ca919316c21ccc8944587a76a242c1f3934316be4c149a293070b0e22c4a028b5ca6874ed448585cd080a5e6c0c693d3177e4d0c200937b193a4d142b994051161242e3de840507ba242ca45c401290b0f9c8cb548388026332a37c2fd2209242e2dd859f0c16242c907546588025a5a485c4051215518610a9026a8bf1e6c2cf96d528b7195c3d7545787063e6a506d3d9141a2c4aa15d3bb037d507e0539240a82b1e3493c53c7a78e4fcaa03c023002210b40be96a2912f225c9ce54058bba1ecc2dd92a1259a074c98487cea80348ec3329864a7ff012cc3e53f18f5e0ebc2cf8214a7c71ffc8cb53ad8cc24eb2294c7b10abe14a29dac7bd076a1014c705383914a22ba9b5c3bb253541163979044a5cb1eec1f58c51881a4b9462888b6a67b060461c41ef83de04bc10b53398c9a62fa6e4cd331b9615046e453378b8614dc2db922d0902132a989c2290a7614e436786610c7d4c0e1329640a5af0d2495cc8932547247c3475299acce222449586c10dc949862e2857710014936630882b0191359e1cd8d66a47f15dc3d6522faf8a1a42915c8272829488e29b853d0af215ac0c281c2a42b14dc29e97aca40b0a3c3d651eb8c8e097c3358690a3cb050c09b82eea37b05bc64f51b780a6042403b516d8aee15ac3d65167808a61e2858c7dd2161249e2e185370b6e249a89fc5370a7a5de2898cd2f0346342a2b6c56b0ad9449612e802d071a068cb3a98b28973041c25c510b8cda) (ReplayFast.packedGroup 6 0x218c9d88b1302a64a8447680310f720f4490b92cd0bba5e6c9ab9319263e1f440bb86490d822126372892b109127d65d08c312a424b745a087bb186e27d4a9e8c2293eb27dc4fa8fbe9f032ff460b4f5d841202441b4987b052a196c14d476d86f661d43b691dc9d870dbcbb34ea9893a49fa3dbd3f50fa110d63db84350fa1380670094f09cef070c700c1bd032e085a62dce9320ce437c1598ec29763103c45788b725f64d3c5d84c3ba8e65d4a586cecf20ee0acc8774add8bae4a92503c3b5140d2b0e1c0838521412a361b98c10945f105494a4a2b882e4a524fcd92b325126d615f8e00935b0fa4bc649a98b461e6ca1a49938aee1b4c9be496ba9e61ea24b2c5dd2729249e10096a091b31cacb3248c38c9600d421d482f8e5652f2021c043124d20465868cdd01ba2f723ffc66105ba387425982dd245a48a414784928ff7191c13b8e0c8ee309ac2234721814e0974159907e8cfb1e0c3b844698bd2132a223c0292e5d0b9e0c98e7d1fca0acc7de42418b3216120f6c65b051e1ae20cfc5e9098d05ae0b895930e4d059e33082e710a5058e15881091fee30ec1a140ff8bae621c0e740e18b9216ecb0440df8f86173405488c307fa1e6cc66950b01fe55941bd819f02e203c424d84470302038406f87bd0b9216ec7e987fb0a6207ec0b1830908d210741f082410ff21974bf840ff81520ff40cf879b2a16126cc6684470302038406f80ff0f861ecc1bd81670bba074c42a921727be1ffc5968a3b165d059e0b6817525ba2cb2070c0df033e02a41fe849b01fe539c070879b319a316ca85844703023e6c0b692df1659038605480df033e126c29f818102ea539c3e18c5b06f60dcc7c040df833e02a41fe849b01be539c4fc40df833e02a43cd950b02e20ff4c66872126d2126c2238703118603fc33e80df194a4cec64f40df830217742e685c90f6616ec06f956501c21dcc46c816f1926327427a8591180a39b448286dd254207b4bf340e192764fcc64e8add12b1037e2ee80df03a6236442f87732e99037e2ee816f02d6059c5178a2b192632745de84f512ca1644602818b292239b448280e101be1b849508811105e075246ccf9b1e92074c20d92a10f523e447be89050cb61ab46028f5b04da304233ec19f01521e6ca85817107fa633439093690936111c46180ff0bba17342e487b30b762d845ae8b5b16be13d4a8d8903120a485c95092cd0fa21b740f684cb099a110c298956511b103c63e187c5265603c20cfc49b0cfa2674054819f145a25ac99d8a3292d7539ca9c89c4833f02a43cd950b093619f44ce97bd01fe16ec2cc96a3136a28cc0cf87ae8cfb126c05488c301fe17343d989ad158626c496e8a8d132626a42cc95650cfa25aa4d6c0ff0152126c73b89ac833f008431880170b8a16ec2fb94e70c16067c24080629cef03fc24d97bd1cee16ec2cc935f0ee64f1a73bc2250c5208ac3e187bd0f221fe24d6c9ad29ce4b7c4c94c5b8b76483c20b89f895bf4d4c5af4a219ffe105c89b4a1d8796573a50ccb0f212a0e048b449fd8cd649524fcc59f0bee1e6c7ec9696932b465caf7916292ff089c1148320922b21542b0991491b34f7c59348c3b05e02a23ffc16d06e625fa3fec16d13f91c1e00494dc8d8705b41e2946a893702a4c17849a8cfb140433e449b81fe02a4361849b0bba1f0c38347d3a1020e0c83b4707922e1dcc80b93f306f62564805885d0706074a361cea90151126e1fe87d30ffa1c1c3618501041217344ca87c309360894461896e8d871ff42e689950d86126a383c7fd0b76529c2e689950e0e126a3fec7d3041216eca5387fd09371f0c3de85bb122e402424d88770f211ff651b8a330a0225da3e9cea90b76529c2e689950f861ef42fb89172d82169cc6690090cea1e4443b8a190cfa1c1e96f89da8d874b7c4ef467d8bba180ca02890481531ff405444ddae425002054c6c30b4e068407f85dd01521ecc2dd8a21143a13742c398a7176e2bb41f993df10c6219c95093b1259a23649ec81d52ea60f4458980c501860ddca99895d2bd2320463c8c7b01ba6474362870705422214423891531721b7c3bc87d289bb02a450f8a230d861ef41ee80ff0f6631fc81384dd07ca1ffc2008bb7042e4f7c080886325424ec496683d109c23f1464044e1b062275226ec0a90d861ef41ee8c7f204e287c51185a70f3617342e285bb0bee63343818adf03fa065c0fd8aed0b0a036c27084510cfa48dc63d9369296e13dc63e89f909b92b7e05487bd07ba56745db4a3b8b12286a507c1811f351b0e36187fd8f860dec3fe46c381fe02a45ab86c318fe4cec63e8599136b5014ab746c381522d5c3cd859f0d8631f4994893a8d87167c2dd860b241e02a450f8a230f361f0c3618525042210044da49c782ea05b45b449b7801652ea4dad32b31991b0e361878d0f4d267e8fe85fe8ffb1ef41ee932e888f166439081710f361f0c2e685bb0bee4cac50c844726bd1fee2b9945b25391aaebbe86c30eb5126e3e198cd2d82402436840ff8d5602a43de849b17a20ff407f98cc8d87196432b93508937126c3d992dc8d57520c07fc6ab0f7a03fc24d83730f860dec4da89b70ff61ffc2fb87fd03022e0c361817516660fcc7c147fd8b9a16ec2cc92890f5e19d450c46c38d561ef407f849b06e61f0c1bd89b5136e)))) (q (q (ReplayFast.packedGroup 6 0x377c13c907c8897043c709826d1c7d067656d80c70aa103be1178a2b023205940e792a1120a112c9f1894907ae154456d8335186a106c62b86f51bbe3a4c08a80bd033a1334291804d01de06124a4c9491d1209bc6eb494984da09e46e7444b823208bc20d8a2b07ae459c0228c5701b206140be801d003e166caf281b7036203bc68297250fb24d4422592bb0d031a0433c823481df2b6c2a88c33066a175c48c8c3501de309a08cc22f083628ac1eb811918ae25245aa8c0b15b6031c30f8c0d18aa059402281cf02fa346642a81ff242e4f7c5d14c55981e0df41bf876f0fc6632c61681751e9a3dcc1c78f7a981f303c62a8f73070e445a62ac38d07023dc2607d05f2c223d32606c01b001a0362605c41b07ae2d5420d822d076e417a5aac55120d642748939241244e4f824a4c209041e080c5aa894917692d566058df303022d52605c22d20be0f146f98b85030205d47a64b55968605b47b98f4d071e37cc49d8c2c929331c45aa85510316252230fce851d6e0e041c7838d1d6a3b149138e5a823308bc20d8a2b07ae310c2228bc50c3e57941048ca915f6175c06381d510b64a8442089052c023244605811909ee140464d92ad1959302e06d80dd23f2326a30fc22f1456305c20d8b650c3e083c57d806b12ba02841df8e2a8c3f08bc51583d7188611145e28ca929a630145b24445947a28fc0ff8203040e2d9457d8ca90c3e13b427b850109fa326c656844519212aee20b8d5f1aba106c1eb8e8d11464fc4849422f882e08bc1fa9094845f558c1eb84050f9208bc2088c3d28ba2e940ff8aba845f558c3dd841b082e08bc3f087dd181a31546058b9507ee34641568d7b228235f46d398cb1eee303c26091389a334a0c06087dd0fc2105c1e88d6d1ad622a46d3885d319607542ed8c0e98ab08bc60692830fb61f841eb8c5504da0ab41378d691ada4ff47114c55845e30346d2841b04e636143ed87e10836105c1eb83f51af64ff47174c0d845e1f6c3f0841b07ae303468c8c5504da37ae87182b31d8d346668c8dc39b063614ae54d1984da0ae468c8d172b953036ab187bb0836105c6058b9507ee228c14f9070981707fc101820716722b3c608861f0a021bd4609422faac6106c1eb8dc31dce0fdc9e9822f18162e540ff8203040e2ce45678c110c3e13b427b8c0d18ae50e2605c26d229e144e15f8ec6845f106cab18dc31dce4f4c1fb8e110a2609cc1178c0b026638d2605cee708360f5c3e493e50f7e1f0494396dd1816036400d837d209e0f2c8714c0b801a011401e804906fa38a46f590631c61144e5ca81ff0406081c59c8acf1822187c9f2850109ee13f42e48c13181a144c6054e1184da2e540ff8203040e2ce47088acf1822187c95284f718193b9e9f2841b082e0f5c3e090af0572441c77380b30dad42be89e82bf056a3aec94390d89b87558c20d841707ae1f7c3ec940107ea370c857940704da09cc6bd913d1c5e0afc75d93fd82664ff2a03c773285a0824a03542d972a2b3c0638ebb285a303c2ed81d529822152a16d0750b2a166c1094ebb9dce3aea857c77303fe080c8579407967224ec3c58c0ea15f09b412d8273227a42bc71782bf00ba026401e8ebaa20f0aec8834dc39b860aec6be4b5396a64462a00c41b27a5456e005915a9aa30e146a8536d9d2a41ac157905a9b4f1f6c1eb924b270e49c26d2c41b07ae369484091271b4e0ab49b690f727e31f843ed95caa7c706dc01f817ca7c30e3c1369152a7bb46047cf838d212935ce15e8d729bf35f546fc5329853e0ab499446998d324aa29e9d36d224d3ea67d493d3071e0e447ad53d39f220e4c84050e98c461894a3a82a8a1270ae415e9092a0e34f749ef4b53a0e22d4c15d82ad22ca4a0c87453b58cb6214a8dfc417237e46041c29168a72b1e0c3c486b330b54e1eaec820331154e0e1e28f50a6db462c15d9080a20f0ab488353678cca4f9a9a1d09d21ee0ab415882af2102462c6368ed6a6770dec1bc863300360aa2997c65b0f5116d62da85bf0fc54ca686a838d1ec60ad47bc50d5ad6a43526fccdf90b9d3d2e7b58f6305763d2a956c6f5254b1c74a98527f8f760fdc7cf96bd07064602920cf7d213a0e341c8906b244a454a708ce1115ee0cbc5674e11865a0cd46094ddf9bbe0aec15e8dce9bbf384415c8dde9dcf3b9c15d8e8ca46f0ca4aeb82bb05723bca0aec01502ba018a850d03d0836453a534ca6927c1403680690a1255a489c8fe50a1a1424036806900307020e141c190251f6a5c8479e52038b9a16f4aba51fda01a3ed41c68f3ca2bf17a4beb51578b9616f416d976ca253256442e81cea143419cc64837f001a5c1a833c04b1d1e18941245019aafe0de4aea49f5921627d460a5009abd616f42c34fd38f36037c4014b9b841202240de4b998bca16649a844378c9210da59ec3e51419242e59e890b17392c8e3b989bd87ca6372485c7b912162e5c5ca89bb87ce4c2c9c1981e92173f4c591890b174626f44dd8fbe921717543dc83f52b0264442c7858927b22e644858b9a9fa754845ca4f81a7622c4a5a0c79b01be4e1a59ecb3d16821ee496e8f809863581cbaf4b41922e1c563b98714967b0fcc59e83f30f724b749b68b38967b2cf44c18c1093ef1ee41f991e910c64ec41e892cd2542611c19e89d482ef06441f991e727be) (q (ReplayFast.packedGroup 6 0x349c6948f3f1e6a34ac42a924b079a0f2c4568f39092e1f4c0e69492855b21840b78fb91e6e0ab479a4861977a218464e4a2b83262d4c5158ff896a7064c7f24a2b855a3ef250ec7bb16a525264a48df11f7a0ae473e49499f5e5ea47374911922203bc6f981811292105480c80bb85ee02ea4a4c0ef30ed2446077881b87f6206a454ce931745206e95b8a99007e065cabf81f91d22061402d8129241a1e2c3d48293090a598a30fc0fd02e111160c0955881df0f5c515844503fe206c45482092bca35d407793250c3e2ef455e8bbf018e5a9c27b8501177621ec5e0461f87ae28ac22281ff103622a410495e527be218c9508ba71952187c57d48a998862e9c5d2481b888a07fc1eb80ef243a28ac20b8b5510360f5c077921d0836105c1b99119237e4d9c48882bd1d95206e222820903fe57946ba83d701de48741128a2b082e22a44a483f510360fcc5f58bf115961624063894b2d4e169c3b9850118ae4e3c5fa494987ea2522454c3f5143a310a222c44507ea35f46bd84451aea06041eb840508ce03bc20d84171ad23e2c68c816f0f7641c41e88bbd1152080c103885d1302187c64e4d699afa35d40c083d701de487420b8d691b1e068c6ca8e1b073638e26cac0412cf252e43d44d8f9f060e6c7b04d699afa105c6ba81811ad2068c7cf4d6987ae03bc6b484171c9d35f66bd844507ae10146ba84670836105c5ae87bb07ea176cae3907107a22c9c454820310ba5d4c5554d7baac611125a1c3b9137305b47c84445945635d41eb840508ce11146b5818101de4874112841b082e0dcc7c18f711efe0fcc1db83b9166a2d0c4dc820318b62ae419a8b8e888b2d946518a1d088a39ec5e24d7587ae03bc992920c9ae3179c99292b11f7515662f385589ad705d40b68b849ad3010414182429acb0af48694d5f9abe3d9c87a838b21c9357e6af8f6d070643b26afc391070a3d926a6cf63057a396268fd0e11d620af48884d1d9a3a0abc15b8f789a3b396c1588e629a33448415882af1da5341687498530495302e82b8eae95774ac49a8491181de105c1eb87dd230253347ce838322c9228e2eb991103a903be51583d70f9203bc4518411188630f4a2e8ba503fe51445a248a39222302c45180c101de106c51584171a0a11145e293df10c64a840ea85ab2b8e41c2451cabb0572228a682c7971816106c20b87bb2b920a7cc7483d09147302c20d841707ae228c68e8ebb1a3e4fc2605c0ef1456302a62dd4e30fba4e5262ac2ad0562427a61ac2ad05723aca613cdeb20d5244648880ef083628ac20b95c918170fd450e491192221f6c3f0841b07ae370a5d1cc5b17460afc8264ba39d0a0ad475049119222106c83590e3056a4282488c3d712224cec20d84172bb51b8eb5b86e2943b1114a96491181de28ac20b83d71b4a46041fa8c4281df03bc9a680ef30ea3ea23e9c16124e1046691381188dc74144158907c845f3d2c1588f5682333a3c0ad876f2b6e179c3f140ef81de046420d84170d7608bc8278d951b2e2c343f08da681df046407782570836105c1eb84050f92427435d822f1b2e41dc8ae90ef071e45cc3ee8c271b2a1f64360864d0dc61cec8b592751d9e011409d97d0845f287484a8a1d0702460208cc3d7045e4cec08c89b70d7504661eb933b02321aeec4c87d31eb504661eb82a90daa1aec117933b18161f743ec87df017a03bc12b841b1456105c20287c90302153c29f85371746173ca619387004e046484e891106e641da488cc270c9a381c37188730e5e231477a89112389309e8c5838122e104661eb822f2676302c3ee81190fba106caeb4ba3a67617e45d18d65184e0aec6c783811b3d309e6ba83811ae1302e3fc8181136e179cb8d86d70fc508be1eb8a2b082e07fc1178ba3a6762d56ab18949976a0dccadd422f841207fcaf280ef083628ac4a4822f17e22b2c2eb80c703aa4a8448296012d222f72117c22f08975424a8e422faa12252410495e5083628ac1eb8b55163633d406385e70b36073c0b2935f0fb21f74117844a96ab08242eb939103aa059406394271301252620d841707ae25225a9c3f720e125261b9933b07ea2d4a30fc5d72ea5112e20d861f30ea583c15d8e8907063a1a117c16526be303483a959906fe0364607960f01660ac415d8d4c8373127ca6a419d834237ca08cc41b280261d41c095bc81df28ac1eb822f023203bc6218c17088a0cb45e28afb0412083c5b28ca9033a37cc651419d8b22062c0b789a510b24dfc0d48279281503be08c822f14560f5c07781b9033a2d0c0b6844b041e6464619444b968605b42a88adb066a30d41dc8f5105761bd47c6419dabca07fc1048c33174606742eb950903a906e60778119045e28ac20b81b903fe0824225832d045a2b2ca13898102ea0fcc7aa444b837207fc077822f1456105c1eb8bb507e64f720dcc0ef045e0f5c20281b9284e119a0dcca2b045a06e42258175284e2e12225c22d1eb506e60b6938281df0f5c515822f023203bc605841b03722d5410481b7181a25242258aeb045a0cbc15e907d0dea2c7a0dcc1570a7a0054136826104f22d540db81b91a0a5ca47024c0b81de08bc5158c0b02f237ca605cc2d03023464a8e40ef81de08245aacdf3030103be9f18119045e28ac1eb80ef018206742258aeb045a0cbc15e8b1f0dea) (ReplayFast.packedGroup 6 0x228cb5c85270dea4fac68280e10799228e37a88a88f1f1b440b380350ff20dec3df93ea813f1b443ef87d92d720dbc0c0854f0f1e149c2628d05093e0f3201ac6d101de146c1b784050e520404992921d1bba027caf18a13048656e4451979700821d6c18d893f02ce374c01a8d1f16ee3744869838b1ec52dde5bb8ea09ba734746e98ddf0562375474c8ebd12623b026efcef107163b326e9c2af056e446c1c5914c806b374c86d80351ba2437c86e8e212146192c2378dce9ba30af488690a71ba2389a6e9cead1ba63a5c4988eaa813f1b446ee80ef013e0104761409f8da24c94aa28ddd01de146c1b7810104965c3c32d875b0ec6377c04f812b01de1ca46f48df11bd640e26f8c0ef13f137ae78396211fad37a607798ad0845377e0a3831b2f49377636880ef06de011c92193e718da196c3ad8763026e108c18c97a49baf5c3ca5c87e49ba309f492489009b9f015433595729b874924b204da7af76052a331c4310cc51b461b786d125d5227e23787708da3227c11292cb0da259ecb5c869d1b4b4aec97946d186de1b4428d8d978f0e44da5aac28514411e1e5aa91048da30dbc44f84250406089496584050f9210442338787083a0f94b4086d0944319ecbbf489f8a360dbc6cb94d10f9210442028101084a1074101846707ca5a042f38787189a154444f81272cd6101451087290692223c2678f29220a49f47fb990121a21d1c8674c4d9b4a3134b358a0b224e096485e4a0b84b6282a6d2d08120d609e41308e131b3f59ac8254d978a360dbc20284252d7204cc6bd84670bce1e1c44f85511b1f3134840906b04f2384a626cc4d1c7e09b471a4c4d84e6313244fd2cb0d3a0a54113889f2b2d35f6072883911291c2e30b870a829f19ecb35977f029d35ee8829731226d138e217843109c605c26bac0b325061b5c3f44d6982ce30f228dc51b1a8d1a6e38b869b0ec1351e1b785270dea02f43af95dd274534ae3af831522fe053268cc0b30551146e1eb86f70fca08a41b7841d06260a943af875b0a3605c434c4d058ebe19d43b147878bce1efc3c387e68cc710bc33181708da30dbc979852725d61bd43684c318e3a05c4b434ba383163f7ca2946d18da21d7a5bbcb7704ca098c6ee4b779ba209f474e4b55855e3b92517d0cb145e2d541578ee096ab43fc517c2bd05623a9a117cf4b265208bc7a643cd83025ef41e6497987223f0249fc5511ffe3f5c49f8265142640e249fd7b31ffd244661e8c4328ba2e92451d243048601040a347d3a1c60aec88946e3a0b6315483546638a361392269c00f0042061223dc6e3145d0f3695d93c883c3169c70b92a92fde47720b3c0ef055a07841b7816716aa1eec48883d708f627144e48b2709a6215445285a713d20f941e8829f18b60f3451587e10fba4e3a269d393177e175c26981d488f703bc15681e127260dbc0b3891107ae198c5af84d30fa621540ea81cf0bb6059429386f508f6034c64e875f16ee45fc51547d3a42e2e8a331c2ad03c20dbc07785d72a1207549c880c102ca509c97586f518623b0a269c0c108f7149c97586f52ede284c4a441e1855a059c5aa87bb0bde244407783d708f61f4c4518abd12f225dc57a83f70b4e385c7fa89810b1207840608c570dea4e3c3b992a92846127c0b284cb099a4abc0de990d0cc5078629985d703aa5a9c42a84ed242e22b40f0849709a6036ca4c8af09147031c45189c513922efc2eb81d510b24a8447489052c022ee435883af0f523fd4957877325ea2ef2451c0c70f760fdc45180c71746218c95093b103aa0f442ed829f0dea32741ad859b1ae228aa3e9cb2728ba2d7a156c16716aa244407782ad0fa657945938b61127e2aaa3e9c911055a2d5468287d31949341648882ad16aa1f4c4888b5501de2efc57a893f87ee0cd4c5742ad82ce2d543dd891101de0f5c15695e5127e0d6443192a1276234646828bbf038e34a638187092fb6325268cc7bb194a2f042eb83f7272207541e8816501820a7ca4d83cd180124fe4888b5502ce0ab4af28d19127e329268cc35912222d540b382ad1a0a57944888ba29a0b2d543dd891101de175ca2e8fff065e2e54a4d842302ca0f94c894ba3a7be2efa156cb2728ba2d7c2f182ac96ab5b245aa4b9b802a00240c24b55922203bc5e28e6902ce2d94af28ca9178a1db40c883f3289e479c8078165073606f49578fcf2cd60eba5a9c0b31b692b7e07c8494945f435482f4a1d8b3635c249fd45d17811f4ea2e8abd18b22f023bed15b31150f36121979717350f2e9be87aa855b17ecaf28ade82cf068448880ef25b2059c5178df3088a0f320b3c167053e068448880ef07ae1f241e58181055a176c0b7893b03a63cdc42c88e92066193c3e98f311a0a2fec79c82570ece108c6ca877d06160c4c6f4893f1e663d14430d23d2cb11f4e15c82bb1cae4a0c7a143cb817a14dc2f3920d284e4c944db988b2e361b5c6a385ce855b2ef4b648a1d1945059e07792d912220f5c15683cb180227e49928167241a1f4c0b796c907991f4e79a8f37055e395a1e5c2ad01de4b640d0891107ae28bc6f98181079a05bc49d8f351cae1dcc15987a92e123cc2156c0ef032640f40d08df30302030407792d912221f7463684c1055a105451783cb079b2ef464e945d19450f2e3ed80c101de14cc2ed816f28a6))) (q (ReplayFast.packedGroup 6 0x5c49d093ba8abb175c2fd8cc90aba1f8c4c083a9120a250455092cd19964fcc3b987b90fa21b7495081d302ca075406081970b4e1e6ca7887ad2c0e594c2644a6f86120bf40fd915705e52506a3e855c8fc724d42ae43a98bae228204fc1b902ee1a6404f87e307be0ea405183e70bae38c44a089810aa631ac52fc0c706625d924a0c52703fa40745d480f306ba05c4a04987314be13bc53743a980be292c52483a89093240c48288a525424b340e981d50fa24fcc018864910911f8e3f180a302ed21261e883cf0d822124c5c47e38d3206e40bb809f0fc6027c4a045538bae4bbc339991112d2075445c8ac2855b1be40cb85270aa603540fe82ac92832c3c7188bd70bae328c6508a890ce664445d88981022607523f1ce3117ae0aac39485d719963334ab1945512c24ec49668b1307a24a4c3e883770d82250204fc7e31eb22c3c04f978530ea28b49fb409f8fc62c3c2eb8ba91946324c339809f09ee260240dc0971c010ea69768ba913020ea465e47e3949240a42aecccd2ac631f20bbc6990372206c2eb855d02ee1f8c1f38b0f177a327c49997aa8fc72f2c6658cc927be1ee4a388b0a82ef1f8c5878bbd02ee32823f1cbcb18fa4b7c665455d8aba17dc2f487bd1f561f8c2fb87bd1f560f645d687e68fc717a437f87bd0fc62eb63038a49161e28b25a7c5bb0b92131a46ec5d707d224cc20783db03aa044c0828b4e87b721549509217120a0f6a156c367277a30b4156481b8aba126e3cd849b271115762ae840317ae4eaa2aecbdf0bae206c4c0855d11b9206e6828da50bae352c1dd8b0f055617ec5d68cdb103605dc4858de917cd336ebcc97e8975b34146d28b0f0556336cbcc881b02ee2eb427d8be69b4b175c301867312064d945f54d4b935a4b945f54d05979651746664c2d82a20534b03979e97bf17ec2018a89042e40ac5ebc3f507ce33325d6ccb302ee2f5a544c09f01aa0d9c29386f907ba367c35980911b4e1d7240dccfb28ba2fa20dccb4103721a62156d22d05dd06e60dc82ad1036260471885d70aba237495b8165151233e467d8501310e4f62544d2b702ca175c33983f50a0264449ec8cf6903706e41569561103526ae8ff85fc903738c454485d717ce2faca2a8967269e3842156c1b9055a26044d581ff103526ae2ae85d711bb2f9c5f585010ce515762eb945d19f214044d542ad84125aecab0855d175a2facab182ad204d1576104945d19f231ac1f98191315e479c1978165029e30b20dcc1b911ba2604682855d0bae2fac33984f709fa2f7cbe48bd69a0b38c4544d45d25ba328a46ec2090a4e5c341f28a8928ba40c446e819119da479c2778165310a338a544c2092e1a06e471885d707f60f941b7852717d62fa446e94f917be25844b392cd269e1f44b0286dd25f22f5a0dcc1b91512517461fd56317792a267ac85e90b4e385c5448ca3271e07843c487c1093e34146a58df9187d06e695b8a99007e169c70b85f90bd23d64c3c8185004207249c781e10f1206e2682cf5901de369234cc6991a0a205ca908c7c9a0b38a434ccb411c4d027e7ac8d051ba2172424f92f327d60f6434c80d5013d374668286b11ba138c63dd87b919f538be2f483d70dfe5bfa714cb5d161e2da2713ce271c5138ae27b85fe9c53328ca908b849c4f5144ab18b5c9c470cf4b7588a0884703bc2114e2181be53ea70dc50109ee33aa708c5fd0c062f5c27a938b17bd37c637598d29bd70ad48a74de989ea519c5ef4ddd915e22dc44e934f27de28426eacbeb177a60445f44dd3aa7a327a6e8c6f50bd2149c9d190bb0989367e2a9923b1e05361610b90269a8f13ac0b84d2ba5424b340ea87d101825c2a682c35d25d53136066944298930ef41f7934a96ef0ffc7e94b39818e3b92587c3b507ce4c149a285610abe40b44574ac38226103a509d1a921120afc76f4a0b841e4c3a469d5ad29d516b69d285ad11a524fe6248ebe91b75a6c3c7c4b51c1d1b4638e80f52a4d1a06023987c837706cc0dd42779c9a424413b91ac88f73b948d882b7220908be95487e48377305c59c8c0931b630420d9c3b507722cea08cd0ab1ebd027e114822507b20f741b386f705dd022650f8a3323c628f201ac0351fe60dbc01a820907ae08bc29392eb0dea1d7c9da8423013e06cc044409f87ae351c1b7822f25d64ed437a80351152046482781670a4e3d642f4809f08f60e1482c9699098a127c90681e1004256da0d9c3191eb902261b7820908460f942a88d8f011201fc0d981bb30f21b443c78b0f1b0a282c34082548f1f1b446c7826d04b209c485e966b230d1b466c7908120d609ec1308d9f21351a9e9a680e181c2457483b838f22e508be37a822e8a373a1c82e82bd20e508be2938035029e0dbc10487631a560f5c509876d0a36059c117904e8a3731342a8414f8412526a04fc03506de0824abd80d50a5a1a9c9f38d470dea4bac35a814f145624fa01ac36f006a0f5c28d93b30dee0bc406887e52e0e00d41b783d70a361bdc178809f0276236a1e6d45722c5027eb5d80358da203bc9c98035013e1e3c1e688a39f86402cc3a934d20820e4c7a4478f9ad22d14a2896c918850f3607795d281c32b0c8408389231d027e3688167006a146c1b780e10fba61d4454904f013e08be23d8383045d038601a851b06de1e3c0c085e72516) (q (ReplayFast.packedGroup 6 0x31948f481912d3a218c5018c97254213b427781d5191a0304049814a98cb176c5e092c9173e05d40e983b518c931a649a89898b125e2c4c44c679422240c4879217117247a4c0f8bc098cb28a442a8859113a226c98083ac98270eec6094c3f89c205cc49a8bed2d3a3292616d3bf262d2f7e2b0855f205926ce0a184c889c305cc2ed89b309c21624508890f11724cc47e944e1b08e24d47e983e514522efa1e9c4e10f720f4a5ebd50d0f592a269e287cc93ab1ee420788af1162229495092cd07a25f4c4ea441382ea0ed43bd841312ca22c24d9c17315125e2c5448339065226cc5d6969d18212eb6a7e872502e24a5418c85a70f3602443d58295044a181a4d9ca8906660f9c4d94a89866624d42d3879b15122eb4a7e872502e21eac3b9860725a605d44e24bad866624d408083e713612a2649a81010b4e1e6c4ed89dd07ce1eac30389b093675a7498c89f7194d26c62ed88070b1228449838903120a0ed445292a1259a2d745e1480797de63945df417382e6201c5448bad080a26c410892e6936326cc4d89464975b2a2455984050422483c2dd94fb2f06167c94f83071ffe0ccc19e8aa713ee2ada559c4011fa52a260c683bd31d650f2512c16f0b1a2892403c1731fc2201c2ed8a890b122844481890f242e22e455991e926b60cf45984ab3a3d22a9a544cab3165e26bc5c3480782e6201a514d51d286260ea403c79b080a086c2008803100e55fc2e687c303ee0df418a840504365752512c33d145105ce5448173040a28925a1c6ff27c905ce54481010bb63f845a185891422240c482890f114a4a8496688b9175a0f9c0e981d5268a103c0b983bb28fa2e343dc83d10fa20adca0f4bada8fa2eb45d8cb0f16c52eb62ed85891422241496697d32542240c452810116bb0f9c4ea87b907a12d0e5448fe1168651f45c44b438f7226ec5af484d82de16342ed93470f6e213436e8697099210cc81947b782de16342ed9347109a4a8496687b695132a24502929507ca176c5a18fe1165e1624508890f1172607c5934b43a52a0f9473d931916452a265028fe10202176c5448b3316622cbc2c48a111587240c48288a525424b34518c7b907ce28c2544ca8915852c8ea9e8b5e95875e2c5c34a89af162e2453fd847066627da518c4e107a128162cf899f8a4a47d24c4cbf314362f024abc3bd324923b60e495b690cf16acba947e38bba1ee41f387e3268a26ec45788b1114a4a849668b1307a223b49f987d106ee1b0405386df140921262ee97528fc71774be993d12ea1128e25186da8e3f3e044b0469987f6402208bc8671082045a2d6c3fb0839121e2dc85c90fcd0ffe06e845309e61c7a1fbc59308a61c243cb85ac841f1c243ea41b987ee4b9c1fb81b9040e083ca998ba717cd083e10783f7037254cc67c43f7813e083c67a83ff07ee07fc5d38be487ef083c67a81b919e22e9c81b8be4841f06e41fb94e70bc2529c973820f130225742438b8117ce337c2cf944d291e1e6c67584ed26663a92243c98915990fde0dc809f14fa29fc67883ff07ee121cb6098df0849121e04f83ff10921a6463243f78372027c67883ff1fc607fc0778be519e64b7c64e41b983721f8c2f0895725ce529c20b81810bc24d4c4c092e7040e529ca26895d090e30fc2f094a7146249fc1fb448782e22e146718ced1946267c6b5848694632e1493f8b5c92af1f8c2f081b90e52529c4ae944d25ce4d4c0b884170836245e2cf96970f36517c00b8631044e003c11287af0d72026c14a47d59616255c3ea47e38372027c1ff87e318ca0f5c6798c9d0bba558c67a8fd31646245a3f1c09f07fe29fc53e81b90fc60aac3dd956314610ffe04f83fe946351546b4896119e64b3458543ff96fe06045a18c9c83730ffc2f094a707fe06e49734a2d929e2c2a233d1370832465a0dcc4050372119c1ff820f13020cd4103944d226e05c420c919707ea0fcc4cfc9d72d2e2faa424c1ff04122f944c08ba727be031c67a8863254223b4b648cf287ff027c0dc83ff14fe29f442487e29283177458593c52ea50ffe8138c65109233d41ff820317ca0fccb8143ff8f36260410980c7066a0ffcaae8ee5226e63343e18c0d05fa0df44ca484987ea2e9c5f283fb232d06e60dc92cf013e29fc53e81b90efe1f8e7df8cf48eff558c64e469983fe2f945d393df19ea218c7178917259a4c5467941b98d320aac0dc4699813e1dfc3f185e10be606042cf895d289a1a640b886ff24061f943f498750f1217142e487c13122089491694d526fa1334b9586a10f5d1f8e5bf961719e91dfe04f8c9d19462d742f0945507ea259c95385d1177a081c9074699a2fa3e6c1e68391071a46d463490908acb45f47cd83cd07220dfc8da43f787ee17442b2944d192515762ea87b9133d06e61fe84050efe119c20f4177a982240cbf285610abe4f3207cd57f01f207e204fc17703721a642eb809f0aba1f8c1f38849126a26047118c671542386cb1d484987ce175c5448b0f032e07f407981f3039228b451899088fc7332402f8c590fc626022aec09f037205dc34c81a10bae0aac2ae83e7161e2504561898128fa388c67b87b91542386c4248602958705dc49a869892830f9c2eb8941151326042a98e2319f1154e1f387bb0aa525060cb80d503fa4c34079834f029a07cc0a3850f0392) (ReplayFast.packedGroup 6 0x2a422b83748bdb1bf42214375867a0f9c20788b106ea145ec238bc488af0cf42ed8457124e05940e992a111624d6a22bc40507ba1e5422b89630ef62d941e38c1688af1e5429f8181067a1ee44a08f750696258c3bd8c42888713242658443298d102e0b980a90f722bec77c895517be253a037c79707de2e843639421081622bc45a8be125f621043fb870331e6142406d806f17b510de52e95a4886b0fbc209ca5f0a2d0f1e1e3806b2ad24e721cec0c722522c2a1bac17512dd001e0548173000e0dd46818cfd0aa62c721bac0a90bb60dd497b8c6916410dd658c8d0104470cf40e8c3ef0bd9001e2ed853308261ee453885eb0b12477c4818905121e4d3c45292fb25424b3445c92f10f9e1f4458f8a9f15361dcc3ba877907ce4c1458981d52eae1ea40e884350dca10dc1ba839d04460e6c0618687125623e422b800694e333fc518cf411949104e20991df120a4b349508903114a176c6348a308827104c4e18a6514ba2bd2506cbfd1589270e19e984893630bec8824413963632a419e84128f6f086c813479582ea397a363c3bb17410f560cb85a7262e134ca4498a301e661ca0b9c1732c2a0f52215c3bb25c50f560b983d508561b1a3b3d563194d1b1e1e78ba725ee2fba215c3d5015205cc1e7842b17fa29d2215c5db02020fac4ea8bfd066626c21eac0a902e6169c2ed83d51a02340c8ef83cf120624144878bf7242e4a8445c83e9258e074c207818902ca0ce4c828c3687ab02a40b983cf07aa33fcbc58bf487ab040405485db11962fc456191de879f07f4ba541738f6e05cc2cf89c3079e38cc5d38b32879f05cc3db89c3285e0fac3dd8bab1276215442c92a10856229497d88e911620f441e783d50d8e1d9c2c685db0fe610343ca8a7093870fac65e8bfd0f9621323dbc0a90f6e3f845c847b782e602a4675859f0152176c4658e330f6d05ce5ae89c325ee05ca4e1c0a915d21ed44e183ef141935a63da85db1ad12ba608085db0f6a0f9c97889d515d225826b4d42f07d6215442f89d51a974bec4ad90450fe92d760548b5c9a0b1eac92e87ae96bb33ac5ae817319db2e44a908cae99d73f845c74b5d8202176c3dc83e7144e27545c5833323be4d5c48288a525424b345ae4cdb9072038a65ec5db0ef64b445724ca38caa301a644cbc318d705d461f484db1ea2c9a3dbcbf5166a1edc3708bb50a4a03544264c3f876a63c2609d2fb25424fd49774b4395420fc498c8bfd194d2a86bc58ca894eb2fb45fa8bf314cb0fbcb1b4a2782de16344ab4a0d8b12560498383bd171d270e67f98d7170d26262f48b4307b21f9a156d2f3055a0f624b7c77b12c901be27f806e922b1c649ea46fd8dfa590a203d197080e45f2465d1e910c64b34be989f69107142ca1c4835880220d4abf817115bd20d62008b4901fa160c0fc469785da1a041784063802a0654031416985da5cac17840a982d2101405444e187764c1a23fc3b516bd02a605492be82e73f845c4416982e605a423f84e10d2e1e6c20280a910021c94b4e8c9707fe1d0e4ae8c8c8d2f51145e0817513c2277c7e983e50e824b245068bf28a871c0c1d0872514ea554c4ae8a6489c35114b0a854288ff05cc0b4847f0d2e51142fb84050152178c7d5833d1fa60f943cd8801063a0c6418387250e821d0c115833d1fa60f94b6a877309c2289c06e93c31e1a0e6c78a47439452271234bc40507ba0cf47e9879b01522004183913688ff05cc0b48405015251142fb869708fe178c7d5990f0e825a744bb447f82e605a420286970f3602a44008fd3060e10141ee91372e960ccc10589f708fd1a5ea228697321e25c44b787418c0e5b5234bc79b080a02a44008fd307ba0c4c18e8319060e44dc8648f29220a0ccc19c8057015632240718619106a220c15044e1aa3a24544a5447fad3a2be21d0c72502e24caa0b4c173080a138461f81690742085c23f929529fa0f9439285430d2e2f049648175076a400234bd69d29ae325a2a1cac72d3a2bda23fc3a1131111569b494fa87430e843cd85f728fa2a84200840507ba065c2d38455161e32aa22ac5890bb6284448292cd1436325c27b83e7263e46446d487730a6211fc3d643a3876a304a1d0caf7147651f458e4169987e13840b988cb18d61014054879b0bb605a440483e51c4505a6280833d0b12176c50889091272169c3cd87030e4a1d043a186870c8616242ed8a11120a1a5c9508903242e241c2f5853323d24f5c71183a307420ed43d688d513862eec3b9845308aa4b4c2a181691e9e0752635c5890bb6284448788b91206485c635929507ca324e8f4981f157931ae2c485db1422240c90b91e91592286c55e4c6987ce388a465cc3f09c205cc20280a9032e16242ed8a11121224e44878843120a1a5c95085a70f3651f420088090e0631a419e85010e821d0c36e86870f5a1dcc969854302ca10ccbe680db03f607542de85cb119531a62c485db1422243c45c8905259a4a8448188a5161e0f9c57c97ab16b930fe61f8ca518d25a745f64c69994a05d4a3e8cfd18cb1dec4b14c3f89c205cc5598405042e30fc19e8c65252a53f418c83071f8e1db47f6839b1fd5319661f833d308e201a61fcac52d3a2bd2501c3bb14052eb61f38a2894070ed460844e182e6138461f893518d24a541f294fd0bb61c94183831d175a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f4acf4663961e2d822ffc4e502e107ce3e581f28a671f04a13878b0b3214dcacf97bd02ae1e520f9c00703e614cc7ac85ff01521e2ca1398270b323eb49f593e902ca172495d93a3152629ac06085d70b1e48c40e745ffa0520f5404f8a7c8a67028c299457f8b2e266c9ae4533879e138440b8b0f16c9138668098e51951134e1138229063d07ce00381f3080a0f3c49a80a903fa1e2c9cd85cd13110eee4dd8c9c83e7001c1dd81f287ab16643c5941a877751f40549427304e05941dd8b8b171e2de42eb89ab03a50eee0b283bb0787270460243bb82ca33942c983e712ad0ece0b287732fed0e56290981883e72acc0f98b910f7226ec5b241f39566205c0f943379a024f1c65441f39a0233fc0f0c007077a1f8a0e3c6cd0e0106fe04f8b7e8153027c67a408982e203aa003c0072a6606fc1e18089000e02a40f983f1263207cc2ed87bb07e2101420191e903224a440e3907110ca485c0b28703053e4e144578337140610241d9832903c10cde2d38609256a160c7ed41f387ce07cc19b84e11e822efa19bcc89066e31ac5ca43378a7e101430494e30ee60cdc10b92af02ca134c96989dd21690cdea7187730c12160c2d386b306da0244931829d03860594a6692d30dee27749ca41f394ca1dd20f0c24d064106fe1e18089000e02a4a9981bf0fee16243b6833703c216240f94337880a100c5038bc483c35a7451e8a3f182e0fb48f4819103c20eec90b84990dd21c4445784ed08120ca43af41f38d66538c1ab877324c6252c51f90b4837f1fdc0df8bf714762f120dfc1f3037e1fda0f9d69d195d06fe51d8b42834f63d45f740898152001c1e181bf03e651041ea839525ee0e542ed83ef14063d042028089182228d419b81e118761f043748711034e0a94c1443958bb60e542c4853302ea252c0e9877310b24a843d488e9120a1ac42a285ff123210cc27b887b19b914ce1ca83e70a650e566548c33066e2eb20f9c1f3072a51042bf91df1206241497d92a10f9d15fe7a08af487ab1acc30494e306ae498c2bf87990f1242d4156cc3108624d240b841f3832e07f429f840501e607cc2e682ac875b0afc73a439587aa26444c78afb02ea547442a8859113a226c1f383b5175a0dcc1d6839504b242d456d43d58a7e07f4079866307a906fe1e181bf04025d2a0dfc3c3000e02a420283dd037e1a5440c92f70b12176c657817503a64a845d489051c5633ba40cc58916e6240c97d92f10b122dcc48292a11476176c3dc975318860d441f388ec8d2b06fc34a92f716422a8c55292ec8d2b16245b9890325f628ec97888191332244c1f28694837f10141ee81bf116a34047a08ca6916b176c45a87b507d6297c65e8c3d06a223b447cc96125e123b69d8973d1a5522d62ed8ca902ea1dec4a581d30ac2157c8168854837f06fc5488a8f25da2c620dfc1970b4e14fc45a83eb197a28d45198af5289207f4079835d314207cc0a388ed037d22d629f8a95163607f41ea48ad8b8e07ea40ccb2114762bea34acca90a67138460b44358d2a55c403d442b95562ab43da9840878f1ed421543c3800e54cc2994339878655b2170d56315e90b1e3cb9516844717a4a254007800e0b1c11180a905c2510419c8c6b174e2f0219ccbf52d3a32b2170c223015233ac63583ef144e2d82163c22301520b1c97b8a30858f33fc8ef89052542176ca0c8cac84470ce400387c901520f1c1119441115a0cf4202840307ce10d48a1919705560b7c16c82e1058e3ba484a91bb10324422456c33d07ce28a428b44358202176c21a4223867202a4111833d0bb631a45d68ca88ef313e43bc4795a5764df450443c786720cf405483c70f292066061921f2ccd1e560e88bad16c90f1e29f8181067a05bc7be8405078e3e6c1ec82df05b20b8415582c71cce3d6c7d392751edd1de6531870930d220f219cc00701520ce43bc9441321e525c3ca8c6b157a1e5ca8b87090a162bc23cacafb2d3a2b2a3bcc33901521e548ef8903120a4bec95087790f9f5474a2a8afa8ef302a43ca87cf23be241495087792a3a2a845e24779af161de23cac79515ea3d0458d47958f9e1fdc3ca87788fef32a4b4e8bf08f9f14fc0cb81fd01e607cc0e481fd032e169c1ea81c10022061203fc19900fe07123cad69d0f2e34a4a8b47798eea477c48192fb0f2e0fbc63595670fee604c5dd477598d62efa2b4c79714ed0ce600380a90a663f84a4b92d9080a15a4108813b028a0504097840508060f9c8a18e4f1dd23cac19c8333005202948248823105a03222b4c56915721c16ab18aaa8a6702a47f0843723be240c97d945523be241495085db03a62c3c72f44379716102eab18b5e86eb17a49ac4173933e0842003c173000e02a468195631955001e0b980a9000e0dd4205843708af167c0cb820125e2258495094a888171ee44dd8cac86eb02a40b98ceb07d632f4c7a8b6082e70dd400381730152176c299840b08ae0cf4382833d0bb60f9cc23840f17ee22c4a07892688af2c84ab18af8881702a42ed853308160cf422b87058bde0fac3dd8a152eca103c52f87050e12030c45788a5115a20641e84457944a2e42205cfe1156d0dd61ba89c308160dd4003817307d632f42ed89d517fa115c0e98165124e2af222bc7b510aa217c6a5440b86ea05cc1f58cbd1ad22aaa1bac40b000e) (q (ReplayFast.packedGroup 6 0x3884a0d83a3837637fa19cc3a3177a2cb419c8be487870f0c1e388dd07da54f4a068aaa878f102c1e1c409078e175c1e18b3129c22c9a1e1c5d7077a0f0c9eb816d17810f1e553833915790e8e04f8a7b16fd03ae2ee9290815303ac1e383f10152028c1d18331080a0f74201849903421ca40808434878f028c05483a301d60f1c198840507ba100c1f381a10e520404206843584ae02443598e41232610d42388527232110362eb8933081a0ed49b58c16878f0cc41b6d53d195106ee2cc878d0d4a1e9a075c0a3037602a41d183310926175c1b683eb0e0a0f1c5e186c71742607c37b88b7049a4d3c508835d0b1e03ac5ed43c78bae0f1c3da83b518a11c161f783ea86db175c2cc809106da1acc14d824d07d60fbc37b8705076a2f0a382c6b325c21dcc3d687932e5a4e5c2c7855317711bde6ee840c87d72c3c5e243a386620e8c1ddc3bb08150e8e0d3833387460cccc08884c87472cd419c8bc48667312459943318e363882075c093121902a60dd80a30662103c07580a9066654f465692c319550cce1d187052a7a32bc37b83f128ce0cca1d1d2c32a7a28f48f48051242e5e8464840a9814606ec198840f01d6175c2cc83eb2a7a0fb48f48c67242e163c481929b2522323430183a302ca024c35b84ed01511c16a9e936b182912669b589f487d7028c0dd8331081e03ac1f5849909d254f437bc5d72636326224cc3ed2a7a0cce64781910b1e13ec24c40eb81d60cca36fcbc117ea60445f94553b0222f721e3cbc5078e2e52199c40507ba100ca4240eb81d62c3c5e040eb81d62c3c5e1417b82f62b8a075c3330bae10141ee80eb13ea5d1445b934f0c063bb427a97fb17aa274c02840eb81be02441aa988901d61e143c683a129f503aebfd85370b321e6c0488355311249dc81a87ad0d42154c2fb817100c60de43cf92bd29e60a14bfb817b23ae03ac15283228aa717dc39283a100c614a61bc879e866727142eb8101080a0f741f387b913aa0ca41998051174a2ee447689051dd913865fe8ca889272efc5f7981117e1103e0518807081e54f4652440f8146201c53f83e9aa7a329a1edc73f103a24dc2d89376863f0a1418f43bb8776124cc8d818b324632ba1ddd2c3284a54f45b241a7965e069c5f84331814606ec20783bb066250942494331814606ec20783bb0bae1384a128b6107d226b41ed81d307220cc2270c1bb0146103c1f583ba892754f45b143bb881e0eec5998339178511fe5e0952116610eee2cc847f180a0eec482877312a111fe5878b2688af163c594440f8812102e53d8b2288132efc597816d09c10fae2eb88ca877750441e141bb800e028c062c09f17ca54f464e40a9a9fe124a051c0070376028c05480c5080a51041cb85e30bf207863c58fad08150316a99947d28822604a4b80c513020fbc3dd945531ae25a45c088b92dd1031667c8b85067a0f9c1de818d081222cc9bf939f0a3a338a054c0a30376001c0548201261e51144c080c5150e2a1467d81e12a6633da0f0d29713fd03164c09533288a068422b80c519f102a60dd80a3015254cc55981e107760fac3dd92e9171a1e5c19e93c10fe50eee5c88d03067a0ef41f38409115e22cc44e937f0a5232ba0f0cab316424ba455b40a981460eec00380a92a662acc0f0840f2f1223e2207c0c5171d0786bc486f68153028ca998ab3037607840548ab883c363d40f08b1e8777001c0dd80a313020eec5c1953319ee0cf42cf92e9077a06341f38cfb08121e6c20088b310064dfc2dd939f0c16147467043bb814654cc00381bb1302028c207895d0775103e0628b808777001c0dd8981000e07840c683bd19be21a4c5540a9b0222aaa051c1bb000e028c05483bb0fee027c1ddc2e10f9229cc3bf942702ca558c1e78a33067a3fd465240a9814606ec0548553081e0eec5878af887770fbc2eb84050f6a56041e398113222163c56793d907762bba207c55318921c12054c1bb0152028a198c383115502a6054840507ba0fbc3b385dd0f6a4bc4c24981112c20ca419888ed18790f3e1f783cf081d02a658c981115e9028e0dd8007014602a41ea86df0bae509c0b2847f03a62c3c9508905304e246464846df81520f54654942702ca13861f389bb2f1e607a205c533131102a6a3e80a8814706ec0518ab3081611fc2eb84e1161e32bc36f92a1259a074c1d9931e8dbf2414c068ba9193513862eb83e7161e388c656447f961e2bea205cab309c10dde7d69361269a06fe3cf83a0818b0f9c3dc85dd0189028e00380a9000e027c0df8007037626040d080a307ce001c67985dd0f7233c4062c9bb067a5d3c4b6840f018a22bc45888a525424b3458981d30fa20ddcc5c86df22c106fe00381bf000e33cc00381e1014633c21ddc165103507ce29b8497280a173a0ddc7cb03e6001c1dd87c10376509c0b283ef08fe509c1f7879702ca102c4cc8a032f611fdea1381650cc70fbc23fc5d70f76644a1e7c8af182622c20ddc3cf08fe2ec42eb83ef0f6a4b6cc0892f12b0206ec3b992fb0b1e4d5c5ac86632e5a49da0ddc3ef0fde10149ba83c7037511fe5c4847f26e91f8e2de979087630ec465247c183e6312400387c103e51f3e35b92468f830eec3cb83ef077a63d4bd8816502da509c65343bb813e1eec1dd479583fa4e6a3bad5b7028d1bde45898aa8d2b) (ReplayFast.packedGroup 6 0x6841dc8f91066e1c1cafa8a8d00d638fa0d3cc71034e2c6c1b187b911d606e42cc8203152a0fecab285bd01d10cde7c8934d22b9069e2ee816d034e33fc9db81b9066e4f642bf877310b233945cc88cd26fe164c03684ff086652cc4f541a783420cdc3b994e3034d0fde222873f17862f143da859f2a662f044ae944d23ea2ee45dd84ed07ed1e7e0dc8181267d1cfe222873f2c2e2fda39fc4452c2e25743cf8bdc888b0684103930f088a06e2387c1ad0e1e001c63f8cd119a61ed44758cc70afe001c63f8cd10f3e32d2387c0070e1e2f440038bb70f3e25745e3470f8b3e001c39f870f1c662bb2387c0072a6632046428c830f6a17743d38c7d02de1c3c3e0955118f51f060b78c0324011c3e0808007034231e403683dd0e1d1e9e4ae80072a66320408087b50bba068463c806d09fe0fdc63d850b0f4e401c72847a78f6a311c955479f8b262b9a39fd563000e1cfc66c478db0ea568239fc007031a0ee44ae8cbb0b264f3a387cf9b200e39322c2c58518e106b6387873f086e1e7c07dd2b7035a556c54c80fd01f61e3401f81712c051e7e5df8793aac62fc23c6ca932ac628ca39fc00718fe558c669470f8e1e4b3ca6f873e8eff558c5b1470f8e0a311438745b18ef64dca07cc0072ac6320a037c007190a336452c837301f233343bd806f07ca16c207cc007190a1ee452d8a590402065c2ef96f101f20f943bf470f800e1c3a3bfd30b114a619a39fcb352ac62c9a387cbd32ac62eda386c0072ac63202382c00716ae1bdeab18b708dbf4cf40dc46c799021dec66446c3833607249bd4689a4525d7a2c2d563187911f623e85848cfb104c057954d0529198e2f290748c3f1ed458545b1b0ae187cc4045678dc22a2442445539be213122a1c0391029146632188d88a2f0ad493a44d7857a3a0a090c1210aa9134e05289b489331cc48f6449384d661ba0b9c42f02e511de01687fa886b1e6433e4413823e3992207c02f202505ee2cd817a881b1c4c386871902e218fa205c78b31dd10262928bae87df1e7438743eb885a3f9a1f4c57d119d0f3e3239632878719a441743bb89aa442a1b6c1051bcd0cf639c91ac86734c940f140e981e6134c07442adab32236c606817c83e712842cb84410a3e05e493241d1832e07f4986942a82e7189c31c82ac81e310bc2188d4681d712cc8d840a981e24eba051c79b03761e140514007815254cc00340a38f36037cb99406f8bba22aa003c0a903a2028c003817300de07cc075884b06720cf451b8e6b15390cf6c8b8cab1cd6340a19cc79b07aa037cb6a8801152e4cb2075c1f323d221ac4b492f101d654f465640eb83e603ac0b292790f0a5a6c216941503220fb42ef879b01be2004c538543130e4cb20f9c1f306720cf496c878b284e483494487a9036e10b43ce9257322e0db4c44433d867a54f44d78af8867b47a4435896907da0f0ca9e8caf2702326219cc1f30bbe1e6c1ea80df241e21dcb6a8801314e0cf41f6943306710cf619e898b26590ce651c932c83e747a4bc4886280df01bc4ef89e103e6645c36f41f393c2277c3cd80df2daa4cb4400406f877607cc344806f0f16645c115822501c22712037cbf717861e5c1f7980f076a607c2d588af25f6559c5f083c30672104c19e806f0696449a1e1c20b0a3107ce1dd85df0b3e1f240f9877326222f141da83c3314e0ce21e1c5dd0bbe4e7444b88af116222cc2d888d725424b344b288cd03aa1f340b280c10dba5a6c2cb843307862f720f9c5dd0f92177c2f992792d860594219961506720cf41e78bc508820ed42a9939d115e22c445988d725424b3446687e3039e4fd40f980c10fa21b741e1c3c311062f8a1e1c4ff08a6529426b81030e5611da1ddd6d50f36177c06f880107aa483c43b83bb13c64cb21ddc5df1fa60f94c53978910c622c4b748c9286db0ca4c234333a27662348dc417383a202a4051859f080a05cc98741d181520ccc051800706da07441dd83c319f239ac64f43c395021f2442587408777643c4d7898083a3643c4c08be7067a0eec0e88bea8777275c4ec874086db028c05483330b3e10140b992d88667028c003833323d2485c45783ed1ba654f4bd589f719410cce5f48dd5177a3f4c1da83e531c503161c1900a8153028c0548007018a0db419983d5284e059433183ea86db0f54a13816507760f541b683ed284e059494885ab11bd0eee5df8c3f17e10ccea1381652639069e6548b8b0d8630ca054c0a90146001c19981a687471e6c71083a313510cce1dd8333066223741e143e78ee650421e1d53d15f64b0c57c43bb86660fa4198836d09c2159c50643338666027c19883390bae0cc41dd8bc317ee0fbc61f981f02ca22dc2cb934f12322f6a1ddc331161e2f141f792e12b021dcc2c7935d17710cce1988492834f001c05180a9034e0314199840f11ba175c20291e92a7a4dac948921715ee2b3c0b2890310363bb45774333900e0ccc36f85d70672388c9eb833d07de0ed428b433995962b24c088abc8667201c19985d70b4e037c587879b178227244e28e231142140419e83e51212202449c8703265a2f5a199c807161e2af20d3c3c30672069c20585d707763f4c19983e5281a24ccc0f899c866716642fb879b1c42506c7ec83a2834f0ce41e181a706620cca0d3c599034e276c4ee83c78f36))) (q (ReplayFast.packedGroup 6 0x37da105c0f9000e31fc08ed56300dd03e603780e901f2047410582ad02ce57942f182ab131a25745558b59018e3b9410781b911ca176c5b081d509fe21548d3921711ae142c7828b5a855b579419b420f8b2a0ab2105c11d259e167ca99895d289a267c557820b17fa2adc1f18b7c8417167c4cf9533039e2ad208ec11d2bca167c96c928f01de1b7c593411da59e04740dc859f12ba4b9ca99899f040e082c5938b33166205d43da839c841710ac55b411d8bbe282c987948f040e13b4285953316662a9c5988b2b0f6a083a07cc06f01d2047407c949725b2167c0ed82ab000e54cc4cf850b0422082c21b8c8115da31ec06e8778886f073c52389808417001c19c870f0f1608ac0708a1e839f530439f885510cd063e0ad95b681f32ff407c411d80de03a400387050416063c96c9497321e08042768abf176e2f2c06385db02ea073c42a885910b6235c4748841127254cc5e78335023a14742858bc71792162c22987090a8a11bca7a418f8416001c0c78bb717a22f2c3da8ae50b62157c2c5894f178e4bec3f887032a662f3c38485091791063eb0a95330402167c2f08b110c1a13b40c7420b800e082c38792d90402272a105c007086e2f443da930f000e082c55f800717a254cc4a08bce886f177c2c3418f8402065c003818f01f21ee438687d50e12558c63d418f800e2c1c57f8b050f6a063c51640fba11a3b8c159910080df03a4155800700de03ec5c58cd3195211242a4854d037205d421b8567084a0da46198efd2df5159e654854d0b4e0fcc3b683731f1245748b483b7082a30cc7ee80911eba065418b8774886f32a40038cd3037205d41558b1b018e3d2421b8e808a9b169c3c58d710eda03822a4c00719a62a545498ca901d20aac10480ef1636031c7728c0d0a9206e4adb8c388a933eb42054547819a254c0ca81991899112622480e905560f8481344499a0217740038cd30b4e32a407482091636212442c885f11d2256c22481b902ea1decc04928d0a9233fc672843325fe1ac428f927a88933404074800719a6082458d884910be256c06385dd0b4e32a47d6817b0556092c16190911b823b948be8663071e4c9a161c2ab07c103ee07d92cf058510de60695b687c70374531883d107e24f495085a92ea50b0e07d8b6505862e4419bc6df01de4b62161c0fb0b3e0cdc5b285dd058606e46b5877b03ae2164474854712ba2de219bc0c70a990b0e07d859f16ca0aac2ef82c30ee65b0cad0932501c10b0e5058b251572159c5c740fb800e2dc452c85a1058603ec3879497321e33342768b090bb6075442d8841066e335c53180dd2bd2331219bd90f1612525c2768a5b14b24e9c85a8cbb2876309207dc2c3000e32141558cd907c6177407d8ccd02ea075c42f895b301254cc66b40fb800e33642ef80fb241d0b0e00380c7066d03ee2d085f30556001c1058b09018e212442d885f111a256ca998cd70dc211244a0833505860e3c3d986631da101be003806f17e22e2c07d8cd283c35334848406f80de4b3ca6f8b3480df001c5b88bd304024b6403740e981d2078421b877f0b0a30f45fe84108eff001c02f818b03b631c4621841102da4edc49181b910aa21642ef8a0b242e4dfc575949d13d65b94b9f8c5c886f03a45d3843701d207840d0877f19521e4c65783d71be60ec23c9c7932a7206e23c9c1db2aaa619a3bfc0e90ffa078221bc0e903c210dc0038bfd0efe05940b6816f19061d9ea138c7c8b0b05b43bf443783c203a400387fd190907860f085850ece07840748437174e32a41b987931a020f5c3b691628f274b7c65442e185c22c6a270c4e1194d1d9e0f080e9000e1d9c63f8cc702ea1e4a3b3c767284e0594003879399a61dfe39f94c110aa4fd23b3c00719a22ff4669453386ce0354bad41e181d207843e484110a6657941eb86df174e2d9236fcdf30dbd1cfe1fc88de8a672e9c299470f98a6645a299c00716e2001c52d8a59190a645c2258ccc83c303a40f08533259e2ff43bf453381d2078429992cf16c914ce07481e1259e14ca2a6c899157114ce96f8b9083c3078400384db99062ff464241e1800e15342cf953309b614cc0f043eb87d612322a6c00725be336226dc00717fa33541fc84db2bd2330a299cbfd2c2a2c1a19bd615161107860038bfd16dd06761f481c481d306b407481e1033a0cdc5df8c3d07ae17e451a81a10762179c906878b1c2a14cc3f34337835a03a40f0819d066e16120cec7c908220f5c0ce83b183421e7a19bc3d7034205b41d841e181d206b4003833718fe001c64281e1271a31f20f0c0070bc617cc51181e0866f0cdc0d6444580da01ac60c43f78f1606020f0c1a103c10ec66f98a0e866f05b41dc8373066d03a60d6870f07ee03a46548ca728aa258496693730ee64a849ec81a782ca05bcbfb81b881d306b438783f701d21d9c68040e9835a1c3c1fb87930b0a069c1d882e106c61ed447581b907f6080cabf81a101d205f4022803f28fd03a610185992aca16f4074842d2d450ec60d383b1077245f21d8c3b10772405a1d8c34d0f6a23ac0dc816d082e11141dc859903423e4439f83b10f4e160c3ce854d0b7a0724a61959f0f46234a2a6d1270a6e17e40fd80fd0f821adc3d4918d0a9a48223e0c101200e14c471f811523091e9e4cb87aa8e7f265ca7144458202) (q (ReplayFast.packedGroup 6 0x10fe726843f233d200614682c50aa21ff6134917c8ff7099c8be47f786023ca493e88850db22aa43f9c27322f91fc6335873d0c8a11ac348891b123a48f445f824f000210ea3f3c0b92e351f8e87392831af51f561cf91968f9b049c81347cb862a44123e0c4131e511ed608296208f6746c48d687b30f6a190c89b87390f824324132866b0f4e4414203c2cf0626101a3e0c05d0506341a3d9d1b1235a44dc8d987b321921ed413286690c861ce428c92a312511ece09b8041236244dc02e8283013a11943d987b5855639742ab47b38786177e13d917c80b7016c2ef45b1891216c2130c26122f91e9e360847996a262c21a1c73b021a48cc1a192452c3d0eae12c82bb0c9a62f44928929247a1b64b2380011c0d02b6848803b236244dc15d864d1b7636fc343828b219209647038e09127e21b443a858b247a24acc5f91b30756441402c80ad22f90eae27680691b7636fc18a8f292c9201643378479119223bc1d587078626465a145c05d05161c1a3cfc11509823edc8cf825708da1e7c8d6873d309d1e7e0178257050a45f4864805500ee208c45f843b0c9e46d41cd8793a44a458a3c0d8b72e351dfe18c816a8ce301dc4108823247a22fc21d8615049d1926b2485068b6762fcbc385190c96192486491ad233e46d4142804f2e0d10fec4797a32f8a19c2203d137080e107402f43a784f245f21d2c39f063a465a056c6c10c9621b44398875099e23144959667087e1b9c1d383a5015a17643dc85b28ef712d48cf864b317e2494494923d099e2304bc397a3219246b4142967b059e44147fb8b551e511de609690268b631d342d8412f825e409a3bac73d1b851c7e323866b23d6246c48e923d10de093c0008e0c800759440018e0c8e1f0eec794470d9c9a467cc47802f0c8a46dcab8964e8e0f00f409b96728dbf19ac34888fd316119c6395964c8b5316a43724663860646ca306c66105ba3872300c5192365177e095809c8b6319d414893988b531b048824585861a3ca22b3c3091e51151605380a50a89157e8d38549828a409a2a2c9b11e5109de16e82768a470c048644507862a3ca2258c4b1235913864808e4c80b319c402c824e89634c0c86444a98266439a224c2fb1e5110deb348e4c885709742a843e385560dc21edd88f23590f1611b909087630acc7724233846615421d6c30321910e760c889e486731ce4107c6433275082e72b8e790a8239fa0f0cc2b2e3506b6a2a83f50e3d03a6623937280df001c07482ab00de06840a780eb0f9237046de81ad03c2082c0c087072f7a14fc2f389bf18fe28d41078045189a375ca61815b2122458c11984c124e2467c3eb803b0f0246d2119c2ab236235d4a94420b835a03ac0a7820b00dd08b61ac8d7a84173e6c0b79427000e0ec463e41e1835a03ac0a7806f034203a4155820b030226dca648ee5018e078457a8e0f09664832105c2ab1f3605bc10583b1045a2bd40638ee50b2e08ca105c00718fe08b463e41ad81d6053c03781a101d20aac0b68f9b0302179c0d6820b041e01146eb8d751af60cbe09c9026841f0aac77281e12e3e0d64873420b81d2053c03781a102da3e6c0c080eb035a26fcbde87070556001c52783c5041601146268dd702b61e2c95e420b85563b940f0971f06aa439a0f0c2ab23621f9415f81e0835b06840b68f9b030226dc15594c904161b7c0d6420b9dca0aac19c9091057e0acc8d8971b2209073e7f78e7505723ed20e3ced120f20acc87840f9a0420eb47da40eb838e083c037814f076203a40758a0b06b2073c101820b084103ae0d082ab01d62bd40638ee5046603e42cb423395ea0684645806d1c9a00f4a5880d881d70aac7078339212208b44db94c91dca0afc15980eb23624414b6185230d9e527a116c2ab06724244707969b01d6236c77240eb857e03aa107c1c7029e01bc0d080e9000e31fc10789bf03024cfc63e420f83420aac0038aed065e031c7cd8ee502de31f42f0820e838f053c6de8dc100de068407482ab02da3e6c0c083db045a08cc1ac9137073a424487382bb008a46c42f28fad2986071a119c22d02020f6c074806f0342053c0b68f9b03021ca41b79137073a42448738233057646c42f28527098212c48d39027233e57ec2838e4c873b26dc155971f00965b8c2ab422d87b603a403781a1029e05b47cd839d136e060415594c91dca031c7d68853212208b487343db81d201bc0d0814f02da3e6c1ce80072c2e334a1e2cc1f078a45f21cec9b703020aac7078339212226fca6490e71dca0afc159917d236244141c7875509521b3c54191b4865f0aac0c083392122383c2768595136e001ca648ee5018e0afc5848b0712ba2b34af491b10bba401c57e8b0515fe12ccc47870905c3114c1ed420b800e0fec63f41d7a0766014a6841ad8556001c581821b018e3cf407c8e74829f03a415581ad029e059c1ec41ad80de0ee403781a1035a06044dc41ad80de06846f9814f858603a208ec263209503e64db94c880df03a4105811d066e03e40d68b5f041228cc51a806f28aa25844b392a1254e55841ac8bbf05c2180406d832f1822053c82181650182075c2ed854703710cbe01a8ca5065e44da19bc2ab02ce0f82170c11d01f2073e2708bbe835b03a407c81ad039e01ba116c22d06a62b520e7c1cf05c10ab62cd93252562) (ReplayFast.packedGroup 6 0x236c2328481233e1a04772810f10f2586c461407b821258ba015c05504c20d94003873b022a30bc43383492366224c46d88250f26119403b807b005652b460244e1a36244dc1b282610aa2001c84882ed155221b4437923d11225e1c8d983152caa3ca2269d1b3087f1cbc4334343a26e46c43948343235a1d8c3ad866b0c860994c7f868f1e52246c91e84cf09c2134c18a87b3220a31847724343a26e46c400386b106ca09842a8855f1c9a10fc3a691a70d120bc41a185068d13469c89b91b10b5301f41a18f288abf09841b2872910ce46cc3a691a7022a0d2444986d911822aa420790912476467a269d13704ca46c400390910576154417683151e52122691a9302887f46c489b83650aa21ca4003875f23661224c678f2900b601f402082f486cb0aac15e82bb1dca59ec848436380825c1a08dd2351201030e15580d8806f00dc8648ee5102e0d9406183592362046c848800718420d3c02f8efd0dc2308a08dc007057e00cc58b855110e60d8c4138c21183e046c726812902863ca426991a68237040402a807709f6157a061c365102e00dc77290c923620ca447488eb05560b1406191050d820d3472680071842307c56883a90a02243c8d38843013a046c4fe91ac86cb001c01b8ee523620d941b3836f00be0afc344909086cb1ca440b8007006e3b9486491b111da4244472843f235a19ac321868f123a23cc2d48ad106ca56fa2d4c643018e20042d448ed8e52001c15f88c90aa246b41b287570d62307c56891a709fa3062061c34d018523ae2a89229018e2b5c370821d27b62b62061c00706e22b4415582c50186040c8828f2920fe0c248d9487980aa21e2474d0c9102e00dc77291b121220afc2a882f3162e21b491e82fb11d2015c79448e985fa591c8d948e58e523b9486491b11c9a00a447291ad0c8623a41b285512452031cc478dce91d3001c56880c706a21542472cee50eae239402784c891cb001c3ab865b234e091c088836515a1205e86498e70ff639348be8269035646b221fc3512cf1027602085b1091214c404e805b2e0110ae6fd8e7502224072197c5990b4648b2119c79b14ce53ea10ec5bb297d03fe0cb81fa806f10fc01b823306b246c417e91b3219202cc164920b2a9a012401e82fb01fe42448cf8e4d1e5224c412e821d235908ce164832f06e100de01b8123027a04d48d890c9220a3ca48d38e4d04660d8c21590911fa248a48d6864304d61cdcc47868c88570ad42154233a20a001c8d8881721220b6c1194817856a5dda3fec00718411c3e0038cce806f10fc8d89105006e0d3440b8233a19246c47e88047245246b4123919f0c8624c42b386211c9a1ff438740ff8fca17a4b8c98e70466424201bd0c901820ca41b882ab05b64244c7380071842307c56885d70a0257b407f9901006e21b47034307a9fa0c1c94a4759843607da21fc75921920d7417e91b3236202cc164954d01b24244024803d0c9a467c726825d087e46b43ab882f234d1d6647290c906ba0b6c914919f1fa246b48d8954d0ace24c43ac8e4d0a3e41ba472c8e506ca205e8d8910521220ad440b48e586a246c48829091000e0ad402f48df842e4d8a46ec30305fe633246dc65b128523668988d9890b718e421883a110b5106620c93629197533c96248b5916a232c8bc825b2111235e46b919b08e2390a46bc46b08da391a45cc8b92351234e7058e49056a3892465c8cb116922ce45991a2919f209449748cb84d2097c83c48c98cd6191c347958f2c4d22fe7928e53057e3c2245cd089056a43f245bcf09056a3c42120c537048122d6862904704ea42e2459d0fb056a421a458c65b113922be335868e91570a0c44b48a182163c5a117c2290daa08ba44ec72502e208a41898fc8911b1e149444877911a21da44dccd118fe4edc6634899a90e07ea44bd6830839223608a810f1db9214e4298e45021a3792441c047009e133243cc02900ed21de6ec81131ca121c6084810f1ca521ae08a901c90d336e46d585411a5d219e91a978690cb2194723827922f1219613e827b1c79217e15d91a880034ce44928929247a1b6411b8e0721820004b23485b885e351a42cc64d10e22aa2429c11502123c82426c30b0839212e33690f32cb12106848825d075920fe3eb92bc885310a48be47778d820adc92a45678ace0c0c3bb45678ace424441f8e4d0606432433582db051a48a48cf9727236a0c0c86482fd220a3c041838f29243221e445f91d5132a419c7cd483f8ace424416d8303219220fc24991a6907f12d441ec931233d124e249891d117e5e8c992919e8acf0c0c864825f0606432433582fd220a0ad436092550acd1b96321847710e621d4462892b2f461b948cf8737101f12d48d3479388ca230441288c320f6467c24091a688530c143ea42218cd2393425d84c1234e467cc4787310c8a48bcbd14153844210a445f880f23aa054c3c991b4905f194c01d825d00aa11b4c2a9646903b59ac726481b80a6042c0724819a33e13047724817b1ce15423bbc7fd21911c3e8d891b3235a59a4864870f00ae3c04794470f8e5664ea10ec0570c9a1af4b238879043a467c38784b50e5a469a10ec8bf0cda0874214803b1d7e23dc847853f0eee1d9499191b4902b09fc8be4807887e1c3e25a82fb0e1e469a401c0b322fa0e347cd83552991)))) (q (q (ReplayFast.packedGroup 6 0x43ad875f05161dec726409d80020c0c00083011e5246cc0569105000e46c406481131dca0adc02f9657069e2224582892b0206041c28c8e4d234e02748d641139fa25c643d440c98002441400391b106a20d7402f82b71dca59c4002862104a902b68d89105000e000484882b500be0bb41818007220a46c484882b500be0bb48d991b1056a19348d886c100020c04794922124f9016e432912f223e09fc7164059805e00a476d405790a61214716402b91fe1262002c00900260362000c02b04ae46c486480070002016c89b8005015a3b9415e8057235a1ce424480c880af46c489b8ee501920af410f80071b7636fc12b8057020a02949298893111e1b64409882510662c5cb24805901c6424430e866f03220a44726917d005241241cd880b034a068c0aa88d0815b44dc00390c92362095c05691ad0e72044c79482c5052e138408f831509a63932162c257219244dc8d6873902263ca415584130535044e0038dc30912042408682ab1c9a39748d340ad816644dc8d8825702261cbc39d91b3234e1b5418a8f2903de101c89b84b5233e001c848823710de224405641ef85560aa2089d1370b5203261888f28800b016c89b8007236200ac12b91050aae1b040028ee5014e58ac28b9623099e4244087888f1c9a0d04148833c800b016c2ab9105226e43248d8802b04ae00148d6866b0c861ce43d3400580b6001417690c9226e155c0008007236200ac12b82911c9a1074117843f1e520c748d9400580b6155c89b8007219246c40158257000a46b439c80c909121f04726400580b6155c8829137219246c401580050e76469c25a919f02263ca408dc1250cf9044e2ab910504ae08bcc808e4d10da0a441e240058d82001c12b83411126223c4488813099e23cc15080052c3e093a02dc00106a600aa000c007219246c40158257000246b4335864300b644dc39c811b1dca0af43da8f2922fa4b5c08991a7204e07bc3ea411b800246b48d8805b226e1ce400390c90056095c08d82c5074a0b3c27084130202370c79443a5a36244dc39c86430cd644142ab87a6858b000402d82970055046e00091ad2362016c89b87390c864324015825730a23932064d1b1226e1ce400385570235016e8d88001235a432433580070056095c02d8ee501920a3484882bf162e017c43682f3247a0b14395864923650b1615f88c88193016c77290c9000246b400391b10056393406482c507760e9488243bba35a46c439582fd23650b16726800707764414162805f018e124c8d383570a9200da1ddc007074b0adcb9a40c980b63b9400091ad000e46c4015825721220afc58b805f10ea0bcc49580c91e520c54300405b8002001c8d8802b00b604d4146803d2416424488282b52e69016e8d686432192095c02d82db008e4a1479483bb074a19ac3468691220a246c17e923d2c9646ca1ddce4d311e11c4407405ba35a4324848805b074b1cac2b391b280b7016c1d2910505fa46cc35e844904ae0eec88583cf234e134423283550a610e9672682b50d821b9202dc643000e095c1b0805f056a159c88291b30d7a201a000c007236200ac12b805b226e000439791b3074a3b9415e805f05ea0bc414883151c9a3ca4438802907570cfc448882d30c10e968d8805b226e000439d91a70e5e46cc01586b70d5a1a84359825707560a4472683a5045e3ca40928b46874b138436a850f113a1c9a117d137000e46c488285570d8201ea000c05b226e00ac35686a10d66001c86491b104ae294c3878a5100023b9415e805f05ea0bc41488c811c9a0154087802910ce0d248d98893045e1b544128cd529e64df4039888d0d8e2a2a000c6b7000e1acc65b9137219246c412b85a900023ca4148917d1c9a0e942708315024a46cc8d386bd09de212a1d2d137000e155c43383a523650eae25a919f226e001c8d8802b04ae424415d823700be21bc1768891062a3ca4056c33f021202b47264001a362432489b85a91e52001c12b90910576017c1768315236600041d5880e8b53001c12b85a921220a44726917d02c6042488283471126204cbc391b3073e1c1a2d4c00705760d044498891102623ccb0f964880b7001c8d8802b051e424402d8ee5057e5cd2164c4fb1605032658b887310620afc01680c880b700ac8648429051e42441498e4d005a46c432682571e52016c88282fd059246cc401908e80b70ad402d455fa4925e1a283d901249d138605982cf2a991216450912c878711bcc274343a1f657dc76e40c9814a040c06443398f7a55da130c2db2a9901f6419882080b764044368aa8806f001c582402b806e46c48649137068600ac8d6873904ca098403e8041067215442428ee505e213843da8f29062a016c8d984650785138689b82651dca46c439c91a70226588456b87cd1e51121689b91ad04ca15448d8873904c201f432187b3059e469c88285a90d82119436f4339806e432401591ad04c244dc13291b100fa0aac15e92291dca467c3d987f1234d01f689b826523621ce400390910576154417a871f06821194449807d10264c0c7944261a26e39341328055067246c2015c037219200ac72681ab005639348d8913706ca09842a8909105ea12148d384b5015a467a242c3650b5211942428e09233d00ae1a1913704c246c41b2800709c200ac8d3843f2366) (q (ReplayFast.packedGroup 6 0x20bc8cf442186220a1c8648e4d1e5210848d98489234e1fec26a810b00aa0004b2c887d104e20e421f80e508da151440c44898ff6121600084bb1dca040c2a280552cb221f4413883930e2039423284d1204e0514298442180020c44143894523f219d43648727069a5b246e64311850e43247268007000244dc1318311236619b4bc3843d10fe469c47e8485235a1ccc43384210c82197cc47964e890b44dc1318055000e000432a8485084300041a4c4bb043f087c0004311a1920a1c1888e4d226e098c02a8007000210848d6866b02aa12248d381150e7a11c41a49635087d12261318055000e0004242c24f021e112625d8ee4849f49441274155862a35ec0aa8786884344dc1318055000e00042108945234e119408a8437245610fe000907b00ee3b940168fb721210c46726913704c6001c0008f29021210fc8d68655062246ccbc3843d247a469c447833f0976087e6cb821f21cd10fe89b8e4d0212098c003800126061dd443e923d234e209c447833f077712ec1558e4d1dca439cc389229311d0c4600086c9128a19d48fc83ba850f0d4c143429988e201540008901126221f48cf8827098241ec7724287850e095c72690c9000e44dc14c91a7087a0c448d9443d822a0a6a21bd13700020aac18a8d7b0f3e1e1a188c31d08390a660009137050e095c8648e4d000e0c448d6829902aa3b94087843723665e1c3999248886f44dc772810f000e0c544808d9724a10c4689b8001084246ccbc3923d111e001c89b8257000212ec772810f067e0c443c344218d92137c33a83bbadea1c9a143c353050d0aa6259883c85371cd42af402f88ca12048db802f233d0a1e7948e4d226e042412b90c900020a54c44829b0d420aa41918287083d0aa636782d10552007c1dd8ff0883f001c88287870a0d101e18b842084e3235c13843658ae21aaa032c6c90caa0d9433f8227128a1454a5785a3045e16e403243cf9e220acc784425584aa37621e5ce0b1bda0e1c71b43c58cfe089c392877e87770324954896a874b1c9418e816a86cb03546e6433dac3a5e8a162cc0d03990a2e36482250cc205aa0afc15f06f10a1e20e831d0d92225c14a988905d2373406484bb045e53ca13fd2a9079509c68d08e4508de466212ace250566382a11dc0071499066e0cd989e845f10bc21885fe843f0b443c041ed85a21954359878082ab0a6c7db411390ee38b475c81112259041e2bc81c281931e0c80840ad8cba634204ed0891dbe0acc87e407bb26e39d2032d2a90ced000e95494aa80030004001830f0002000c17b884d00f600040328285235a46c400182f70eb644dc39c8585000e294c14291ad23660a0c12b82f7226e089c386866706161e848cb83f519ad0196001800106160004001807b05ee107418780ad059e3b94155800723620bdc89b91b30e5e027418682a51e5204141a2889111e6019428c91ac80cb001c5298dc11b7a089c33d865b0d72168c9be8064815b001c8d882f7226e46cc397809d18420c3402f832b1e520d9415e91ad1dca09f472697db0f66330426a91a6813b46c417b913723661cbc003875b061a0d94794805f059e3b9408283451126224440988f32cd616cc726407ba12246c403d80030002027489b82bb0c9a0c3c8d9872f000e055204ed091020e44da03dc00305ee000202ec2bf1dc9000e00391b10002441436080030e52017404e91370aae1cec39c872f234e46b48d985b1050a236c18d8e4d08ca12047948053233e02ac7fb807b0212192c0178885110e09e446088251072230c21e80751746038a04ec05d000644148d880010cc61ca4360872b0e5a46b48d3867b06023f440f68f291dca119424080ab056e467c1508881118501760019105000e46c40009091056a017489b82ed0e5e087c02f405d800201748d88289235a000c395866280bb44148d89091056a027405680010cc6027488291b121220174000409d800e44148d89091056a017c17980010cc644148d89091056a000c000872b0e5a46b48d3828b0fee3932001c001013a032412b800305020a0c726841d045e0c5c79440038192095c04e91b1220a1b04003800121220ad43268113226e000c10fc1a52365000e1a08893111e1b642678002834b0c6420e411f91261b64a77411384ae0a1c42c8e4c8193441400391b10002044c89b8557023e0c6c7948ff70192133c8d6888f0bbe0d0208fc113236244dc2ab8007236603248d68643023e05561a0889111e662fa08fc5df226d032600091b1220a032408991370aae1a5c9148551233e047cb3d9671235a188413e8436822746c4882809d0192044c056834d22fa48a48cf8155235a09fcadf8e4c82ab3f4408fc80d1dc9044e8d8910505560adcaef8ee4819346c4882800121220ad4064913705da1544083c26f04e2041a064d10521220274000866323620ad4000805d015b0d342a8405da2fa0ad413982ff06020d64726841f1e520174afa927d1f3622141c6823a813b000404e8257015a0a0414282830aae39341178f29063646c48d68643226e095c00391b30cd24ae41a0409da20a001c8d88001015a027489b855700be0bc4064831b1e523fdc267888f068a04240868e4d234e16c43d940c9800e02b404e855700be0bc48be8007226e00040648c2104f609e4083c81d235903268d991372362) (ReplayFast.packedGroup 6 0x1e1c39384d109a5019689b8e4d074e01f48d38059000644dc01780070002308460f8ad10e6a13d40a591b300ca306a03ec0030002195402c867b0d7244dc72683a7000600bc003852115a101667268f2900a6000c89b802f000e00048648263184201648d693030e7a19ac43e91a7049e209c1dd40599c9a44dc8648263005e001c0018f2913da014c000865500b21b2433a894500fa0c4c8fc816a800744dc7268001050e000c06491a7226e46b439e802f000e393423888cb196d000e001825701c60a141869091226e00bc0038d7b22aa4a0400082370982467a071c0c9234e000c12b9137005e393400390c9087a46cc21b805f0f9601540038001067e093c449888f0c2a186436c84cf29de58ac84882e91dc903260019137005e001c064831b2366038c8d68733025e2c12071c00301920c340648285000200bc00384bb22a9032672680012192032415491ac81933934864805500024eb40018257226e00bc00380c9236619b412782ab0fce0aac08d878681931b2433a84df062a1c9c18e83a5051625ec0929154800744dc0178e4d000e00047948109000646b406491a70e7a11c45828cb70296130424740c9800646b489b8f2904ae00040648221236503260648e4d1e520c3c33f80010d9244dc084805304ae02ac330847709a20f1439340c9800646b489b8e4d1e52042412b8007000243243ba82a9234d000e7948257226e00bc7268007000646cc02c82850192469c39a84d52fb23302064c0010976424401691370212001c77290e70755016689b8f2923660004726810900a600bc0038dc11b7a4324b25829b0cda21f491e91a7049e209c41c888f05560d1c02c86cf26aa17a425d8ee5064a029482483e501ca038ca0695cb0e121ef466940039c9a3ca412b800321920a1418780aba12244dc0848007220a35ecb17833f0c2e047a001c67500021b2432a91371c9a3ca4084805304ae000c117807d045202ac31f80c91b9901f60009137000e441420f807d18da35ea03ec24f0c3258ba001d1370cea000436486551c9a04240298257005e001c03e8229015637342f484bb0966000c0b8837512f902ae003800105560b5c168824f067e3b9484886152fc6224a03ed13704ae016600084bb083d00be017835b005e05541808e4d00023ca40d28155005e0bdc88280591c9a01f440a91ac80fb07b401781551c9a000432a807d0fe6424203ec34d242101667268155005e07b47948203236601648d6805300fa469c2388499119e10fa03ec1ed005e39340aa8f29040646cc02c91ad000212ec77280290225016602980010caa301c23282f7220a02ac02c91a709aa10fc03e881a80b302ac23280010caa014c25d84811dca467c02c98711042208c267927d05560acc8488153048e012c7cd4203805e0c0c0aa41ed86a600ba0d2c10b0206080a089ce4d1e52014c00084b3233e623c19e402f82aa39340038001226e00bc39481a5062209bc13e9091235a3edc3a387511dca46cc8d3811303da3ca418691050f0e1b14b30961883db3edc394800700a6029426a80e51066223c1a281ed0f0d0c460d2802f226e0554726800106223ca4143831b23661ca45108761061a44dc00091051a9e1122188c1a5005e1ca489b8e4d000e042418891b3068e224c447882510660c648d6982d0e190c6602980010ea2469c26a843f01ca11b40528818862304240298729000e00043a48747234e46b4238843f104e22541a34287821e0454101cee50976469a0d2c1550622095c017913702aa39340008f29021206948d6820323661d84110c4b30e19080e794913702120d240d2c25700021d1c14391b2805f44dc0aa8e4d000200bc8d6827d0a0e069406d831b080e46cc3998c2f0406108456b4203840608245cf8b3f043f062c2c89490834b141c89b8e4d005e46b413e815500023ca408481a523661ccc3868ad7044212cc0a541a5a26e0424029827d000e19fc1878319220a02ac0d29137000e00043308fb705163b9410f84d10925141e0aa8311226e393401791ad04fa001c79481090a0e46cc33487330e1a0d1c449888f123e23ec28a91a708e21354385964e8a2b12cc0004507a26e39347948109005e0d240aa44d3814a124e6be925288ef44dc0038001220a02ac0728833111e0cfc25d8786869344dc8d6827d000e0c3c45581a59af642449408476805f44dc72683a702aa44dc72681a5005e469c08a8349062205521a4d1372366469c39a80010caa19ec79484d5050e30a48fb86b8805f00bc7948311862e1072017c1a52366000432a867b226e001c08482870d7200bc413889506920cfa143c285083a0c2c89b8007220a35ecb224155850e0d6c1438729219239340038001226e098c18891ad02aa46ccbc3923d111e0d1c210c10f0a0d05568648e4d050e44dc18891ad0cd6098c3948055000e00043a491a7022a370c7948155049d0c46131800700021d1c3a891b3087a469a143d0c91c9a00041438311084246b413584932366134c79482fb220a13bc283c2211dc913be13585450e4241fc84882ab245220f2269c26b00aa592c242887d234e209c0858471087d124e1848e4d04d601547948447234e042c2389933087d111e00084bb1dca3934081826b0002111c214c4b3311d108618890c908521082244c0011f6e0b8c94290910092))) (q (ReplayFast.packedGroup 6 0xf1e20b9521080e1e6c5a48421000e268c4d0840708520f1c21a8b6c878f16641e344358842001c203842907aa2dbc20b837316ce040427a9835120624141e9c8a525424b341e94429882e1084203800716d216240038b69143651f45b7441788420a2e0038b570516301448292a1082d0a2e0038c05120a4b349508c8327e64f641d9828a88432ddc203441f8d625d2220bc5d7083e074a203c4070b224d04602890726fe514420b441f800e05940b78766882f001c3d88c84880f4d0438243c596b2558c5bc42c581620b120f9c43103e505762e0815c876315dc1e24367857a0ec2054c35b015109de1b38276872b168c1ca424d865209321ffc799111905ce31e817287df1efc21a43df85564d0a1e8d801088507ce0bd81f280c714f4031415d8a7a05721e2c56b0f5d0eee2bd89928763435c26b43ad8f3a50721d5c3fd2d290e9e0b992ec874b0994c7f437180aa4492126c24d18e90a1e60291ff050d0db61a48b0886cb0b240fe81970bae284448292a118590a1e2eb81d328520a1a1a6c58f06934bf4a2a4347800e293a1a2d1dd0f521a941f7433dabae48dc28990a08633309c61a936c86233acc15f905a85ff001c5e642e3800e33620d6c00716d9069e10d8ffe822717542c88c052dfa24143b992a1034e074a018c5d528aa258496697ff07ea4ec408986c112ce4d3c95081ad28a21ee42f595810ce607540e991df0ab613d40538031317223c4423884485af3de48a3854122990b262c4965a8553169c3d687732df90a6e04f8cc685330fcc838428b980a24149508287934a027a13ec59908e62e6213bc527162909ae15583de84c7534c1d4424fae7660c211bc19320790886060822081531c6c1fe897f0e364fb41fe951f015216ec1b24221aa760752108ced7224e0af48c54203b066301208fc36d1bc1046e2f0811f314e4b3c2d095e902e2001c08d821112f6080a108c11b000e047c2d095e902e24b3c1088a450405084608d879b0422088406f83fe8443046c08f85a1000e57a40b892cf12ba29043a08211000e257408f92cf02362d2c65c42118236001c08f85a12bd205c42f08587259e272c101c741023e4b3c1ee411f940a047a0f6c007198507ae0038cd4834b001c5e841558f36167c3d741538bf601ba08fc5e10b3e183c08f84172a662574af481710836245c077812f8bf603aa08fc5e10b3e183c108811b28fa0f7208dc5fb029d044e3dd83d081cf16ac39f40e58a4a1322071d57d047103262c6816f035102ae0038abe80fb001c5e3407797fa2f3a032c3f917a1016605c8db4800755fc56f4001805e3934001805900ca0bec882807d235a01dc8d9800106e20c0409190c909de3b92000c0772366000c000806505f6441472682e305ba3b9484887210a4501f6001800100ca0bec8828059005e393418090c900ee46cc03e91a709123b94390909105ba1de4684407d80ee46cc00180650602432400082fb220a01640178e4d097604c477283710e420b74848407780060c24032c003005e39340038f2900ee469c03291ad08e201f48d984d50e6202aa03ec303219209ac14c406580ee469c7268f2900ca00bc003807d236613540648b0315fe47dcbee40c980ee469c794807d23661354001802f000e5f6c06490c905fe23748cb83f519890326003802f00b2306c3fd8e4c80fb39340018f2900ca01640178007000201f416e834f10822b4203ec675128a1b246e697b9060e1c9a03bce4d00063ca40328059005e001c000807700fa0dc413b8ad080ef3934001800109763b940148f2900ca01640178077236601f41b882ab0596441493e882b30c101f62a4800280ef0164001802f1c9a001c000807706e22b4416e884080ef14844a240599c9a000c02c80651e5204040178007000201dc8d3984b0222409c772821b042e07ac17180af2992481a03bc001005e001c25d8ee5018e5cd2032c1a500010166001805906020164001802f000e432403291a7019246cc03b9091051e46b43988779160901de72682570006016417d90c9019246ccb2c887d104e01948d38055220a00bc003802d00fa01dc1648b0481930164184800280fb001c1af81230762017a032ce4d00aa000c000805905f644140178007097604c47728b0500ca46b4214877080cb001c0178b030bae000425d8ee504ae0ca472686dd0d0e0a3cb68909115fa0acc2409625233d0166001802f1c9a001c794805921920a248d68065236601f48d3873108e21354055ccb723ee330203ec00300b2432414491ad05024244726802d04ae044a032c003075a016612b8059235a39340328299234d01962238f2880b33934794805304ae000c017828f212200b403291a700b246cc26a964b10fa209c41c807301ce068481381db04290166794800328de01948d38e4d00060a3c848802d0002014c12b802f00b23b94260919f08da19c2032c003051e42440008257005e393425d84851dca46cca378059800e0accb9a40039c9a000489b8287000644dc0178e4d000e016403290c9063646cc03e91ad04fa1ccc610407d80b2000c0328a212191019601780070006393489b826315a2307c610805900ca469c27a80f718350196003812f15a101660019137005e393400380011e52014c02c8065235a09f4610873323661b24187867f015619847db83c51dca) (q (ReplayFast.packedGroup 6 0x3a403f80590bae517407a982f195e2a9455195211722385c05180ed19d103d6074807f00b22d04a2e82631a0503b6a69891881d301fc02c80630b32516408080310afe027c07485610b1e218c48281df11760ea41f280db1fa6339c35f881080ff00c403f8b4101e901fe02c807f00c6166c2f280310bae15fc04f858f13a2273c07489050752180c5ec84ed09ee385c5ea83ff1be20d14a1c87732ea903a695092cd27b20ecc9f9407f80c615fc01885990226115c04f4059968201fc02c409fadfa0f9c42b407f80c600c403f809f01d22b2c0bd8b20813f027c03fc07f01d200c4a2e9563157903a67f9836f04120f844f48533063a09da03fd45d006205e403185d70afe044c1a683c480b3175c018806300b201fc07480ed03762c846818aa300a2251c0f941bb80c605eeaa081650e2a5fda076c5e517ea2fdc56589e701aa08240288bdd0b1e17f427d855d120a241c36e92cd119a5d6498f8be30ee6114c5cc827d086651eca7640e980fe027e04f80e92a862e42074c0630afe044c5bc858f10ae0eccb7e409f80622fdc0898b3480ff5174018809f01ea018c01885d701d203b41048ac7157a01fc56040e9a6ba1dcc07440ed806206ec03187bb0b3200c42eb9563157a2ee42c780ec813f00c404f8179a8a22cca04fc0630062175c04f857f02262c9c594807f8b1e17f442b96fd120624141c583d280f711049ae83950a421e142f6405980c607440eb80310bf601641e092df1221016603181d103ae0f8410182410bca0ab40bd85990a7e29e45908aa3195e082403f8547201a47f403d904302f20162120c7b9049e4b74656420380c6080c2bf8cec8407080c68181f3172232bc27d91228407080c0898b8e8407175cc18811312b25da45bc41d78062175c5fa8bf71596279c5da98310406256459a934f00a217f45ee41d1a8ba00c42fd81d12ac624420e8c0630062175c0e881d704122b1c564861f0afe2564bb48ac083af018c0e883e11f5a00c4ab185e5055a2af44e489c50a8e0d640eb41d18062175c04f81d10c3e080c2bf89592ed22ca20f9d45d19d10756313885a83a75c841b181bc81eb03d45fb40639682018a0e8c031166654845e141c9871e3cc20ddd563178103b63cb83f515c213b44e295fd09ea2ee45dd809308b203b41f540f5aac62f0a031c1b92a0206e40318031080e2f1204fc03108fd018e97b81b88063018c20b8007013e00c450f956314b20f542bf8a548063027c0318031082e0a1c0cb85f90a6e169414580f52d960e8a07ac43f0147147c2f2844126ba07cc3c28552813f105c1e683310061018e04f8031082e0a1c0cb85f90bae001c031897b143e290420384fd2c022924b1d890500be4a842f286f903aa0304be780f480c717e41438197082e00c404f824104de166c0e48e210f365b2c0dd87130e32103405180630a5107262eb81c90b1e580448292a103a60594a1380070bae07449b087732dfa558c66c41c9800e072463c426f800e2bb4ab18331161109060188417066209ba04fc28712ea0a1c0188417013e1b440cb85f901ea0e9a0e4d563197503d600380170c62287c231956304821e6c52c409f882e0a1c0038364806303d420b8287032e175c00380310f360aa4a3e83c7013e05940e481d324be4a84482860307520cee27b8cc0813f0aa419d8597013d0cee20b879b05520f1c1ee80df050e169c0cb85f9000e16242038c811906316428087b92dfa017c73696a70ee61b74060927718120cec21a840114de202221acd77226a11f489643c7882e001c5768b07080e15fc04f42a98f36105c2eb80072fba180c48292a128fa4efc00384172fba105c2eb8603120e233448292cd050e169c0cb85f9000e070c03482a904821144bfb877327e632e42c78475086627c2154c5d70c062414950841703a6241c4668287000e0b2404f8175190631e4b7e82a90a824fe2018c0f5082e00c41e39827079b175c00381c9013e16240ba81d0878f175c00397dd0c062414950826f06934efca13426f8bae001c16481d1080e027a0e8c349190900c620b82870bf6001c1ee8001204e06dc8be876d079a32046428031190507262eb81d312e6027a07ac287126a105c00380f514b2558c50f40f5886e0a1c0cb81fd261a105c2eb80070b4e649c21f80f50f2a16f40e48379277607441e3956306e6309421a8e3b20ee0f64137834f223903d66408c8528aa1e5c1fa87bb12ce57f49a78c79088631ec07a87ec888713d4a8d982718f910fe0038a16887b008c216920d030910de143841707ba10d60fe902688535744805400387f6000a1cdd01720160e6c7eb441787f60a1c95b81ff269a405c815839920150f1eb90923b00963e1a145c79d28d90a1e143859128d20a2a143c3c7050e105c14585fb0436001c203837316d216641ea85e507ba1e348014417851654841458007050e1bda145c28705150f267018fff021e3a02143cb77082e0a1c1e444219af635d487344178792105c602890726fe16443d885910bae0d24657441782260f265bb84171be6105c2cc83c90bca10842bf83c50b1e5bf498488568843558c5c8441783720f24203c17515b90f265bb840703720f1c5558b6507ea1eec2eb85eb28aa0d24339991112ce156c2c785012ea623d41e28b61168a125c1e4440796ee16242eb834916c9) (ReplayFast.packedGroup 6 0x290404d8034822f0d2c02f40d9a61e046c1128021001e08ac0c280d91f3103f6176853500bd036631d862925b21e4202cc345003b007402c80f500be059c1148225045603843ee80d90652105450c80fd20ee43bc15a917081fb089c1cc95c481b3016400e80f500be059c112822b01c21f7411483df213a413c1c08c5520d10166106801d803a08941159334806b01b41e5401d803a03d402f8229044a08b200ec01d01ee25dc02c89c5006a0ff451e81770f2e28cc06c95e52dde267206cc035003a03d402f8637045208943148701083214d201ac97701ea017c1148225045600d202cc97701ea017c114822504560fec01ad5c301fa031c76c8ec8803b016401a801c80b300744c680591465007607a805f04520894007801d06b60364a6840fd92ee03d402f82292b86031c75340f781fa03dc5e08171194a081c9878171194a03dc5e08207022e2d840b88ca5023606048de8f3c822f03dc5e08171194a001c34c8c8081ef03f40b88ca50e8603dc0b88ca51c1e13b42ca80f500be05fc5b0818715ee031c03681172bd2325a08bc0dd022e5c5207bc0f500be05fc5b0818715ee031c0b98cad193e46f42ed83f901ed061e0b8898d194905fe0b892cf194905ce7e9800707fa32020b8c0fd00b200c45e0945d2d9232b207ec007190103c62dd958a8147449c87b82b12315026610480f500be059c1ac8424811352841d04023800e31fa00cc0f500be006420d81d8803f0d3c02f401981ea0cf402f4011803205c4287863d0022008c044822e8033006404c801f068d0266a99809880330264051801f01e200644be80fd02e625c200cc09902e602644f9801f02fe290c27e80a300da17ec0c480110032026c0b882190a1a37f20bfc0f1003e17ec0c48011003202644f9809b014603f40b982192e462742078c01f01e2264404c89f314da028c2fd81890022006404d81d52e4503c60bf85d50132028c00f86390c7a189c7c7840d09da03c4c6680db07ca51dc48192172fd6001c0c3417f82fe02640b8842d085e21eca8c8aa482ff001c0bf41d582e608620bfc17f0132007c0c3c173139905fe0518099003e03f47ac8a5681fb16441f897f92d1a259c3fa870309c603c427680db21321812051c01f0312028a04cc01f03120264051c0071345026600f80a30132001c0b68a228147001c4be4099803200440c480fd0132007c0038a5313de01ac05140fd803e06240b88011003203f4034809b0b461adc0eb84ed0a220d1c2138b3681fb007c0038a53030e028e07e8347084e00c405189cc81fb007c0c48171085a004401183972e7205fc52184ff0a1637ba00fc0f50022007c01180191b6a0f1c31a862701ea062410581d50e022ac4008801902e2554404d83a704160f1c07a801102e2554407e83fb003e036431781f90ae6160c1f383531a09075607a8011003e036402f862703a9082e07a8011003e036402f86270736082c0eac1d506a6096a105c39b078e03d4008801f01b2017c0c4842d0c6a008c3138701241a0f342f481b902fe084c1f38353048e05c42fa842d086214e4011801f039a3eaca4987d7326e082a1f3c0f500be0044313824b18010e6e07a8011003e008c00c8db484b7091c12d841b05cd075607a805f0022189c12588a8831307540c480110c72008c1be843d255e06f41d7966b073507560c4902703aa083607a83e083ab001c10681d50312169c0b88a5716220d1c01892df139908360038a2283ab062496c842d241a0d1c0ea8007139a292c1f5983d02e107560c492d903a906260c4820103fe07520c4c3f507ce083407a805f031203bc1ff8b3913090ffe216920d00c50fd61f380f500be062400886350c4e092c1e3870104b6106c19e43e787ce085a12dc05f05e6096c81d43ebaa56296a1f3c18907990f5e2d388e685e328bc178805e879b05c42168431320506262d381710022007c06c80f503120f3410081d580620d1a0c4c011003e036407a85a702e22c441a380310022007c06c80f50b4e05c458883470c7218f431383d32d960e840ea818909c6036c276800720aa27321e9c4032cda40aa1e6d5e9042d0f1e0b8850d0e3a138a1e2c4bb23e90bce17995e100bd0f063de98f8876714b4bfa405f80be0ecc037405f800e017c0318b4100b200c41e089110a9a37ca1e0c4110bf60ecc3e480ea8767001c5a0805e874f03bc01743a3877255e21b2c3e1084909a613488ae869b001c5284345800e287a156c00713d90aa606684a108d10a2e81d85350bd235d20e4c1c91e750a1e1c7904084fb4c94293975f0ec61aa49f342639292098c5154277856e438a137d3251575098e05994c884b70bf417d80f080bb46c402e909083b33f0c81e82bf1d0101ee06a85e500f503de0ec85d0811303dc04442538d42094a12cd87517260dea0e8c7bb2642500a07ac1d101ea1e2cb64811281eb07441eb80f4849f06541bf424188ce409a08fd743023e04240878e54840742f470f8273209507ce39b912e83bf1a84c0541d7885e10b424541d180b22d0407541bb83761604230892c837747ec27585cb113105ee12d8e1282f30164037411da52a01ba089c06300dd03d637f87e481db00c403740e981da03a4c4b811c81db03a470982591c3d03a671a989720d5028e2c8818b300e564203fcfb107063eca02cc0630b32))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6a224c2ab1cb9111e1558c7288870aac6e6443f855649ba21ec2ab25090fee1558e1c87e70aacb8443e18556578a1ecc2ab27cd0f3615586d6870f0aaca5c437985565c3a1b0c2ab2e3d0d7e1e6805e86a30aacb71434f855659e217ac2ab2cf50bbe155909c85d70aac2aa42e9855656e2173c2ab29990b961559228817b0aac05e42df8556489216ec6ef00bd0b6e174805e85b30b7402f423d847a017a125c2ab04950b5e16c805e85a30b9402f42cf859e017a166c2db00bd0b2e16f805e81af035c02f42b785a2017a153c2cd00bd0a96165805e85470a9402f42998546017a131c2a700bd09161558244848f0aac123424386c2017a120c35100bd08fe37c805e84070bd402f41f985de017a0fbc23f00bd0786175805e83a30aac380418d85560f620c3c35f00bd032e065805e81a3034402f417fa2be017a0bec6ff00bd05de2f78797031a4dc44f541679c1e046c3c598fb2419035606a805e823b001c66b40bb8e1e03d402f80d919fa0f843dc80bb17da0fcc9ef82990482218c1578bb281771c3c07a80d907c202ec5c3917d077203da06cc70f01b25b2467f40d98e1e04741f280f703a20fec5f640bb806201bc018936f0e1d02d6c1b8024813710443d64059826a4fea00cce9f12623bba002c00301ea3bf2001c0ef000a006407780f500be059c001801d013601fc05d81808007001400180ef01ea017c06c80591a6e34d47d880b512924fc460040b581de34d469b80f500be059c16280b518ae3cc4c6187dd0fb25c7451540d981ea017c99d8379181a300202cc00501de03d402f816701b23fac1c483871ffa3cdc3ee805881b303d402f8167000a000c07782b9312a03bc07a805f00b21f6c3f080b51802345468995ca816b03bc02c87db01ea017c1629167250634e4938405981ea098c02f401981ea017cadc95df17f627e2002c0b500b2001407a805f02ce006407040b580b203bc07a805f02ce026e1bd876b269a072202cc00501ea091412197b701b100161ac80f52bbe03bc02f8167181a001402281c906fe01fa002c0f500060b140028c0d18ae577c00780ef00be059c5a98025016a0de404d8058817703d402f8167069e37ca02cc0f500b1026e3ed87dd098215b43fc8fbb2b6d000e04d80ef001e000c02283fb01ea577c02f81672b0a01fa04dc0ef013605dc17d817d017505de04d80ef082a561407a805f01b2059c0bb87dd01c105de04d80ef082a561407a805f05ce036607a805f02ce48a47ea80d92b725e5c2ac8d5f02ee06e415b817515a5026e07a805f02ce078491495b9048a090cbcb95e317f61564312800d03720df404d82d7030e05fc6ef838b055e347a0f0c0ef03ee03d402f894901ea0fec0f041f781de080a0bec0ef001e1054abf81f7074e07e42de85cb009a15cc0cb817d0fba133221bd1a3210e0aec8964435a0423ed415d8fee87571b54188401180220eaa03dc01100f506ee00881ba819f004406740038022000a054c011015110c600888a684ff004413f442f80222262216c01108a9109e00885528833004437e441780224e52208c01126f910360088c5a877700441dd42238022088a205c0112b29101e0088fc887ff004485a43f580223f121f8c01126590fae008948687d300441f443e78022102a1efc01127910f3600896de87970044a7943c780225b321e0c0112d2d0ede00894d4874f004424a43a180221aba1cdc0110c0d0e5e00892ba87270044954436780224da21b2c01112590d2e00886ec8623004431f402580220092104c8512fbe0ad418840999c8a1cc4723401d8696007410483592d92053c212401d80c6082481380110696082404c801d01ea28742a3836500331f7400c43658d4e4ea21a7c0f50a990d2e1ac820901ea0d920e2c56b0af207120cec011026a034c0ce4347899a04f42624345826a26ca19ed08910be44ba176c0f51a31080e07a820282fb05f40c0804d1f750a1e17982fd207506ce1db81b284f332c465a8cbf09e2333a0e4c1c904f20e344bc4279a02a0e4c7d9407f84f2624c03f42799e723cec1c08f30839307247a342759d1e0382133d7dd30962c0a12dc20d07b908be13682791c0908b61168d551b420e246c3422d845a35446b0422d87020e3c6c8422ba02e0a1c7e142199afe4514696420b9ada360c1578d22840f194c01d827508d655f4c5a42039802017a0f8c2db050259c20bdc20318de099c0bd41d78022422c38086370d92115204dc1d71a3e026c2a08d4c83af0ac415b906481b303d406c41d583aa075c1c183671ec5075e6b28ea283ab347415882b707063ad20c4cc0b030e0e0c0bf417782ee06248ac838b231106260bb8391070645ba0c3d11b1d9a0abc875417f9a3a3daa0bbcfa51f0a0e147c641738a36446c15c8ecc82e3146c7ad838303e103661a98bfa8137436c7554059846e017a007c007003a008452a8a1f001e4b7c4e5400f8062003a010c007003a287c0078031139606440108a4902ea016452c929507ca479a02cc589006256ac4e540359fd23f0c1598e8080430164112822b0f16038200bcfc320160e24820400f800e01bc00e8a4d143e046c00789cb002e178c1f9947910c64a841e0951d1491005e00e89cb143e4b7c52a400f803a287c010800f01b208040be811b044a003c1158017040a08044bd89a112ba) (q (ReplayFast.packedGroup 6 0x7fc011803116be2c0460842c981b6087a054c0072a6631fc01880630202085c011902680c702a403180070046003c1b4836f18fe00c45db8331169a0cdc64282c92b550dbe1b4852f00c50da6a998331000e02a463f803109b62eda054c063015229841b780f500460da4254802e86d303d40118469005d0b562ab8c6d1b2d02a603180232771018ea998063157a00c457a406380c654cc57a406381522be40038aed0046003c5a680628153001c576982f00de001c576806317fa02a457d419183220b52192c6230649026e007809a84cb09943ba435f892603d219dc43f0a1901861138060836b08a40da4321915207e2188d4d103c10b7e15887a685ab0b542d7873e85ab17bc3cb88d52e09080e81d820285872ff458342b79ada35dc1588db282ef0bc423580fc82df05bc0bb42b5a3b211aa153cd591b660aec6bb42a39ada36cc15a8d58849f392471682bb1c15075622882b680c302bc030802483a70b0c0c4c7df0fba074c77f847300460b9c16f8189017a13320e9c24f0dba074c239802305ce199416f81d4849f0e1c0058c6303a611cc173802305460af412742a385de008a127cecf0706399a124ceb305623bca108ce81207a0af47ff41d388e6074c10842439a2e35cc6ce41078ad6041a0e9c7dd058506d633a83aa836300c458141998236144a0c3c3690005055e0ab838f0702364a0abcd63070a354a0a7cda30712355a08cc07f0232074c07a83dd30ea003c011839b0675046607a83dd0f121f7c2d3807f001e046416b82a72e420d8c124814f07ae0024005800d0af259bc0e6839b080659b40ab8320823303d43b9807f07ba1e2c12798750046090c0c38583036a06c40cc83af181e59bc08c424f804613e400391db1839090e07a811b003e085a0c3d87501ea0f7400780230736100cb3682432e8203d400783dd0736100c3c487df0f16169c03f877d1736061c1d7857b08220eecb9482a30641090e6c68d9b070235720c3c0f507ba1e2c5cd807f2cde1df4007839b2cda100c3c487df0f06169c0ab832105460c446e3867882af19d41c98dc70da5053eb9083630385031609f813303f101fe0c3824300fe055c062407f800e1dcc011811b01ea01fc17f8b6b1276331c3c58cd113060f947e9814e80ff093c12180eb00fe061c2869039207a1ce408b8ffe849f548401142438486143400780f5082e0f72062c07f030e143407a824f05ae19940628de306be0b54710807686bf003c07a83dd0f161f7c3be83bb075d03161af8023018a3d221afc1810f160f72127c1870666008a03fc18701ea01fc0ab922707ba008c6f9831e82af489c127931680ff01fc0c3802306be141c3c5815686bf008c0de81ab0d75055e0ab83338852405a0abc23d035606140ab91ee80ff1adc07a807f03025a6490683dc80ff061c011807f050a0ccc062c0c5202d0cce79c8df51e750c7e00389c71e91094e69f8d3d0706349a128c72f2395061e20680f50236085c0c382150122003c129850707361e2c3ef87d90726100cb36807705460ccc128877d29e1094607a811b042e061c10a80910b4e14342c181950f5e09440e681f9016e0c7a199c50d030e37146e382a30122169c19986d3032a0d7c12881f88667371c369833309460c843d187ce86bf0ccc142832084a3061c00782d104a20d7a206c0f50236085c0c38507001e103228ac76f0f8d144e0db821a849b21b4b13422f8d76008a08cc24d045e0462116d7d50459144607a85410537001c14d44b7896e499a284c76b30c90ceeb3684032009099e13385110a1210c419d8b048a2302ec28484308a1b05f4283c0f507b913e608d8b9d073a307a218c431197e13e458144318a0213d457f4279800e09e21f6c353031a0b2a1cec3ed073a008a20fc68b0e890cde1ae85a30d6214b420f869b0de21ba421840238a0e046c19b80228a0f001c19b85070a1a5174642450d866e141c003850d252a0f941ea931918f9143619b83dc8a0f00c428343f58e360fd219bc33701e9141e283833701ea141e0038bb689df1b540f744e38cc207420fec1fd29c9135e0c6801e87f700041fd913687f3192c93443a386ea3edc75443258c56127c1db42ab8d661d720d6c0070062334208ececf1cce0e2c77b40eb835a03ac5a08b8e81d71fbc03bc0f700de00c4075811d00ee01bc03180f507460aac1928d03171e007458f8849254224142cb960119cd0c961d185d701ea53045fe8855171a5d4c00e8b1c855701dc037811d284e018a08ec06f02ca5504037803101d7558c5fa4077855603ac00382ab19aa047401880768557001c640811d00de00c45e7940307f2218c9508e732a3a3322152c325064e1184152405985560162269c2ab1a310a2e155925883af0aac0eb427d85560a2a03dc2ab04f9017e03d805e84df0aac13740cf819e017a07ac0f500bd1086155842089430aac845449985564fea24bc2ab2b8512561559676858b0aac16243398672017a249c2ab2bbd122615594c88833106402f44858d2e017a0b4c16900bd1206abb805e88ff0aac6eb447d9b3e017a23bc2ab1ae911d615595d883c70aac0f1447385564d9a235c2ab2a99104e155841288d30aac6ca446785563032231c2ab2675118615595ca88b30aac9aa41218556048222bc2ab2ee911568f2805e86570aac19544518556) (ReplayFast.packedGroup 6 0x3f5a0aec5cd08c1018ea99815d04820adc03186230de606cc25298d48367018c15b81b302ba0d6c3798357048a0bcc17b86a511690ade0318665265d091600381e080cb019466c41b3aa6605741ae835b1b0902b68d6919f219224c472640339dca579c84882fb05ee00cc3238f2923c24322031c06302ba45f2031c35706b60904002800f03660fd412280ad02ba0d74a9982b700ba06cc905806301da085a15bc35706b60904002815d2a66003c0d983f5048a02b41ae80ed11bd03e610b80f884ff086c07c40ad86b60d5c13f82290d9e1d4c05682b684ff1d4c056827f06b60d5c37582b7800a06cc20883ae84ff05741ae8241092e0894af3426185ca13220f8c21703c300c460f41d7a2e20e2c7d3417982f22c220aec24106b60632008c01101be08ca08fc1ab0f5d00462f080110236047c07e81559c420c4c7e9411f8b3e1e6c3d796d50cca047c907859f0c160044007879b023617dc20381550d421adc216836711620bc48ec95e90956173c0f4815d03990556b6a8665001e0044044811b09ba0f84242862d116210b208fc01101125b540aa86570ac5022608d81f08023167ca2683c50236075c00881e1001e0f041898e208023167c2f0879b2daa003c3d780110f7a1f0c3e283cb09b9004600785e10782167c3cd87af0c160044502953329f616c418e8089023e00da044c5e1001e167c3cd87af25665b54a7d86c907e20f04200860b011217dca50827f096e1df44ae815d063a1c0c08f859f12ba1e6c3d786870bc2182c27686dd140a046c4c0856515f22bc457785d905c1094e8958e2d225e24c48564089a4c2167c007853b0f3602220ebc59f0f365284b6a800f2a660e6c0eb4011801e00420f8c5e32dfd06e636a86c901f906d60038a54832700c45fe80aa82f3558c011410782ce2602008c59f0021033e29b80cf0372013c0da8107051a04d48378260820f06d402381790272041c08d92230435041e0da82cd1fa2064c08382e722d9064e0da8fd1227e033c29b804f245a36ac68588d91b6211bc5ba417982f214dc027922d0b8616dc26281c5036a14dc29e813d2ef206d4166804702f2033c0e2853707ae482c0c941b5809e14dc91681790b8616dc26641798a6e013c91685c30b6e05e43aa84c702f21d4c2bb85750b861d543a586610a6e013c91682250a7616dc0f88685084d05e60bc81b51b3105e60bc80cf0a6e013c9168253056e0b640d18d3108de0ef465942d98c1a041c067853707ad0ade0da860d1a15094e30681b51a1605e40da8db10c1a041c16c80cf0a6e013c91685c30b6e0a3c7e883e307ae131c0d181451a4d05e616c85770ad605e41739204819f36f406781b585b215dc2b583f321621eb2067d7d50b8616dc29b804f245a13341668fd10aee15ac06782e70f59033e06783ed2485033e29b804f245a36644348d8b0cca07c46b3408580161142027c04f24760212027c04f0f92021429b86670a7615dc3c89276809f021402785370b8614ec29e85790b6e033c08d80231dfe03d4168850d1f96132c241837d030a481c10d825282ff19ac16f40cf8a6e0214333853b02fe0ec406781b50f21033e04285372c0e199c29d82e7019d06d62e28480819f0b9435a86a3051e033c98981b507f9033e6b682b70982033a0bfc56b02fe0ffc91f8085044a14ec16e83a1247505fe04285770ad60b6c1ff8085096a17140bf80f5079e15dc6d98dad0e7650dc0f543ff9dfe02121e7c085079e35dc29b85750ad61ffc6d943cf810a15dc1e7927705c90f3e36e8d77010a15dc2b582cd05b74cdc3d64243850a0bd210ccff70212014c66d88868307090c10c81831a220e446904219848634cc1c88dca83071b7415e82431a5a0e446c04085844a14dc29e85750ad60b6c290851d010a0ffc0238c6d08e6124c1ec865b09221174c988097004a060c0598d6d043206e410d83ce84333724158821887ff02142e185750b6e15ac266837905d20104c1243fd820e36cc6bb88d91b6e1cbc07540cf9a360abc6bb4085a42a170c2db8085099a05f429b853b3006033c16d851d0a6e35146a485111a4d033e2e185b7010a1334112853b083203d416d851d0a4215d42b580cf0a261a7c24840cf85b6148407a851d042e170c2db8085099a14ec286817d0a6e600c003803119a231fc5008cc6810b089429e8579019e0ff40429167240d0ff616880f505b61474290821b1a810b6e2e185750b6e15ac26284c7091a122c1a782da87af06e40038b68879f06346a043ab9ed20acc7a9438981ea00bc30695e687073e6400242c5858a49c21b7c7370e6246ba0c9c1932e2d0dae1b584f109f632521b5cc8b09ea321a1b4c3cd0b9d0b5645b8f2483ff0f3c72941798cc2012c1234005aa660012054c2d51af500160bc800501520d6c07a80231af505e60118005015203d40bc82e906d60b520bcc0050152008c1ad80fd0152001407a802305a90016054835b0009018e01e80450379001605481ff00c6003c0bc83ff000905e6054982f02f109f6005984c83ff02a4011841d004602a413e820303fe0ff40bc427d815203d401186cf05da439a0bcc1790151084e059849883ff0d6c13e80f480c702a40ff80630202008c1099712866f1974260850884fb02cc228827c83ff07fc054802315e507fe0ff80a906d6008c2d641ff8152))) (q (ReplayFast.packedGroup 6 0x1ddc39b8f19229204ac26f8531012e069a082d2c10182047412b81ab00460abc07a850d02aa053c394807f02ae04ec39c873d2392041419f888f32023cbc0958178820b143407a811b0202041481e8f2f09be14c404b821a82771ca4157850d01ea029c011811b239a1b04630873b2c46133c8e38101020a40e4796819909be3e8c298895f090604ea0abc3b50045053e0aa82af0a1a029c96080c1023a095c0d5802302e247340ab82a10c2e0ed41a0814f112505c615792c10182047412b802318c2055e267888f24710556157850d014e0a0c0d590cd219e1ce43219298829f247c134411d8006449c87b82af0a1a07e48c581ab230e1ce408e923b101a460a08ed18b0c861ce412b828302fe42f2061c0030dc631546f540bd800604748a782771d8d023e01880ba8007000c0aa407f80fe473c8e6872f2295000e0c6808f06a6000a047c18d011e02f412d80c304fa0752061c08f00461f843ee817108c2118c0a740bd8fb6096a047c0bd032e074c011808f30ea055a05ec197003a003c01180bd04b6000c6f985b501861ea40c086ad0d42060c1db4197832e0bb431183d9061602f405983cd003a096c0018df327ca1f7c14a82972c0e0b0a0cbc42304b5065605e8eff110613340598350832703d430d87a883133f4c025415581ea0554025407fb11a453c395873922a1012e076803f803a008c08d8215007e060418f403f832600fc025942704d601fcbfb403f8236007410a8023007e509c0c481c8807f046c00e82151f86095c2cc853f004600fc817920d04d624fa025c11b003a0854775804b02b6402c0ca838700fd06560119041070a405a0c9c11b003a085412d8599003a008c3c585e7241a568491d8016830b00440a941598d9e074208fc11b00b9046608e9136811f00741fb825a8107105426b403f8a9e152cad08016803b023cc3a803f003a169c00781190f2a0f1c0ac943e807f00fc047808304b6000c08c878b023d00fe24d819304b6023c3ec8119007e08cc076403f8106046c2d3803f1cee023cb90811929ca046c6c7800703e10466047818d023100fe047808300460d8c0ca825b02321aec0cb85f9011e1e2c2d3800f007e61e40c283ad02b206720cac0830046064c0d8832b05dd064e041800282bf3bcc39c8eee8277470c39c91c0823f008c08d80070062334c7a08cc6818716f44d3408f8106169c01191dd0f524a743cc808f27fe09d2047c023038606ac1bd87f88107169c011813b01061ea494e81c305223ea2041c25b0276030c0af818d00fe143404780830326169c00787df07261f643c4878306f650fc01281cb094e098c36d822f0776047a0afc15f0276008ca788197032a01fc1bf81d30d75057e061818d022d030e09d80c3083617c46f140c3803a03d409d85a70046074c12d87dd0fb203bc0af9317037a5b6c0ab857d011e5c9406141b781de096a0cec325072504ee09d8353036e067409d826b022d06de09d802323ba1ea43cc828f04e9067609d85a70f161f7c3ee87d9033a090409d87df0f16169c3ec819d0fba064c0078393093e1334b4c804d26f261e4b62413b8326003c09d85770af6096c0e281f50f461e2c1c9829d009606da0fac25b02761e640c9800f03e9071612d813b0f32064c007808f038a07d63d486ad044507162bd8577001e1e2c1c981b7830a0564192413b8276096a0c4c26b00fd04ee9bc85a70f565a643048193001e48343ef83930fba1f640c495b722ce01141f48159036e47bc07781c5027653120e2d639064906de04881b72796127c0fa84c48313169c3d587dd0fbe4de4b4c86090236062404897e083134de42d387ab2d3248343ee87df0c12046c0c480ef031a04640fe97e08313456c3ee87df0b4e47bc0e294e50afa01fc0c483210efa0b3216ec4d305fa080a16dcb6f17a2334496a8cd885b32e5c61292d5183d0b3605e836883e70b3439d81f2859b468439c912c8587112426242bd909e48b215cc36b01ed0ad62e685c10b8e09262de8460845b01041bc41eba82e24a20ebc0630eb9033e06782b4831f063c6fb926c8007000c12d40e781ce5a3a0e0c03116d5057e0af81c0815702ac0114171845a008a055c0ab073a05e20abc171181d053e0ab814f1b1106768ad800f0596122409c819c81ef001407b411d865248dc0eb82491dca008c0e98ef7023a092c31298631d9e0e1476b41d786520af415791b12226008c0e991d303d6012cc2981d683d70af48d8832903a6474c01182af2226092c312986322e20e148c5411d8046012cc29811c81bb33440f585010062069415c81ed01ba5a4a15cccd10bae0ae465c89191206485c01893df03490ae666881eb0a0200c40d285d729025a3c1714173800e10c20b8c17105720aec76a838102e50ade233837e84cf074c23982f0848b17cc6bc42418b96056492d84cc83bf001c60f41b180c60f8a0c9c5a703bd06460bc8023036236120bcc179160e06c496f8abe82f3041c008929516060f941ea8981036205d47388abe820f06c455f81071606175c0c88981161205e44bd81932d1e0b1c5838703169a099a0c8c107160616242e9836c820f2c240d88abf0586041c0d88abf1612513457f819115fa4e9c2b48b048323513457f81b1157e2c242c58453032106c60d88241161106c600881b084831fbc07641b39262) (q (ReplayFast.packedGroup 6 0x5e2000c00302fa17a49ed80010112000caf3817f1b7a11d493886bb02c215920bec003011200043df98d52bce1f5c95e846706f902ae001901c80030224000817d0156054a0bec003000a055c6c281791af50006001818102fa1f5c05586f5030a02242f495e71af605fc089853723b20164000417d80060224af38003090e060c0c080ab011212ec0be80b7098212ec0c285e90226632c9ae8fbb008a0ae42b7843d09c905f6001817c8307000c0448d7b2bce060437a8185015617a40768dc11b7a05e412c883f0589060600198d5011105fe0018dc082fb35ec04440ab81120c1c05541798006000409a95e682e3000caf34061aafe089c03083a682d70b1c6124163800646ca0afc0032209056e0018d8481ab000c6a0408982fa03542fd808900dd0356001833901a9055e003803118fd0356001817d05e6035407a80ed042e0f4a0aac0030fc608fa086d0c9021a09920a8c00304ae3fdc0b188851c9a204c14182910961053e0018e4c8277000c89b412b8006011c18a80fc8253068c0394127989e091a039d65910fa209c362805500f201cc27984ff1095047602482ea8237135440d410588da620cc3840ef800646c2070c0030f6d031600190e68187000c13840bd800636b205bc003234d02ae0018d7a814f000c8d640a38006407a041c0030aad01fe00190268097334458384fd197100f6001805d00c600f2020c00331a900fe0018434807b000c07e80b30912119c1c1803986fa18cc0f7402b80060172014c00308f5008e0018000803b000c08c4017893e0d1a001c017000603d40c484010095005e00180f5007d000e001818c802b051411b4003802e0054001820d01de061c00e80bd041634940a3815106321f6c25b8379016e00340e6954701d9007610680170bd2061c00e80c30fba1304070401d841a03bc0018038802f005c0db812b002f000c00b802304b6007407a8237006a1f741b0901720820e447a4401d84b6005c74080031fd2029c00a8e0300460634286903d003a3c1c08180291ffe0b5c1b988a2805308640ed80aa803b1f2400b8e81003a005470182d71ffe043c286903d0052000c7f480a724990076286903d002a380c0018fe9002e3a0403f8fc3003a40fc7fd89290db22c5c18d9792803b1c841808fd6802f007400b80f508ce49ac015801701ea119c935841b01de00f42398192807b008c0618fa90d76130c19b402b81ea000c011823718da583200bc0030236086c00b802b05a200e663682368057583401140178236086c00a8023136e060493684890a7e0b2c16897471f86005c49f854f205d005601180c50056010400a8083003a49b41994015808200ac01180150266583200ac0150056031405140158046010435d8fa9020a14340158003007243dc840918b0d820dfc12d80150fb2047412b801d282500e6082850d0082008c01c909f071a3e9a01cc0c5024e0f740208f5b00560414165906b0006416c0118fa90d7600f43e487df0fb237e425790970072192c1fc89251252133c4608ff708763c2c232801d29b5049e02080231f5200ac08282cb00060e347be8f6f04da1b0412d87d9023b193401180410d763ea4082802b0f921f7c6fc84af0dce3e840f54105818a0632051c5f91ade0912020c02b00060b449608c6d014600ac1688c6d258211cc08281ab0006008c1c88127023a0104158910e823b00ac63692c105a211cc06280231efa04741774127804600ac1688c6d258211cc0828391070a03147d39171023b09ac0ad992d27c90106011802b05a231b49608473020a0e441c283d90c4618840628003001e0ac439c8f6f21de09ac0ad992d2f5e61641ef8076805700ac0018eb31dae049c960804103563b1c08e8eef0a1a3bcc0af81291d3e0a0cb8387a88253190c360827b0cd662c447e8268824f00ac76b80231d2a0e341c08e671d9e056c9f18e80818b00ac001802301ea031476b81271d2a0e3c1c683811dee399c9138b0c824f031407a92c100820472062c0f508d20312082c003222a474c1589152818b031400180f50186106c11b40c58986130406280e180463ea40c780e0818b1f7410640c380061b8c06187d280ff000c03f40838266066203fc31902a900ae04180f5005601fc01180c50d76066419940c5810603d4015811b020a031403f8023244e5832062c08301ea00ac03f80231f520664115408380fe000c06082090056008c041833b02763ea415981991f85020e060807f00060824011820d0fba1a9c7d4402b80561434093807f0006031481e402b805601fc0608003001e0c641048129052619543a980832cd60c9c3648675128a5ee40b5402b829e01fc060800300560c64159813f1f8500ae0a7812700fe0304001850d03f2115484f91cd025247243238f2f0056474418190cf04be6404126402b805649f20aac50d03f1053e093807f0182000c889850d063204fc01a413b8006416c0119115071e43da093c07f0006030436e83210412007a03fc04100fe5c1c0d587a880ff03049608041023a14340d58003050601fc887911321c642a439c87b51e263fa409380f50257046c082c01d043501fe96080c10506095c020811d0a1a06ac082807f229642cc8a7866b0d82190c23c411d86f202f203fc72905064b0408290b30356452c3358257023603d4286914f00fe) (ReplayFast.packedGroup 6 0x2fe44818907242e4dfca4e80db024a306401a80630a4e5c4406440358002306c0928c19014207845cb81df17f2241c9bf89052542175c0708ad10316032401a963f02da302201ac00100d202840f08b9703be2fe44819217293a036c48292a10342085406081470292007c01a89a5183900d600082150b321794137803503b212cc9068350819300042c885d716f603240d48433183a05944f84125800202840f08b9703be175c0708ad10a42000405081e10342085405540e1831613dcac181dc8143028407087ef025d0286000800702762b4409281a101c2056c60c84450142164c0a88c1b08a6059c687816f1839054600080070276056c0a881250342028456884450a1639420a8c00118322b4427f815082b71474a4b41258002001c0928151aa663082092c001000e2cec0a88001000e525c61186130002038400382010249054600080071676000407080070a16306c38485e10fde161c0b58b968277310400080e1000e308c2f085250c220814092cbfd172d0386000800700223092053c75106b501ee0ea818f08da0b12009c00103590036000817c800b018c1988005001a54cc1a9832701da01ea006c6b3000a018c0aa80a704c6191c031813b0e5203f43ad830f062a00cc1d2802e800b018c00787290026056ca9980050eb61d8c388800d05e205a40fb84110c1204ec077815f01c20544092802e82d3004c031815b000a1d6c394800d02d21ea2006c2cf061e0c5409d80a7008e00cc3da802e800b001435993ff30fa003418e415b802608fa03dc00102b5004e2348eff00260ba412b86b30e520b340a783c3014d004e0318013003a138403d8492821f04ec087804686b70b340a7846d016d038600080e0869f00041a74359827201fa13cc00104f10d5e1638073055d06de1cf8399036d0d4e0aa801a86a35df40ac41f38c466302021c043103d006e09d801b04c500060c2800083c71e3c0f14003800607ca16ec00305b90d3e001946081f7000c07d40ad800602b21a3c00307550a9e00182a6838f000c0e3434380060d0a129c00304a506e600181b884ff000c13f40f9800603e204ec0030139073e00181ce8547000c15143418006234a19fc003117d0cf6001836e80af000c02b425580060952127c003049d0cee00188b88673000c4594177800605da19bc00308ed0cce00183da8657000c21b4327800611f2143c003050d0c96001833c8133000c04c405b8006016a191c00308550c86001886a863f000c6cb4169800605a218ec0030ac90c6e0018a1285e3000c1784319800662ea189c00320c1080e001820285ab000c16a43118006356a185c0032bf10c06001831085e7000c74d42ef8006411a176c0031dbd0b9e00190c485c3000c85f42df80063b6a16bc0031e3d0b460019174859b000c8cf42cb8006390a163c00321f10b16001912a8587000c80d42b98006466a157c00321810a860019198853b000c3f5429780061fa214ac0031e410a46001919c850b000c8d24283800644ca13ec0031c9509ee00191aa84ef000c771427580063c9a138c003232909b6001917a84d7000c81142698006431a132c0031ea5098e001909084bf000c846425b8006414a12cc0031d1509360019084848b000c841424180060bca11bc0031c1508ce001907881fb000c07e422f80063982115c0031ed1089e0018f928447000c79e421d800636ba10cc0031df508360018dec8417000c7ca42098006342a103c0031a8507fe0018d0c83fb000c72041f9800644ba0fac00322f107c6001902483d7000c85641d5800644b20e9c003218507360018dd8838b000c84341c380063e5a0dec0031e1d06de00190b68357000c7e641a7800642e20cec0031c3106660018fee832f000c6fd4193800645da0c7c0031c5906360018f228313000c784418780063c720c1c0031ca5060600190fa82ff000c852412180063a9a08cc0032205044e00190f081eb000c71240a980063792042c0031e3501760018e3c808f000c772403380064322017c0031e51006e15d80ee8027000c05440018026000400d800301ea5ff4077401b8006000407a80130aae04642708425026600ba009c013000203d400d802906a60d7a00dc0030026000407a82fd0036018c1a982f905ca03bc01791b3069e46b410e872b100a01da00dc35909c1004e001800101ea635402e80b300b200ba000c003006603d4017800125061144009800b00360de4873835306b2409cafa85648003000c0198dbd1b8200bc07a80a9071204d424c860d0986000405891d90d9a037c3b48515257900ce04280470066000c07a802f1b8236f41c481350932183426084bb098602c4848919f016e1b348be8207235a1d4c22c40338006011c04280f50d9e4a0c17e806309c611648d680332365011e00180f5008e4a0c22890e700160de2086c003226e317c77240478006044c07a8d971af63edc02384bb084a048401791371e5246b48d382830219044e001808501ea110c0898d971af63edc0238425050a05fa089c00301ea4a0c873834f005d043600184050219021600185e901ea044c210847f010a02a20bfc1210645044e00183290df61bd407a83fb00061bec04496c904520f9c089417d806232d201ac215006905e600181fe82c3127439140898006000404498d52bce35ec37a813923e2)))) (q (q (ReplayFast.packedGroup 6 0x5440a2803500961484006868b1946028a04cd66f024901260548305073e07f2013c14f004e0124023402781320304081802700060bec0174027804e012401440e98d7a095c88584d10a621adc0eb40c9821604440c140498192000c04c84b50092009c90580c106820ce408582eb05a903260018063004625740f1922c8133000c03180270006012c04c8049027a04e401180eb019219642578408819303bc18982fd06721cdc19d40a785fa01ca04ec02312ba26fc916409980060134025802701de000c14380730e5a0b4c03dc14503b101ce13b82bf04bd01361aa82e4804f01cc03d804d004e006c260865f00060a2c0e884b30882113404c835501390266001825504fa091c14780990095027600682e503e60c2c238809c80f7009c00d8441001a130406084b30cbe1134026807b00ee13fc125830a80f7130406084b30646009c22080c90022057a039c04d1dfe0222026c65f003612cc05340278036130432f807b245a113c013804d096612f42568073014f0564a4b802280e70034001830b011209542388457051602740f980fb1946071c12b80a701d201cc0d18347045d03a60bf82b305e501ce03981210456044406083710ca204643d2899f0045029e132825b02520bba03dc4b3003612f400e405786aa000a00ec59d0045006e0318003803a000c26080570046167c4cf801a80af006c00180a70766003200dc003003a030400d8057015e11ac0aa8023003603a403d81ec81d3030419a80ba8037000c25d801c8007000c07a801d0036042412180f7001a03a428f851d004503d607484b50039000e00e801b0212090c0748003018212d407a4109803a03a425a80030182006c30d801d01ea094a074c003018203bc00e8057015e042423582eb02ee093c024812b022a0b14141840f061a22f4074886103d504260848465003a000c0608057015e03bc0ea8e51065a0ac4244818104160c54142830d03a60154bc3887d104e1a4c0c94109803a000c0608057015e0034084846b0655042600181090182007402b80af022a11ac12741098182015c00e811d00f5000e077801d02120524025817d0006186c07e81b905b90526084801d004a0d6c1a9800d024a551417a41098a4e077a00ec1090039043e2f1802282130c7c08781490212077c087410983c2043c084814b062a1d820a4c149029507dec54802283c3043c0a4814b0ea2077e2928022829302e4228410f8182043c0a441cd8bd20f3414e4149818e0732084c4b30ea2077a07ac101024a042425d80ef049e0ac407a4109820204940f08023021202bc25d895d01de003415d846b029104260f0802302120b5c0c6846f03db257400641e1824a077e28f83330019077625a80ac831f312c0cb40f7831e03dc0fc40f589c203d20ebc20f05d906460c6846f05ad04b6096807e82fb05f439d872d050505f612881d48293093c192846f049902d61f580b4820f02a40de825d031103de23782c4814f029c19940b5833602d2075d21b0579030606080070022041a060c007032100de02580368177004403b404b80ee00440254087800e0522025c007011e021c02580bb02fa030402895010381030605d80eb2a4203da025c0bb001a163c03b80c1000e518c04340018002012a0abc00102ad037600080dc80cb000403241c180020a6a0dac00105b506c600081c0820f00040834173800205ca0d6c00104fd03e600080f8832300040c841a9800206d20d2c00105c5062e00082fe82fb00041a6416f800207b20b5c001034900de000803682d3000444d416780021b0a0afc001042d056e0008a4c82a300040d8414d800208520a4c0011981051e0008cc682770004668412f8002332a06ac00116dd026e0008c7e810f00045e7404f80022eda01ec00119090096031802509823bfc062402580c6009477f8202804b0094031803d010e013c07e408780c612d43af404f816213ba01ec2e5096a018c155871109a6018c0414025804a3bfc0318154804b0094031801c804b009426084b5097e00f4112866705ca013c043839706ce018c2df85c505561b4c3b486b30135021e38b803d05ca1a7425a84c103ad013e197803d804a130403180fd01660f32012c001098212bc25a8049097e15b409785750a7a14dc02782a70546035411480b3007a06c401291f3010e566a06ac12f01aa013e29b804f2459035626082a702720352097c4c1095e12fc2e78eff00c60c42092c0c3091e003207fc5b90b920a5a064c0110183001c000800d28fa004c018823b0f3610040ab80df10124a34663859907e20dda03ec00101fe1d62006c007030a003490b80c8801b000448188550182003403e85d723be32cc09283491971049600092df18f10326000800d27be01f2060c001000e32d2050c001043500d60038001006a2cec05081e1172e077c15680c107ea1ff40648903242e0494a659294824b000461180a103c2242a064c00123be0ea47768c1d15a2014460c40c18002309405081e1172e077cb448bfd2b564c64611858f183a48342208c18806b000405081df03c22e5ca0683e5006a030439298cc8183000416c4035800202840ef8c1b006a13d461084ed03c22e5c2eb80e115a2018c1648001014207840d0821503be175c110814c806b000405081df03c22e5c2eb8c1b01c22b440d082150316) (q (ReplayFast.packedGroup 6 0x172c031802909da00ac04482fd288e525c13c402b98da172c276804d033d00a60148355005a00ac22d83950d3e1e74172808905fa5a12016d827005211942f4853b0eca1efc1f78783053a000c046813f012641b430685e9053a022415a81c90446081c0f88543103e0b0a015c4ed005200842f4834b002a0f42014c4ed00c65ee4183949702e601da013c13f0005007609980028037000c0a1828d02a1006609b8002802b04d40014013812e000a004c151051a000a000c0010182001c00c801302d604ec00a81a5035206d403295ab2632163c004812e8003001c00c8015034a04ec009816b0202037403280e709b20004be4816e8033054c00ac011000e00640d480150182037400d83f501a9006e0088007002605ac09d85d7043e038406d891502dd00560088007002605ac09d80152a86035200ac01909d205bc00380110276175c0d48015242e240c30184f507ea012a00ac011002900660068007002204ec2eb858f1422240c90b801580264f7c0b5400980a20032001c0030012009c00a8fd1024a04f40a8828101590056001801506060064001801505fa1d3c02086550065006600480270035005600c800305ee005200cc009004e006400dc1dd0249006600480150166009c001804502a2095c1448019059608dc13e805d033a00ec32982fb0152423c1c6848904190066001804502a20a2400a8009004e0be400c826d04d20e7c138401982a20a2417c801904660bbc1cf82448033054412b828905f6006425d80ef0c9a00b4059848900360074847815105f20a240d382e102a20a240db8467016600e200ec0b309123ea415b86ba803700b416b81bd010a08643299659071a59fa00cc0c10166122400c8319054207140e98285052a082c329960b211d0066085818904ea0b5c41781bc802b0024013800304c6010400a827d0522006400d813904d5006e329802d02a2095c14484bb04da09a4142805508da00ac21d4019804e010400c8008802b01041318009004e006c00c8027059600ec32981ff041200540048003003a054412b82890986022402e819d08b21b2c23a820d071a423c024401d8012000c09c81968037098c01380030036049400e8045005a054412b828900f600a41c682a103a6194c02a964724e662ca014c02d00f60e340d18357005a194c23680e2803b0104013801b024a0054004800300520114023805308da0034261801c80a70a5410580af0911011e060810b043a02f410584890162130c0448446808b00241ac800280530a84113802902720b0a014c0450182042c17582d68037010425d8008803312ec0924009804e053c0048ddb003600a4023807300ae09340c4801900f204941858655006603ec23680a500a6040c26a811b106e20ec460882511c610ec21c80750a06193c4fd407980ae002400c8047029e01cc0c48103018201e400140198036011c0a780730012015c0c481030182000c014809900961b74194829f0582222c49b8355003200d204cc0290d9e011c0a780730012015c0c481030182009c126801b024a071422c846d021e07dc00640578132015c01a407b83260b44136882f034d015e02b807b00e6011c0a780030182040c17b82f9037a02141cf8186813301ec03980470036053c01380091bb6000c12b825d0462054417b82fd020e0abc13480a503be02640e9407b808e0acc0a7807b04e6044a03dc047029e01cc0048179020603041598027058e194c6ed8003020a0c2c03cc145327101ce004800305f605c2019c089051500ae46288c710e620a411c83b900f100a60a780270012376c00180ef048200a403982d308da00cc17d80c9005500ce07782410066044420788c111c211b428280a680e700240a78003008e01ec12080c1020600ce17d833e80570cfc0298259048203bc17b82fd05e601cc12e86832cb100a616f82bf0499006e004802b002b009c00187550ea60492004c0470006053c004801500360fcc0138003024a00a40198131032100ce06380c0805300a40a8825700660abc0de82e70c8a0c24bd18269118a19a4490403382a2095c02a8033031a07d4184827b2cb221f4413869306c2070a019c05502a2095c480893110fa0b44413869306c2089a017c2c30366028a014c10102620b5c0c6889f0379006e0a78009004e000c08180c1003604940a280290356040c3b880a28053000c060802701ca049200dc3f3000500662768521083e003200ac009029e009c00180ef00520054092801b0066006407480e5005d03a60a78009004e005400180ef0052049400d803300320b7c07280f48033006416f82af057203d40808770803300bc08081450032028c44f81aa805f054417e82fb005e09dc0c182ed05e61cac02980e8805f0bec060802f020603aa019c027002a04940148009029e000c019800d0a56030417d8047005e040c16b80eb926206f2019c0150052000c0a7802700660b7c07580f58182040c17d82d681d7009c092800301cb05140c74033804e0054014814f000611bc17680e5005f030408182fb0319005601480ef0012000c147815105fa00543ab80470066058c05b84b9025a00ba00ac003051e054401380e500450026001828105ee0544004801500060a0401381250cb6049a04cc46d2b0e046a004c003050219841238009004e0264001828100c6) (ReplayFast.packedGroup 5 0xdc03f810102bd010e08080a080330064060401f803e0302020c13f018100fe0a080c08077022c060403981e60302019c081018100b606580c080570344060402982660302013c00908b1008600484a0801b122c006401d8882003200dc6b10019006604a800c802f168c00640158bae0ea42fe80c100be0032005c6b700190026004800b0bd2005419b8082802b0064005c00b0182002400b80150d9e07bc05c810c802f000c0058213002b000c11680888017002c00e8009018a000c00a800b0282525a00ac01500160534a3e80ec802b005433080170005004e0f28012802b002400a82f1040617a40ca401981fe002410185e91dfe133200ac01d0017002c00480d3002a033400c801b039900660058015001217a407e82671dfe0a7400c80f080370e1c01f401580160334228800b0df603340018413004202247db80170816066c8f8834e8017002410880150015005e0488494802b08b4001400b839e002603180090112005c00a801b043a000c09a800b0036005c2f480cf1dfe03c200bc00b0012009a005c00b0c1a000a009c1e703d20d92005c009002a05c425d80b68013004c005815100121b3c17d82f905ee0bf41148017002a061401485310df61044b7c82290d9e1bec208839324ed00a62f4802d0bf201f40ae85791159004e014800b80060054005813f0155002e0a180028013004c004801305fa012c1aa8033062617a432d8247001600aa019c01b00270bdc00a803305a6004c1aa814302f600d2009c01500660b4c00b8151023e14c400981ac806702cc02c8002805b057c055402982a20a4c0014027802a0d0c00d8240802f17d42f48021093a5ee400b850b0a1e009c17e82f705f20bec275857508be00a490581bb005a00cc77f97e08067008437d8397054900b601080f90df60e5c12483b6805317d42f4800b079a25341248296804f005c00d8088802f12742f480270112005c1aa82e50745005e24e80270012022200ac4ed0052003400a80c109fa13fc27980172a66021c037872518ee484c534402785fa0bec27340178052003400a80c109fe13f403180d8802b018c013802d00660bf400b801506360cf4025401789da009c01985e91dfe132400b84a4806700b4276802700520224019828d0112003477f80c2806702241728345024900b62768027055200b4044828f1fa20982016c5e900570f3414b40278df60084031802909da17a40158397004e04e4091861102c209e2013c02b004e13b45a780630b9200a413c802d0c1a0272016c08905fa511a013c02723e100ae015800300c600a42768135027e00b496c8278805b17d402183748057))) (q (ReplayFast.packedGroup 4 0xf5403780070136037c0008fad00125fdc0b2815b269a0dcc0df8b3d100900262ee800702b61dcc1f889bd100900162d381c1000a003c008800d00020024a13816527224a844828014801b027c2c7801d1732266c4f840038342000c018834e80174f7c02740038342003400b80430006004c01a40038342005c021800d000600dc0c58117079206640cb95b1064201b425a800b005e035c18b8060802f0034001801f002e00d402d814f004601c400d4017808e00040068003003e177401b818b002e08f401582030dba1ee43e8895910ba2ffc0ab4017806e062c023800d0006005c003803902b606840b4859901da0fac200948303f6059c1f88694802f00e401681cb0095004e0358196801b0684022800d005201fa006c00d0b26011c000803703162b9c0ab400d802601fc00c8035002e010401f800d04c2080a006c03306021b3c0138033046a019cb34800d004a0082019c6610929004e03480370316004c019816d02ad00ce01a804700020efcad181ae8027068402280370316001c0ad8039007600cc0098029005a02d2009c007006e062c0ad80490026012c217840100dd012e14c80be8093001c0ad883500dd011e01b818b28fa00dc076818a808b010c03f40378342076c1a7402782aa009a008c077006e004404740378176) (q (ReplayFast.packedGroup 2 0x404d9501009d00060028001000605d451d80050002000c0038c65013500160018007000a002404d947d0896062a004c00323be2414950951d1206485c01880070015001600185db000e00240ba8004801301bc56e8002800b055c04d804f1a7600f2001c003000e00140d8834e800b001c002814700de) (ReplayFast.packedGroup 0 0xc280030002055a001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39946 : (runProg 6 (evenMask 217) (s39946,get4 s39946 0) p39946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h64 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u128 128),(R (R Z7343 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z810,Z4332,Z810,Z810⟩,⟨(R u87 Z1618 87),Z5322,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6775 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3517,(R (R (R Z7452 u64 64) u92 92) u128 128),Z173⟩,⟨Z1016,Z4678,Z1016,Z1016⟩,⟨Z1875,(R Z5613 u90 90),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3756,(R Z7602 u30 30),Z353⟩,⟨(R u87 Z1180 87),Z4862,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2069,Z5868,Z2069,Z2069⟩,⟨Z2782,(R Z7056 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4026,(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z508 u78 78) u90 90)⟩,⟨Z1309,Z5043,Z1309,Z1309⟩,⟨(R u107 Z2239 107),Z6486,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2971,(R Z7239 u30 30),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R Z7366 u16 16) u30 30),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4431 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1675 u128 128),Z5378,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2506 113),Z6806,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3575,(R (R Z7488 u64 64) u128 128),Z192⟩,⟨(R Z1065 u23 23),Z4720,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5641 u90 90),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2663 124),Z6959,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z381,Z3799,(R Z7644 u92 92),Z381⟩,⟨(R u87 Z1196 87),Z4903,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u102 Z2088 102),Z6094,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u87 Z2831 87),(R Z7139 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z565,Z4082,(R Z7782 u30 30),Z565⟩,⟨(R u27 Z1366 27),Z5206,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2275 107),(R Z6562 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3042 107),(R (R Z7277 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z928,Z4554,Z928,Z928⟩,⟨(R u102 Z1768 102),(R Z5441 u90 90),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2522,(R Z6848 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3635,(R Z7532 u30 30),Z247⟩,⟨(R Z1117 u30 30),Z4775,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u102 Z1988 102),Z5770,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2688 49),Z6977,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z397,Z3845,Z7665,Z397⟩,⟨(R Z1223 u23 23),Z4950,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2175,(R (R Z6258 u16 16) u30 30),Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R Z7183 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4196,(R (R Z7826 u64 64) u128 128),(R Z614 u92 92)⟩,⟨Z1424,(R Z5243 u90 90),Z1424,Z1424⟩,⟨(R u109 Z2321 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3139 109),(R Z7305 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z7425 u30 30),(R u65 Z126 65)⟩,⟨Z994,Z4600,Z994,Z994⟩,⟨(R u107 Z1828 107),Z5492,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6908 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,Z3691,Z7576,Z318⟩,⟨Z1136,Z4804,Z1136,Z1136⟩,⟨Z2041,Z5805,Z2041,Z2041⟩,⟨Z2749,(R Z7005 u30 30),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R Z7703 u30 30),(R u65 Z449 65)⟩,⟨Z1240,(R Z4987 u90 90),Z1240,Z1240⟩,⟨(R u43 Z2214 43),Z6342,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),Z7207,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4240,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5296,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3204,(R Z7325 u16 16),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R Z7349 u16 16),(R u65 Z19 65)⟩,⟨Z820,Z4346,Z820,Z820⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5342 u90 90),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2479,(R Z6783 u92 92),Z2479,Z2479⟩⟩,⟨⟨Z178,Z3525,(R Z7456 u30 30),Z178⟩,⟨Z1022,Z4690,Z1022,Z1022⟩,⟨Z1882,(R Z5619 u90 90),Z1882,Z1882⟩,⟨Z2635,(R Z6936 u92 92),Z2635,Z2635⟩⟩,⟨⟨Z359,Z3761,(R (R Z7611 u64 64) u128 128),Z359⟩,⟨(R u87 Z1184 87),Z4867,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2076 102),(R Z5992 u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2795,(R Z7073 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z512,Z4036,(R Z7764 u92 92),Z512⟩,⟨Z1316,Z5049,Z1316,Z1316⟩,⟨(R u43 Z2243 43),(R Z6496 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2983 124),(R (R Z7247 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7373 u16 16),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4444 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5399,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6818,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3595,(R (R Z7500 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R Z1093 u93 93),Z4735,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1972 102),(R Z5646 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2667,Z6963,Z2667,Z2667⟩⟩,⟨⟨Z385,Z3813,(R Z7652 u30 30),Z385⟩,⟨Z1201,Z4928,Z1201,Z1201⟩,⟨Z2092,(R Z6171 u16 16),Z2092,Z2092⟩,⟨Z2840,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),Z4098,(R Z7787 u30 30),(R Z587 u16 16)⟩,⟨(R u27 Z1371 27),Z5213,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2299 45),(R Z6570 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7292 u64 64) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,Z7406,(R u65 Z68 65)⟩,⟨(R Z933 u90 90),Z4566,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,Z5467,Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R Z6852 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3652,(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z270 u38 38)⟩,⟨Z1124,Z4782,Z1124,Z1124⟩,⟨(R u102 Z1992 102),Z5775,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2708 113),(R Z6983 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z401,Z3861,(R (R Z7677 u64 64) u128 128),Z401⟩,⟨Z1227,Z4957,Z1227,Z1227⟩,⟨Z2180,(R Z6286 u16 16),Z2180,Z2180⟩,⟨Z2869,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z657 109),(R Z4204 u90 90),(R (R Z7839 u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R Z1439 u60 60),Z5270,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2325 109),Z6638,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7309 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7432,Z141⟩,⟨Z998,Z4616,Z998,Z998⟩,⟨Z1840,Z5497,Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6917 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3710,Z7580,Z328⟩,⟨Z1140,Z4811,Z1140,Z1140⟩,⟨Z2047,Z5816,Z2047,Z2047⟩,⟨Z2762,(R (R Z7015 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z466 14),Z3886,(R (R Z7711 u64 64) u128 128),(R u14 Z466 14)⟩,⟨Z1244,Z5015,Z1244,Z1244⟩,⟨(R u43 Z2225 43),(R Z6412 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R Z7218 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨(R u29 Z1575 29),Z5301,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6748 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3208 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R (R Z7357 u16 16) u92 92),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),Z4354,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5347 u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2485 u128 128),Z6789,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z184,Z3546,(R (R (R Z7460 u30 30) u64 64) u128 128),Z184⟩,⟨Z1031,Z4704,Z1031,Z1031⟩,⟨Z1887,(R Z5624 u90 90),Z1887,Z1887⟩,⟨Z2651,Z6940,Z2651,Z2651⟩⟩,⟨⟨Z366,Z3765,Z7628,Z366⟩,⟨(R u87 Z1188 87),Z4889,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2080,Z6034,Z2080,Z2080⟩,⟨(R u87 Z2817 87),(R Z7098 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4048,(R Z7770 u30 30),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1323,Z5056,Z1323,Z1323⟩,⟨(R u43 Z2249 43),Z6526,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2997 u90 90),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z896,(R Z4448 u90 90),Z896,Z896⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5410,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z6822,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z7507,(R u65 Z225 65)⟩,⟨Z1099,Z4745,Z1099,Z1099⟩,⟨(R u102 Z1979 102),Z5754,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u124 Z2671 124),Z6969,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z389,Z3823,(R Z7656 u30 30),Z389⟩,⟨Z1215,Z4933,Z1215,Z1215⟩,⟨Z2100,Z6206,Z2100,Z2100⟩,⟨Z2846,(R Z7173 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z592,Z4106,(R (R (R Z7793 u30 30) u64 64) u128 128),Z592⟩,⟨(R u27 Z1383 27),Z5218,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2309 45),(R Z6582 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7296 u16 16),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3436,(R Z7413 u92 92),Z87⟩,⟨(R u87 Z968 87),Z4574,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1784,Z5472,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3665,(R (R Z7565 u64 64) u128 128),Z285⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z405,Z3874,(R (R Z7686 u64 64) u128 128),Z405⟩,⟨(R u87 Z1231 87),Z4962,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2202,Z6306,Z2202,Z2202⟩,⟨Z2878,(R Z7192 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4220,(R (R Z7850 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5275,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2329,Z6717,Z2329,Z2329⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7315 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3491,Z7436,Z161⟩,⟨Z1002,Z4652,Z1002,Z1002⟩,⟨Z1856,Z5502,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z6921 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3718,(R (R Z7588 u30 30) u92 92),(R u87 Z332 87)⟩,⟨Z1145,(R Z4831 u90 90),Z1145,Z1145⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨Z2771,Z7032,Z2771,Z2771⟩⟩,⟨⟨Z475,Z3984,(R (R Z7729 u64 64) u128 128),Z475⟩,⟨Z1253,Z5020,Z1253,Z1253⟩,⟨(R u107 Z2229 107),Z6452,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7227,Z2942,Z2942⟩⟩,⟨⟨Z767,Z4296,Z767,Z767⟩,⟨Z1582,Z5306,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6761,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7335 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z7362 u16 16) u30 30),(R u65 Z27 65)⟩,⟨Z828,Z4366,Z828,Z828⟩,⟨Z1659,Z5373,Z1659,Z1659⟩,⟨(R u49 Z2495 49),(R Z6797 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3564,(R (R Z7478 u64 64) u128 128),Z188⟩,⟨Z1038,Z4716,Z1038,Z1038⟩,⟨(R u45 Z1904 45),(R Z5636 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2659 124),Z6947,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3791,Z7635,(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),Z4896,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2084,(R Z6064 u92 92),Z2084,Z2084⟩,⟨Z2821,(R (R Z7117 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),Z4062,(R Z7776 u30 30),(R u107 Z547 107)⟩,⟨(R u27 Z1361 27),Z5199,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6534 u30 30) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7263 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z907,(R Z4462 u90 90),Z907,Z907⟩,⟨(R Z1753 u38 38),(R Z5433 u90 90),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2518 113),Z6831,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R Z7522 u30 30) u92 92),(R u65 Z232 65)⟩,⟨Z1107,Z4750,Z1107,Z1107⟩,⟨(R u102 Z1984 102),Z5759,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2677,(R Z6973 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z393,Z3829,Z7660,Z393⟩,⟨Z1219,(R Z4939 u90 90),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7177 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z604,Z4120,(R (R Z7811 u64 64) u128 128),Z604⟩,⟨(R u27 Z1416 27),(R Z5238 u90 90),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2315 109),(R Z6594 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7300 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,Z7421,(R u1 Z104 1)⟩,⟨Z990,Z4586,Z990,Z990⟩,⟨(R u107 Z1815 107),Z5477,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6904,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,Z7570,(R Z294 u78 78)⟩,⟨Z1132,Z4797,Z1132,Z1132⟩,⟨Z2018,Z5788,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z7001 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R Z7693 u92 92),(R u65 Z437 65)⟩,⟨(R u87 Z1235 87),(R Z4982 u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2206,(R Z6314 u30 30),Z2206,Z2206⟩,⟨(R Z2887 u128 128),Z7200,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4232,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5281,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2335 45),(R Z6722 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3191,(R Z7320 u16 16),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z165,Z3500,(R (R Z7444 u30 30) u92 92),Z165⟩,⟨Z1006,Z4668,Z1006,Z1006⟩,⟨Z1862,(R Z5608 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6925 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3733,(R Z7598 u30 30),(R u87 Z340 87)⟩,⟨(R u87 Z1176 87),(R Z4836 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2059,Z5859,Z2059,Z2059⟩,⟨(R u102 Z2776 102),(R Z7037 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z489,(R Z4000 u90 90),(R (R Z7736 u30 30) u92 92),Z489⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z5028,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2234 107),(R Z6460 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,Z7234,Z2963,Z2963⟩⟩,⟨⟨Z775,Z4312,Z775,Z775⟩,⟨(R u27 Z1591 27),(R Z5314 u90 90),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3237,(R Z7339 u16 16),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),(R (R Z7344 u16 16) u30 30),(R u1 Z4 1)⟩,⟨Z811,Z4334,Z811,Z811⟩,⟨(R (R Z1621 u91 91) u93 93),Z5323,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3519,(R Z7453 u30 30),Z175⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨Z1876,(R Z5615 u90 90),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6933,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3758,(R Z7603 u30 30),Z354⟩,⟨(R u87 Z1181 87),Z4863,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2071 u38 38),Z5871,(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2787,(R (R Z7058 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u90 90),Z4028,(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z509 u90 90)⟩,⟨Z1310,Z5045,Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2973 124),Z7240,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R (R Z7367 u16 16) u30 30),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4432 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5380,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6808 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3587,Z7489,Z193⟩,⟨(R u87 Z1071 87),Z4730,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1930 109),(R Z5642 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,Z6960,Z2664,Z2664⟩⟩,⟨⟨Z382,Z3800,(R Z7647 u92 92),Z382⟩,⟨(R u87 Z1197 87),Z4921,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u102 Z2089 102),(R (R Z6098 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u87 Z2832 87),(R Z7140 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z579,Z4084,(R Z7783 u30 30),Z579⟩,⟨(R u27 Z1367 27),Z5207,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6564 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3080 124),(R (R Z7286 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z7399,(R u65 Z65 65)⟩,⟨(R Z930 u90 90),Z4556,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u102 Z1769 102),(R Z5442 u90 90),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2523 49),(R Z6849 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3637,(R Z7533 u30 30),(R u14 Z249 14)⟩,⟨(R Z1121 u30 30),Z4778,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u102 Z1989 102),Z5772,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u49 Z2693 49),Z6978,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z398,Z3847,(R (R Z7666 u64 64) u128 128),Z398⟩,⟨(R Z1224 u23 23),Z4951,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2176,(R (R Z6260 u16 16) u30 30),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R Z7184 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4201 u90 90),(R (R Z7829 u64 64) u128 128),(R Z615 u92 92)⟩,⟨Z1425,(R Z5245 u90 90),Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7426,(R u65 Z127 65)⟩,⟨Z995,Z4604,Z995,Z995⟩,⟨Z1833,Z5493,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6913,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3696,(R (R Z7577 u64 64) u128 128),(R Z321 u23 23)⟩,⟨Z1137,Z4807,Z1137,Z1137⟩,⟨Z2043,Z5806,Z2043,Z2043⟩,⟨Z2756,(R Z7006 u30 30),Z2756,Z2756⟩⟩,⟨⟨Z455,Z3883,(R (R (R Z7704 u30 30) u64 64) u128 128),Z455⟩,⟨Z1241,(R Z4989 u90 90),Z1241,Z1241⟩,⟨(R u43 Z2222 43),Z6344,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u128 128),Z7215,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4246,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5297,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2358 109),(R Z6732 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R Z7327 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z821,Z4348,Z821,Z821⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5343 u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z6784 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z179,Z3528,(R Z7457 u30 30),Z179⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨Z1884,(R Z5620 u90 90),Z1884,Z1884⟩,⟨Z2647,(R Z6937 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z360,Z3762,Z7614,Z360⟩,⟨(R u87 Z1185 87),Z4870,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2077 102),(R Z5994 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2810 u23 23),(R (R Z7081 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),Z4042,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u43 Z519 43)⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R Z6498 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2984 124),(R Z7249 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4445 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5403,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6819 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R Z7502 u92 92),(R u1 Z206 1)⟩,⟨Z1095,(R Z4738 u90 90),Z1095,Z1095⟩,⟨(R u102 Z1973 102),(R Z5648 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2668 124),Z6964,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z386,Z3817,(R Z7653 u30 30),Z386⟩,⟨Z1212,Z4930,Z1212,Z1212⟩,⟨Z2093,(R Z6172 u16 16),Z2093,Z2093⟩,⟨Z2841,(R (R Z7151 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),Z4100,(R Z7788 u30 30),(R Z588 u16 16)⟩,⟨(R u27 Z1377 27),Z5215,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2300 45),(R Z6574 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7293 u16 16),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R (R Z7410 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z934 u90 90),Z4568,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u102 Z1774 102),Z5468,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2528 49),(R Z6853 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z3653,(R (R Z7545 u64 64) u128 128),Z276⟩,⟨Z1125,Z4783,Z1125,Z1125⟩,⟨(R u102 Z1993 102),Z5777,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2712 113),Z6984,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z402,Z3866,(R (R Z7681 u64 64) u128 128),Z402⟩,⟨(R u87 Z1228 87),Z4959,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2199,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2199,Z2199⟩,⟨Z2870,Z7189,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z659 109),Z4214,(R (R Z7841 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),(R (R Z7310 u16 16) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3467,(R (R Z7433 u64 64) u128 128),Z158⟩,⟨Z999,Z4618,Z999,Z999⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z6918 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3713,Z7584,(R u87 Z329 87)⟩,⟨Z1142,Z4812,Z1142,Z1142⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,⟨(R u102 Z2763 102),Z7023,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u14 Z470 14),Z3974,(R (R Z7722 u64 64) u128 128),(R u14 Z470 14)⟩,⟨Z1245,Z5016,Z1245,Z1245⟩,⟨(R u107 Z2226 107),Z6420,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7223,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z755,Z4254,Z755,Z755⟩,⟨(R u29 Z1576 29),Z5302,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6752,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3209,(R Z7332 u16 16),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R (R Z7358 u16 16) u92 92),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),Z4356,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5348 u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z185,Z3547,Z7464,Z185⟩,⟨Z1034,Z4706,Z1034,Z1034⟩,⟨Z1888,(R Z5632 u90 90),Z1888,Z1888⟩,⟨(R Z2652 u60 60),Z6942,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z369,Z3767,(R (R Z7629 u64 64) u128 128),Z369⟩,⟨(R u87 Z1189 87),Z4890,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2081,(R Z6038 u16 16),Z2081,Z2081⟩,⟨Z2818,(R (R Z7106 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4054,(R Z7771 u30 30),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨(R u43 Z2251 43),Z6528,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R Z7258 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z7388 u16 16),(R u1 Z41 1)⟩,⟨Z901,(R Z4450 u90 90),Z901,Z901⟩,⟨Z1731,Z5411,Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6824,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R (R Z7511 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1101,Z4746,Z1101,Z1101⟩,⟨(R u102 Z1981 102),Z5755,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u124 Z2672 124),(R (R Z6970 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z390,Z3825,(R Z7657 u30 30),Z390⟩,⟨Z1216,Z4935,Z1216,Z1216⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6218,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7174 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z593,Z4108,(R (R (R Z7795 u30 30) u64 64) u128 128),Z593⟩,⟨(R u27 Z1385 27),Z5220,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6586 u30 30),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3105,(R (R Z7297 u16 16) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R Z7414 u30 30),(R u1 Z89 1)⟩,⟨(R u87 Z969 87),Z4576,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1789 43),Z5474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6892 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3668,Z7567,(R u102 Z286 102)⟩,⟨Z1129,Z4793,Z1129,Z1129⟩,⟨Z2000,Z5782,Z2000,Z2000⟩,⟨(R u113 Z2719 113),(R Z6993 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R (R Z7687 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u87 Z1232 87),Z4964,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2203,Z6308,Z2203,Z2203⟩,⟨Z2879,(R Z7193 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4226,(R (R Z7851 u64 64) u128 128),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5276,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u45 Z2330 45),Z6718,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3183 u30 30),(R Z7316 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z162,Z3495,Z7440,Z162⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1858,Z5504,Z1858,Z1858⟩,⟨Z2600,(R (R Z6922 u16 16) u92 92),Z2600,Z2600⟩⟩,⟨⟨(R u87 Z334 87),Z3719,(R Z7593 u92 92),(R u87 Z334 87)⟩,⟨Z1146,(R Z4832 u90 90),Z1146,Z1146⟩,⟨Z2056,Z5855,Z2056,Z2056⟩,⟨(R u102 Z2772 102),(R (R Z7033 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u14 Z477 14),Z3990,(R (R Z7732 u64 64) u128 128),(R u14 Z477 14)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5022,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u107 Z2230 107),(R Z6454 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z7228 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z772,Z4300,Z772,Z772⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5308,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7336 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R (R Z7363 u16 16) u30 30),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),Z4368,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1665,Z5375,Z1665,Z1665⟩,⟨(R u49 Z2496 49),Z6798,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3566,(R (R Z7482 u64 64) u128 128),Z189⟩,⟨(R Z1040 u92 92),Z4717,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1913 u38 38),(R Z5637 u90 90),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2660,(R Z6950 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R Z378 u16 16),Z3793,Z7639,(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),Z4897,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2085,(R Z6066 u30 30),Z2085,Z2085⟩,⟨(R u87 Z2822 87),(R (R Z7128 u30 30) u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4064,(R Z7777 u30 30),(R u107 Z551 107)⟩,⟨(R u27 Z1362 27),Z5202,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2272 107),(R Z6538 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R Z7392 u16 16),(R u1 Z45 1)⟩,⟨Z908,(R Z4464 u90 90),Z908,Z908⟩,⟨(R Z1754 u38 38),(R Z5437 u90 90),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2519 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R Z7526 u92 92),(R u65 Z237 65)⟩,⟨Z1108,Z4769,Z1108,Z1108⟩,⟨(R u102 Z1985 102),Z5760,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2681,Z6974,Z2681,Z2681⟩⟩,⟨⟨Z394,Z3830,Z7662,Z394⟩,⟨Z1220,Z4942,Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R (R Z7178 u16 16) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z606,Z4190,(R (R Z7814 u64 64) u128 128),Z606⟩,⟨(R u27 Z1418 27),(R Z5240 u90 90),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2316 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7301 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R (R Z7422 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z991,Z4588,Z991,Z991⟩,⟨(R u107 Z1818 107),Z5479,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6905,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3686,Z7571,Z300⟩,⟨Z1133,Z4798,Z1133,Z1133⟩,⟨Z2020,Z5796,Z2020,Z2020⟩,⟨Z2731,(R Z7002 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7695 u92 92),(R u65 Z440 65)⟩,⟨(R u87 Z1236 87),(R Z4984 u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2210 43),(R Z6316 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2888 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z724,Z4234,Z724,Z724⟩,⟨(R (R Z1567 u90 90) u93 93),Z5283,(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6724,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3193,(R Z7321 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z166,Z3501,(R Z7448 u92 92),Z166⟩,⟨Z1007,Z4672,Z1007,Z1007⟩,⟨Z1863,(R Z5610 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6927 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3735,(R Z7599 u30 30),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),(R Z4837 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2066,Z5862,Z2066,Z2066⟩,⟨(R u102 Z2777 102),(R Z7044 u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z500,Z4010,(R (R Z7738 u30 30) u92 92),Z500⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z5038,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2236 107),Z6462,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2965,Z7236,Z2965,Z2965⟩⟩,⟨⟨Z776,Z4329,Z776,Z776⟩,⟨(R u87 Z1606 87),Z5317,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2435,(R (R Z6770 u16 16) u30 30),Z2435,Z2435⟩,⟨Z3248,(R Z7340 u16 16),Z3248,Z3248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R Z7345 u16 16),(R u1 Z8 1)⟩,⟨Z812,Z4336,Z812,Z812⟩,⟨Z1625,Z5325,Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3521,(R Z7454 u30 30),Z176⟩,⟨Z1019,Z4686,Z1019,Z1019⟩,⟨Z1879,(R Z5616 u90 90),Z1879,Z1879⟩,⟨Z2626,Z6934,Z2626,Z2626⟩⟩,⟨⟨Z356,Z3759,(R (R (R Z7604 u30 30) u64 64) u128 128),Z356⟩,⟨(R u87 Z1182 87),Z4864,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2072 u38 38),Z5972,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2789,(R Z7060 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4032,(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R Z510 u78 78) u90 90)⟩,⟨Z1311,Z5046,Z1311,Z1311⟩,⟨(R u107 Z2241 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2975 124),Z7244,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z7368 u16 16) u30 30),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4436 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5381,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6809 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R Z7492 u30 30),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),Z4732,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1931 109),(R Z5643 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2665 124),(R Z6961 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z383,Z3810,(R Z7648 u92 92),Z383⟩,⟨(R u87 Z1199 87),Z4922,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u102 Z2090 102),(R (R Z6100 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u87 Z2833 87),(R Z7141 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z585,Z4088,(R Z7784 u30 30),Z585⟩,⟨(R u27 Z1368 27),(R Z5209 u90 90),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2277 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3092 124),Z7288,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,(R Z7401 u92 92),(R u65 Z66 65)⟩,⟨(R Z931 u90 90),Z4562,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1770 102),Z5464,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2525 49),(R Z6850 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3639,(R Z7534 u30 30),(R u14 Z258 14)⟩,⟨Z1122,Z4779,Z1122,Z1122⟩,⟨(R u102 Z1990 102),Z5773,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2694 49),Z6980,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z399,Z3849,Z7667,Z399⟩,⟨(R Z1225 u23 23),(R Z4953 u90 90),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2177,(R Z6266 u16 16),Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z7185 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4202 u90 90),(R (R Z7831 u64 64) u128 128),(R Z616 u92 92)⟩,⟨Z1427,(R Z5246 u90 90),Z1427,Z1427⟩,⟨(R u109 Z2323 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),(R Z7307 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7429,(R u65 Z128 65)⟩,⟨Z996,Z4606,Z996,Z996⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6915,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3707,(R Z7578 u92 92),(R Z323 u23 23)⟩,⟨Z1138,Z4808,Z1138,Z1138⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,⟨(R Z2757 u38 38),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z459,Z3884,Z7708,Z459⟩,⟨Z1242,(R Z4990 u90 90),Z1242,Z1242⟩,⟨(R u43 Z2223 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,Z7216,Z2893,Z2893⟩⟩,⟨⟨Z751,Z4248,Z751,Z751⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6739 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3206 u128 128),(R Z7328 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z21 65)⟩,⟨Z822,Z4350,Z822,Z822⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2483,Z6786,Z2483,Z2483⟩⟩,⟨⟨Z180,Z3531,(R Z7458 u30 30),Z180⟩,⟨Z1027,Z4696,Z1027,Z1027⟩,⟨Z1885,(R Z5621 u90 90),Z1885,Z1885⟩,⟨(R Z2649 u60 60),Z6938,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z363,Z3763,Z7623,Z363⟩,⟨(R u87 Z1186 87),Z4875,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2078 102),(R Z5996 u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2815,Z7083,Z2815,Z2815⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4044,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1321,Z5052,Z1321,Z1321⟩,⟨(R u43 Z2246 43),Z6502,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2986 124),(R Z7253 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R Z7379 u16 16),(R u1 Z38 1)⟩,⟨Z894,(R Z4446 u90 90),Z894,Z894⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5407,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6820 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,(R Z7503 u30 30),(R u1 Z213 1)⟩,⟨Z1096,Z4742,Z1096,Z1096⟩,⟨(R u102 Z1975 102),(R Z5649 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2669 124),Z6966,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z387,Z3818,(R Z7654 u30 30),Z387⟩,⟨Z1213,Z4931,Z1213,Z1213⟩,⟨Z2094,Z6186,Z2094,Z2094⟩,⟨Z2843,(R (R Z7166 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),Z4102,(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z590 u16 16)⟩,⟨(R u27 Z1381 27),Z5216,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2306 45),(R Z6578 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7294 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,Z7411,(R u65 Z70 65)⟩,⟨Z936,Z4570,Z936,Z936⟩,⟨(R u102 Z1775 102),Z5469,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3654,(R (R Z7560 u64 64) u128 128),(R u102 Z277 102)⟩,⟨Z1126,Z4784,Z1126,Z1126⟩,⟨(R u102 Z1994 102),Z5778,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z403,Z3868,Z7683,Z403⟩,⟨(R u87 Z1229 87),Z4960,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2200,Z6300,Z2200,Z2200⟩,⟨Z2872,Z7190,Z2872,Z2872⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4216,(R (R Z7845 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1481 29),Z5272,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2327 109),(R Z6715 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3488,(R Z7434 u92 92),Z159⟩,⟨Z1000,Z4620,Z1000,Z1000⟩,⟨Z1850,Z5499,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z6919 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,Z3715,Z7586,Z330⟩,⟨Z1143,(R Z4828 u90 90),Z1143,Z1143⟩,⟨Z2049,Z5842,Z2049,Z2049⟩,⟨(R u102 Z2768 102),(R (R Z7026 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u14 Z471 14),Z3976,(R (R Z7726 u64 64) u128 128),(R u14 Z471 14)⟩,⟨Z1246,Z5017,Z1246,Z1246⟩,⟨(R u107 Z2227 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7225,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z756,Z4274,Z756,Z756⟩,⟨(R u27 Z1578 27),Z5303,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6755 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u128 128),(R (R Z7333 u16 16) u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R (R Z7360 u16 16) u92 92),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),Z4362,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1653,(R Z5350 u90 90),Z1653,Z1653⟩,⟨(R u49 Z2490 49),Z6794,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3550,(R (R Z7467 u64 64) u128 128),Z186⟩,⟨(R Z1036 u92 92),Z4708,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1889,(R Z5633 u90 90),Z1889,Z1889⟩,⟨(R Z2653 u60 60),(R (R Z6945 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z372,Z3769,(R (R Z7632 u64 64) u128 128),Z372⟩,⟨(R u87 Z1190 87),Z4892,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2082,(R Z6040 u16 16),Z2082,Z2082⟩,⟨Z2819,Z7107,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z542 107),Z4056,(R Z7773 u30 30),(R u107 Z542 107)⟩,⟨(R Z1328 u30 30),(R Z5195 u90 90),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2269 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3016 43),(R Z7259 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R Z7389 u16 16),(R u1 Z42 1)⟩,⟨Z904,(R Z4452 u90 90),Z904,Z904⟩,⟨Z1745,Z5414,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R Z7512 u92 92),(R u65 Z227 65)⟩,⟨Z1102,Z4747,Z1102,Z1102⟩,⟨(R u102 Z1982 102),Z5756,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2673,Z6971,Z2673,Z2673⟩⟩,⟨⟨Z391,Z3826,(R Z7658 u30 30),Z391⟩,⟨Z1217,Z4936,Z1217,Z1217⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,(R Z7175 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z596,Z4114,(R (R (R Z7796 u30 30) u64 64) u128 128),Z596⟩,⟨(R u27 Z1414 27),Z5221,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2313 109),(R Z6588 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3108 45),(R (R Z7298 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7415,(R u1 Z91 1)⟩,⟨(R Z986 u91 91),Z4582,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u43 Z1802 43),Z5475,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2549 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3670,(R Z7568 u92 92),(R u102 Z289 102)⟩,⟨Z1130,Z4794,Z1130,Z1130⟩,⟨Z2006,Z5784,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6997 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3876,(R (R Z7688 u30 30) u92 92),(R Z429 u13 13)⟩,⟨(R u87 Z1233 87),Z4965,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2204,(R Z6310 u92 92),Z2204,Z2204⟩,⟨Z2882,Z7194,Z2882,Z2882⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4228,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5278,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 Z2332 45),Z6719,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7318 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3496,Z7442,Z163⟩,⟨Z1004,Z4658,Z1004,Z1004⟩,⟨Z1859,Z5505,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3722,(R Z7595 u92 92),Z335⟩,⟨Z1147,(R Z4833 u90 90),Z1147,Z1147⟩,⟨Z2057,Z5856,Z2057,Z2057⟩,⟨(R u102 Z2774 102),(R (R Z7035 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u14 Z478 14),Z3992,(R (R Z7734 u30 30) u92 92),(R u14 Z478 14)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5023,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u107 Z2232 107),(R Z6456 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R Z7229 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z773,Z4306,Z773,Z773⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5309,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7337 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R (R Z7364 u16 16) u30 30),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4429 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5376,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2497 49),Z6801,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z190,Z3572,Z7484,Z190⟩,⟨(R Z1041 u92 92),Z4718,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5638 u90 90),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2661,Z6954,Z2661,Z2661⟩⟩,⟨⟨(R Z379 u16 16),Z3794,(R (R Z7642 u64 64) u128 128),(R Z379 u16 16)⟩,⟨(R u87 Z1194 87),Z4899,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u102 Z2086 102),Z6070,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u87 Z2823 87),(R Z7137 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4070 u90 90),(R Z7779 u30 30),(R u107 Z556 107)⟩,⟨(R u27 Z1364 27),Z5203,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2273 107),(R Z6554 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7268,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z921,(R Z4466 u90 90),Z921,Z921⟩,⟨Z1755,(R Z5438 u90 90),Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z239 65)⟩,⟨Z1111,(R Z4771 u90 90),Z1111,Z1111⟩,⟨(R u102 Z1986 102),Z5768,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u49 Z2682 49),Z6975,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z395,Z3831,Z7663,Z395⟩,⟨Z1221,Z4947,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R (R Z7179 u16 16) u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z612 u92 92),Z4192,(R (R Z7816 u64 64) u128 128),(R Z612 u92 92)⟩,⟨(R u27 Z1419 27),(R Z5241 u90 90),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2317 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),(R Z7303 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7423,(R u65 Z117 65)⟩,⟨Z992,Z4596,Z992,Z992⟩,⟨(R u107 Z1819 107),Z5480,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6906,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,Z3688,Z7573,Z309⟩,⟨Z1134,(R Z4800 u90 90),Z1134,Z1134⟩,⟨Z2021,Z5801,Z2021,Z2021⟩,⟨Z2734,(R Z7003 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z443 65)⟩,⟨(R u87 Z1237 87),(R Z4985 u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2212 43),Z6318,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,Z7204,Z2889,Z2889⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4236,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5284,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6726,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3202,(R (R Z7322 u16 16) u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z167,Z3505,(R Z7449 u92 92),Z167⟩,⟨Z1008,Z4674,Z1008,Z1008⟩,⟨Z1864,(R Z5611 u90 90),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R Z6928 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3737,(R Z7600 u30 30),(R u87 Z346 87)⟩,⟨(R u87 Z1178 87),Z4859,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2067,Z5864,Z2067,Z2067⟩,⟨(R u102 Z2779 102),(R Z7053 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4012,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5040,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2237 107),Z6464,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u60 60),(R (R Z7237 u64 64) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z808,Z4330,Z808,Z808⟩,⟨(R u87 Z1607 87),Z5318,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2456 u64 64),(R Z6773 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3250,(R Z7341 u16 16),Z3250,Z3250⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3262 u128 128),(R Z7348 u16 16),(R u1 Z18 1)⟩,⟨Z813,Z4344,Z813,Z813⟩,⟨Z1630,Z5326,Z1630,Z1630⟩,⟨Z2476,Z6781,Z2476,Z2476⟩⟩,⟨⟨Z177,Z3524,(R Z7455 u30 30),Z177⟩,⟨Z1021,Z4688,Z1021,Z1021⟩,⟨Z1880,(R Z5618 u90 90),Z1880,Z1880⟩,⟨Z2628,Z6935,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3760,Z7608,Z357⟩,⟨(R u87 Z1183 87),Z4866,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2075 u38 38),Z5984,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2793,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4034,(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z511 u78 78) u90 90)⟩,⟨Z1315,Z5047,Z1315,Z1315⟩,⟨Z2242,(R Z6494 u92 92),Z2242,Z2242⟩,⟨Z2978,Z7246,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4442 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1678,Z5389,Z1678,Z1678⟩,⟨(R u113 Z2509 113),Z6814,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,Z7497,(R u1 Z200 1)⟩,⟨Z1078,Z4734,Z1078,Z1078⟩,⟨(R u109 Z1936 109),(R Z5645 u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2666,(R Z6962 u30 30),Z2666,Z2666⟩⟩,⟨⟨Z384,Z3811,(R (R (R Z7651 u64 64) u92 92) u128 128),Z384⟩,⟨(R u87 Z1200 87),(R Z4924 u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u102 Z2091 102),(R Z6170 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2834,(R Z7142 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R Z586 u16 16),Z4096,(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z586 u16 16)⟩,⟨(R u27 Z1369 27),Z5212,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7289 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R Z7402 u30 30),(R u65 Z67 65)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨Z1771,Z5466,Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R Z6851 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3641,(R Z7536 u30 30),(R u14 Z261 14)⟩,⟨Z1123,Z4780,Z1123,Z1123⟩,⟨(R u102 Z1991 102),Z5774,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2700 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z400,Z3854,Z7669,Z400⟩,⟨(R Z1226 u23 23),Z4956,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,(R Z6280 u16 16),Z2178,Z2178⟩,⟨Z2867,(R Z7186 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z617 u92 92),(R Z4203 u90 90),(R (R Z7836 u64 64) u128 128),(R Z617 u92 92)⟩,⟨Z1430,Z5268,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u93 93),(R Z7308 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,Z7430,(R u65 Z130 65)⟩,⟨Z997,Z4608,Z997,Z997⟩,⟨Z1838,Z5495,Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3708,(R Z7579 u30 30),(R Z325 u23 23)⟩,⟨Z1139,Z4809,Z1139,Z1139⟩,⟨Z2046,Z5813,Z2046,Z2046⟩,⟨(R Z2759 u38 38),Z7012,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u14 Z460 14),Z3885,Z7710,(R u14 Z460 14)⟩,⟨Z1243,Z5014,Z1243,Z1243⟩,⟨(R u43 Z2224 43),(R Z6366 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7217 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z752,Z4250,Z752,Z752⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5299,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u109 Z2361 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u128 128),(R Z7330 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R (R Z7354 u16 16) u92 92),(R u65 Z22 65)⟩,⟨Z823,Z4352,Z823,Z823⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),Z6788,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z181,Z3545,(R Z7459 u30 30),Z181⟩,⟨Z1028,Z4702,Z1028,Z1028⟩,⟨Z1886,(R Z5623 u90 90),Z1886,Z1886⟩,⟨(R Z2650 u60 60),Z6939,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z365,Z3764,(R (R Z7626 u64 64) u128 128),Z365⟩,⟨(R u87 Z1187 87),Z4883,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2079 102),(R (R Z6025 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2816,(R Z7086 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4046,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1322,Z5053,Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z6520,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R Z7255 u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z895,(R Z4447 u90 90),Z895,Z895⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5408,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6821,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7504,(R u65 Z221 65)⟩,⟨Z1098,Z4744,Z1098,Z1098⟩,⟨(R u102 Z1976 102),(R Z5652 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2670,Z6967,Z2670,Z2670⟩⟩,⟨⟨Z388,Z3821,(R Z7655 u30 30),Z388⟩,⟨Z1214,Z4932,Z1214,Z1214⟩,⟨Z2095,(R Z6198 u30 30),Z2095,Z2095⟩,⟨Z2844,(R (R Z7169 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),Z4104,(R Z7791 u30 30),(R Z591 u16 16)⟩,⟨(R u27 Z1382 27),Z5217,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2307 45),(R Z6580 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7295 u16 16),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,Z7412,(R u65 Z71 65)⟩,⟨(R Z959 u23 23),Z4572,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1781,Z5471,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3656,(R (R Z7563 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1127,(R Z4786 u90 90),Z1127,Z1127⟩,⟨(R u102 Z1995 102),Z5779,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2714 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z404,Z3873,(R (R Z7684 u64 64) u128 128),Z404⟩,⟨(R u87 Z1230 87),Z4961,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2201,Z6304,Z2201,Z2201⟩,⟨Z2873,Z7191,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4218,(R (R Z7847 u64 64) u128 128),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5273,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2328 109),Z6716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7312 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3489,(R Z7435 u30 30),Z160⟩,⟨Z1001,Z4650,Z1001,Z1001⟩,⟨Z1853,Z5501,Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z6920 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z331,Z3716,(R (R Z7587 u64 64) u128 128),Z331⟩,⟨Z1144,(R Z4829 u90 90),Z1144,Z1144⟩,⟨Z2054,Z5852,Z2054,Z2054⟩,⟨(R u102 Z2770 102),(R (R Z7030 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u14 Z472 14),Z3982,Z7728,(R u14 Z472 14)⟩,⟨Z1247,Z5019,Z1247,Z1247⟩,⟨(R u107 Z2228 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z758,Z4276,Z758,Z758⟩,⟨(R u27 Z1579 27),Z5305,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6758,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R (R Z7334 u16 16) u30 30),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z26 65)⟩,⟨(R Z827 u78 78),Z4364,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1654,(R Z5351 u90 90),Z1654,Z1654⟩,⟨(R u49 Z2491 49),(R Z6796 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3563,(R (R Z7473 u64 64) u128 128),Z187⟩,⟨(R Z1037 u92 92),Z4714,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1890,(R Z5634 u90 90),Z1890,Z1890⟩,⟨(R Z2654 u60 60),Z6946,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3789,(R Z7633 u92 92),(R Z375 u16 16)⟩,⟨(R u87 Z1191 87),Z4893,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2083,(R Z6062 u92 92),Z2083,Z2083⟩,⟨(R u87 Z2820 87),(R Z7109 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4060,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z545 107)⟩,⟨(R Z1333 u30 30),Z5198,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2270 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7260 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R Z7390 u16 16),(R u1 Z43 1)⟩,⟨Z906,(R Z4454 u90 90),Z906,Z906⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨(R u113 Z2517 113),(R Z6830 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,(R Z7513 u30 30),(R u65 Z231 65)⟩,⟨Z1105,Z4749,Z1105,Z1105⟩,⟨(R u102 Z1983 102),Z5757,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u124 Z2674 124),(R Z6972 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z392,Z3827,(R (R (R Z7659 u30 30) u64 64) u128 128),Z392⟩,⟨Z1218,Z4937,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7176 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z602,Z4116,(R (R Z7807 u64 64) u128 128),Z602⟩,⟨(R u27 Z1415 27),(R Z5237 u90 90),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2314 109),(R Z6590 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3113 45),(R Z7299 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,Z7419,(R u1 Z100 1)⟩,⟨Z989,Z4584,Z989,Z989⟩,⟨(R u43 Z1804 43),Z5476,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2550 113),(R Z6901 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3680,(R Z7569 u30 30),(R u102 Z292 102)⟩,⟨Z1131,Z4795,Z1131,Z1131⟩,⟨Z2017,Z5785,Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R Z7689 u92 92),(R u65 Z434 65)⟩,⟨(R u87 Z1234 87),(R Z4981 u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2205,(R Z6312 u92 92),Z2205,Z2205⟩,⟨Z2885,Z7198,Z2885,Z2885⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4230,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1560,Z5279,Z1560,Z1560⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6721 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3189,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z164,Z3498,(R (R Z7443 u64 64) u128 128),Z164⟩,⟨Z1005,Z4660,Z1005,Z1005⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z6924 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3724,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),(R Z4834 u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2058,Z5858,Z2058,Z2058⟩,⟨Z2775,(R (R Z7036 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z483,(R Z3998 u90 90),(R (R Z7735 u30 30) u92 92),Z483⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5025,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u107 Z2233 107),(R Z6458 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2956,Z7230,Z2956,Z2956⟩⟩,⟨⟨Z774,Z4308,Z774,Z774⟩,⟨(R u29 Z1588 29),Z5312,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7338 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R (R Z7365 u16 16) u30 30),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4430 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5377,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3574,(R (R Z7485 u64 64) u128 128),Z191⟩,⟨Z1042,Z4719,Z1042,Z1042⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5639 u90 90),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u124 Z2662 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z380,Z3795,(R (R Z7643 u30 30) u92 92),Z380⟩,⟨(R u87 Z1195 87),Z4900,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u102 Z2087 102),Z6072,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u87 Z2828 87),(R Z7138 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4072 u90 90),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z559 u91 91)⟩,⟨(R u27 Z1365 27),Z5204,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6556 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3037 107),(R (R Z7271 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z922,(R Z4468 u90 90),Z922,Z922⟩,⟨(R Z1756 u38 38),(R Z5439 u90 90),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2521 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3633,(R Z7531 u30 30),Z244⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨(R u102 Z1987 102),Z5769,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u49 Z2687 49),Z6976,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z396,Z3842,Z7664,Z396⟩,⟨(R Z1222 u23 23),Z4948,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2155,(R (R Z6254 u16 16) u92 92),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z7180 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z613,Z4194,(R (R Z7817 u64 64) u128 128),Z613⟩,⟨(R u27 Z1421 27),(R Z5242 u90 90),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2320 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3137 109),(R Z7304 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R Z7424 u92 92),(R u65 Z118 65)⟩,⟨Z993,Z4598,Z993,Z993⟩,⟨(R u107 Z1827 107),Z5488,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6907 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3690,Z7574,Z315⟩,⟨Z1135,Z4803,Z1135,Z1135⟩,⟨Z2032,Z5803,Z2032,Z2032⟩,⟨Z2745,(R Z7004 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R Z7697 u30 30),(R u65 Z446 65)⟩,⟨Z1239,(R Z4986 u90 90),Z1239,Z1239⟩,⟨(R u43 Z2213 43),Z6320,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),(R Z7205 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4238,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5292,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2356 109),Z6727,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3203,(R (R Z7323 u16 16) u30 30),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z172,Z3506,(R Z7451 u92 92),Z172⟩,⟨Z1009,Z4676,Z1009,Z1009⟩,⟨Z1869,(R Z5612 u90 90),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6930 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,Z3739,(R Z7601 u30 30),Z348⟩,⟨(R u87 Z1179 87),Z4861,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2068,Z5865,Z2068,Z2068⟩,⟨(R u102 Z2780 102),(R Z7055 u16 16),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z507 u78 78),Z4024,(R Z7744 u92 92),(R Z507 u78 78)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5042,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u60 60),(R Z7238 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z809,Z4331,Z809,Z809⟩,⟨Z1608,Z5321,Z1608,Z1608⟩,⟨(R Z2457 u16 16),(R Z6774 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3252,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3252,Z3252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39946 ok39946)
