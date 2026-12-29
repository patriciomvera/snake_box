import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32053 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 217471) (lf 8385997225615396) (lf 4650039322884967428)) (node (lf 15966585309320) (lf 26862442524) (lf 15966585309320) (lf 15966585309320)) (node (lf 102985) (lf 8740317266225206) (lf 102985) (lf 102985)) (node (lf 121453) (lf 31180527720) (lf 121453) (lf 121453))) (node (node (lf 13766483841668) (lf 24470383660) (lf 16240641863722) (lf 13766483841668)) (node (lf 17064489) (lf 14589757511710) (lf 17064489) (lf 17064489)) (node (lf 15187876425) (lf 8742245438120020) (lf 15187876425) (lf 15187876425)) (node (lf 125557) (lf 13494555543614) (lf 125557) (lf 125557))) (node (node (lf 41759383) (lf 26222837824) (lf 8600953629495346) (lf 41759383)) (node (lf 16929599868054) (lf 12529518537768) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473561) (lf 15349719267364) (lf 25473561) (lf 25473561)) (node (lf 62017) (lf 11289873106964) (lf 62017) (lf 62017))) (node (node (lf 25812090008) (lf 20426283032) (lf 25812090008) (lf 25812090008)) (node (lf 8740695583) (lf 28479367212) (lf 8740695583) (lf 8740695583)) (node (lf 30726757) (lf 21510516744) (lf 30726757) (lf 30726757)) (node (lf 213313) (lf 15965240741926) (lf 213313) (lf 213313)))) (node (node (node (lf 68101) (lf 26216517660) (lf 6697971986495524) (lf 68101)) (node (lf 8199099941) (lf 33317477404) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701663940) (lf 14593518774330) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524813913294) (lf 16789600790564) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 72330) (lf 33328787500) (lf 8315767530480688) (lf 72330)) (node (lf 15449482771) (lf 8456777481874462) (lf 15449482771) (lf 15449482771)) (node (lf 58963) (lf 28366149680) (lf 58963) (lf 58963)) (node (lf 61043) (lf 16799532902510) (lf 61043) (lf 61043))) (node (node (lf 21649239701) (lf 27700019278) (lf 16248963387448) (lf 21649239701)) (node (lf 8739115545) (lf 14591099705384) (lf 8739115545) (lf 8739115545)) (node (lf 12182188888462362) (lf 28364533802) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 215313) (lf 12114506833940) (lf 215313) (lf 215313))) (node (node (lf 30644978820) (lf 6768201681630232) (lf 30644978820) (lf 30644978820)) (node (lf 25954186911) (lf 14593515615278) (lf 25954186911) (lf 25954186911)) (node (lf 29150759) (lf 6274518809596936) (lf 29150759) (lf 29150759)) (node (lf 212301) (lf 16378899782704) (lf 212301) (lf 212301)))) (node (node (node (lf 10228231) (lf 42778652) (lf 6626366559638566) (lf 10228231)) (node (lf 14911036967) (lf 14594320924700) (lf 14911036967) (lf 14911036967)) (node (lf 11688645606021706) (lf 17068231530560) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 29678185) (lf 16378089233450) (lf 29678185) (lf 29678185))) (node (node (lf 12852745) (lf 33337176110) (lf 8175854674803760) (lf 12852745)) (node (lf 30696997) (lf 13765126950942) (lf 30696997) (lf 30696997)) (node (lf 45651) (lf 29967806478) (lf 45651) (lf 45651)) (node (lf 33484559065) (lf 6626775655276558) (lf 33484559065) (lf 33484559065))) (node (node (lf 7616011) (lf 11565283686424) (lf 8319482677219408) (lf 7616011)) (node (lf 25685227179) (lf 33317477420) (lf 25685227179) (lf 25685227179)) (node (lf 25475661) (lf 16247773255728) (lf 25475661) (lf 25475661)) (node (lf 210207) (lf 15962810118164) (lf 210207) (lf 210207))) (node (node (lf 5513169417) (lf 14588955371544) (lf 5513169417) (lf 5513169417)) (node (lf 25953657505) (lf 27674057774) (lf 25953657505) (lf 25953657505)) (node (lf 6489413298764681256) (lf 8386818101245960) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 221527) (lf 14318926078012) (lf 221527) (lf 221527)))) (node (node (node (lf 19141125) (lf 14590448019486) (lf 8177090283216934) (lf 19141125)) (node (lf 5444222897855679502) (lf 17070915889180) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7825252091006094) (lf 8458432386473032) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408720081) (lf 16791479838770) (lf 32408720081) (lf 32408720081))) (node (node (lf 11416121877) (lf 13426116558906) (lf 15966836650034) (lf 11416121877)) (node (lf 7664854567) (lf 12804386478120) (lf 7664854567) (lf 7664854567)) (node (lf 126675) (lf 22053692964) (lf 126675) (lf 126675)) (node (lf 64346845) (lf 7331837491841038) (lf 64346845) (lf 64346845))) (node (node (lf 19657937923086) (lf 8736602387921944) (lf 19657937923086) (lf 19657937923086)) (node (lf 17070651) (lf 13769684058156) (lf 17070651) (lf 17070651)) (node (lf 120551) (lf 10189308700680) (lf 120551) (lf 120551)) (node (lf 214325) (lf 11704364717092) (lf 214325) (lf 214325))) (node (node (lf 14105727497) (lf 17063668104220) (lf 14105727497) (lf 14105727497)) (node (lf 30791799493) (lf 7472305472045110) (lf 30791799493) (lf 30791799493)) (node (lf 8460291869348008) (lf 12939162581012) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 204137) (lf 8174203796737060) (lf 204137) (lf 204137))))) (node (node (node (node (lf 83589) (lf 13422886408216) (lf 6697284791723044) (lf 83589)) (node (lf 7931188747) (lf 25188380) (lf 7931188747) (lf 7931188747)) (node (lf 5912387943877872708) (lf 13219123986490) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 63298277) (lf 11429481565220) (lf 63298277) (lf 63298277))) (node (node (lf 40704651) (lf 25812566060) (lf 8175716430542890) (lf 40704651)) (node (lf 32397157033) (lf 12528165346334) (lf 32397157033) (lf 32397157033)) (node (lf 29663821) (lf 15348101308424) (lf 29663821) (lf 29663821)) (node (lf 13096848487663700) (lf 16380773588030) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 48049811) (lf 17068653080640) (lf 13494268229688) (lf 48049811)) (node (lf 14970393) (lf 12804396446760) (lf 14970393) (lf 14970393)) (node (lf 56994505) (lf 16247770109988) (lf 56994505) (lf 56994505)) (node (lf 31777377) (lf 8385170444404756) (lf 31777377) (lf 31777377))) (node (node (lf 22051) (lf 12802238995480) (lf 22051) (lf 22051)) (node (lf 17071647) (lf 33317503020) (lf 17071647) (lf 17071647)) (node (lf 64344805) (lf 16789062871048) (lf 64344805) (lf 64344805)) (node (lf 220481) (lf 12117486886954) (lf 220481) (lf 220481)))) (node (node (node (lf 39129733) (lf 51141660) (lf 8316453114640420) (lf 39129733)) (node (lf 14642600485) (lf 24447577116) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701662856) (lf 17067426234426) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32139496654) (lf 14315968045094) (lf 32139496654) (lf 32139496654))) (node (node (lf 12336655) (lf 26220194862) (lf 13080339181616) (lf 12336655)) (node (lf 16655125669538) (lf 7471889933956126) (lf 16655125669538) (lf 16655125669538)) (node (lf 108179) (lf 28369295420) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 11428945218574) (lf 65400563) (lf 65400563))) (node (node (lf 29167530645) (lf 28505325652) (lf 16799526607928) (lf 29167530645)) (node (lf 95803) (lf 14591102855208) (lf 95803) (lf 95803)) (node (lf 128733) (lf 16795916888106) (lf 128733) (lf 128733)) (node (lf 211225) (lf 8315626333429780) (lf 211225) (lf 211225))) (node (node (lf 5299825683971458054) (lf 8738526533284888) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25819968670) (lf 25789759534) (lf 25819968670) (lf 25819968670)) (node (lf 61198023) (lf 6626774849970184) (lf 61198023) (lf 61198023)) (node (lf 210255) (lf 13080633310258) (lf 210255) (lf 210255)))) (node (node (node (lf 37556871) (lf 33337176092) (lf 7330466323521574) (lf 37556871)) (node (lf 8468059687) (lf 14595394670620) (lf 8468059687) (lf 8468059687)) (node (lf 14919441935) (lf 8739906291539008) (lf 14919441935) (lf 14919441935)) (node (lf 29678129) (lf 12942920677424) (lf 29678129) (lf 29678129))) (node (node (lf 36519812104) (lf 13426115510326) (lf 8317829114798128) (lf 36519812104)) (node (lf 30702137) (lf 16513910216734) (lf 30702137) (lf 30702137)) (node (lf 42567) (lf 16385203297294) (lf 42567) (lf 42567)) (node (lf 17144231350488) (lf 8597237945885710) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41760395) (lf 12802238986264) (lf 8601235755161704) (lf 41760395)) (node (lf 25416259227) (lf 24447577132) (lf 25416259227) (lf 25416259227)) (node (lf 24418845) (lf 16797529073712) (lf 24418845) (lf 24418845)) (node (lf 218399) (lf 6697969839011860) (lf 218399) (lf 218399))) (node (node (lf 14105727527) (lf 17062862831640) (lf 14105727527) (lf 14105727527)) (node (lf 25953919136) (lf 16521157978158) (lf 25953919136) (lf 25953919136)) (node (lf 33481412297) (lf 19095646222) (lf 33481412297) (lf 33481412297)) (node (lf 218459) (lf 16243339876414) (lf 218459) (lf 218459)))) (node (node (node (lf 9808654857) (lf 16518888349726) (lf 6626779413372970) (lf 9808654857)) (node (lf 15179472429) (lf 11566090047518) (lf 15179472429) (lf 15179472429)) (node (lf 107089) (lf 14596199980108) (lf 107089) (lf 107089)) (node (lf 16593399697616) (lf 27954028600) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 28628560517) (lf 14594750326842) (lf 6697973865543730) (lf 28628560517)) (node (lf 5588619561984091174) (lf 14591099689000) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 114327) (lf 29980442686) (lf 114327) (lf 114327)) (node (lf 33618516188) (lf 11703824700436) (lf 33618516188) (lf 33618516188))) (node (node (lf 21650814607) (lf 11565293129752) (lf 21650814607) (lf 21650814607)) (node (lf 8202770973) (lf 16518473613356) (lf 8202770973) (lf 8202770973)) (node (lf 124651) (lf 18826162184) (lf 124651) (lf 124651)) (node (lf 213303) (lf 12941315307556) (lf 213303) (lf 213303))) (node (node (lf 31317118629) (lf 12804386476060) (lf 31317118629) (lf 31317118629)) (node (lf 15694935983236) (lf 7472855227863094) (lf 15694935983236) (lf 15694935983236)) (node (lf 29152811) (lf 16375136443412) (lf 29152811) (lf 29152811)) (node (lf 205711) (lf 6626366291203108) (lf 205711) (lf 205711))))) (node (node (node (node (lf 83591) (lf 13425302336536) (lf 12941289091108) (lf 83591)) (node (lf 25009407114) (lf 24979725340) (lf 25009407114) (lf 25009407114)) (node (lf 31325523653) (lf 7472855764734010) (lf 31325523653) (lf 31325523653)) (node (lf 29679151) (lf 22048436260) (lf 29679151) (lf 29679151))) (node (node (lf 44899979) (lf 42768428) (lf 8598066337709098) (lf 44899979)) (node (lf 32262677160) (lf 21231590430) (lf 32262677160) (lf 32262677160)) (node (lf 29672017) (lf 29969422356) (lf 29672017) (lf 29672017)) (node (lf 65399525) (lf 15970872643664) (lf 65399525) (lf 65399525))) (node (node (lf 78361) (lf 16519569137736) (lf 16380497262648) (lf 78361)) (node (lf 7664849433) (lf 13216708067368) (lf 7664849433) (lf 7664849433)) (node (lf 56988313) (lf 16797525927972) (lf 56988313) (lf 56988313)) (node (lf 206083) (lf 6696458010512404) (lf 206083) (lf 206083))) (node (node (lf 87715) (lf 17062862806040) (lf 87715) (lf 87715)) (node (lf 8471207455) (lf 24447577134) (lf 8471207455) (lf 8471207455)) (node (lf 62245573) (lf 6625950216243208) (lf 62245573) (lf 62245573)) (node (lf 206149) (lf 15965777612842) (lf 206149) (lf 206149)))) (node (node (node (lf 43326085) (lf 26221245468) (lf 8386959298296868) (lf 43326085)) (node (lf 10562741395806762) (lf 17066889341980) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 61710027) (lf 7472856570040384) (lf 61710027) (lf 61710027)) (node (lf 15195757137) (lf 12254920598570) (lf 15195757137) (lf 15195757137))) (node (node (lf 27824823947) (lf 26222821422) (lf 16378886647856) (lf 27824823947)) (node (lf 16020019) (lf 7050089782607902) (lf 16020019) (lf 16020019)) (node (lf 6128983214411523140) (lf 31730767980) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64868023) (lf 14315163262990) (lf 64868023) (lf 64868023))) (node (node (lf 7610840062175368) (lf 32255041632) (lf 8387374836385852) (lf 7610840062175368)) (node (lf 8471209515) (lf 17065010315304) (lf 8471209515) (lf 8471209515)) (node (lf 114331) (lf 28366106672) (lf 114331) (lf 114331)) (node (lf 218393) (lf 6626913899537428) (lf 218393) (lf 218393))) (node (node (lf 12529537205382) (lf 8457463871340568) (lf 12529537205382) (lf 12529537205382)) (node (lf 8740698681) (lf 16518473613358) (lf 8740698681) (lf 8740698681)) (node (lf 64868007) (lf 12250335175688) (lf 64868007) (lf 64868007)) (node (lf 211285) (lf 16241729263666) (lf 211285) (lf 211285)))) (node (node (node (lf 39657095) (lf 13424767036446) (lf 6626916315456550) (lf 39657095)) (node (lf 14914706987) (lf 28476217372) (lf 14914706987) (lf 14914706987)) (node (lf 11759150178276366) (lf 16518473629760) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 15194169905) (lf 15966577676336) (lf 15194169905) (lf 15194169905))) (node (node (lf 36528218120) (lf 24470405174) (lf 8389847126954032) (lf 36528218120)) (node (lf 16009749) (lf 8739901728136222) (lf 16009749) (lf 16009749)) (node (lf 60951) (lf 15346493835284) (lf 60951) (lf 60951)) (node (lf 128755) (lf 6697969033705486) (lf 128755) (lf 128755))) (node (node (lf 12803069781130) (lf 14588952197144) (lf 12803069781130) (lf 12803069781130)) (node (lf 25145726619) (lf 17066889341996) (lf 25145726619) (lf 25145726619)) (node (lf 24202299093072) (lf 31197024312) (lf 24202299093072) (lf 24202299093072)) (node (lf 208167) (lf 8388194101403668) (lf 208167) (lf 208167))) (node (node (lf 7663276581) (lf 21218475036) (lf 7663276581) (lf 7663276581)) (node (lf 101059) (lf 17074673999918) (lf 101059) (lf 101059)) (node (lf 32407669417) (lf 16236892182542) (lf 32407669417) (lf 32407669417)) (node (lf 215393) (lf 16383194750032) (lf 215393) (lf 215393)))) (node (node (node (lf 22722974341) (lf 13424769657896) (lf 8597104265027626) (lf 22722974341)) (node (lf 15183667759) (lf 6766965536346142) (lf 15183667759) (lf 15183667759)) (node (lf 21274189) (lf 16521157978188) (lf 21274189) (lf 21274189)) (node (lf 16593130201264) (lf 32785885240) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 14588969297028) (lf 17068651507770) (lf 6909217538604082) (lf 14588969297028)) (node (lf 25683650215) (lf 12529507523624) (lf 25683650215) (lf 25683650215)) (node (lf 8670640303869078) (lf 15347303339044) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17212680288444) (lf 12940775290900) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 25677344399) (lf 20413175832) (lf 25677344399) (lf 25677344399)) (node (lf 16013853) (lf 26868748332) (lf 16013853) (lf 16013853)) (node (lf 124579) (lf 16786378516488) (lf 124579) (lf 124579)) (node (lf 205113) (lf 15964972306468) (lf 205113) (lf 205113))) (node (node (lf 23800924809) (lf 14591099686940) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 24452831286) (lf 20746823) (lf 20746823)) (node (lf 62248651) (lf 22859028522) (lf 62248651) (lf 62248651)) (node (lf 215971) (lf 8596691142857764) (lf 215971) (lf 215971))))) (node (node (node (node (lf 99979) (lf 14594741413912) (lf 15964957601828) (lf 99979)) (node (lf 16105366963338) (lf 27669322780) (lf 16105366963338) (lf 16105366963338)) (node (lf 31329718981) (lf 14593515624506) (lf 31329718981) (lf 31329718981)) (node (lf 29138479) (lf 14315699609636) (lf 29138479) (lf 29138479))) (node (node (lf 7118946179815563) (lf 28505319468) (lf 6626917657633840) (lf 7118946179815563)) (node (lf 14444051) (lf 6767927609027614) (lf 14444051) (lf 14444051)) (node (lf 63021774) (lf 28363003940) (lf 63021774) (lf 63021774)) (node (lf 17075377129684) (lf 16248971778152) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9857679021583380) (lf 28505319500) (lf 16243326221368) (lf 9857679021583380)) (node (lf 31752761) (lf 8738940997632040) (lf 31752761) (lf 31752761)) (node (lf 47643) (lf 15349988228134) (lf 47643) (lf 47643)) (node (lf 206089) (lf 6696732888421396) (lf 206089) (lf 206089))) (node (node (lf 30780246661) (lf 7471614250740760) (lf 30780246661) (lf 30780246661)) (node (lf 16543279) (lf 17066889341998) (lf 16543279) (lf 16543279)) (node (lf 60132005) (lf 6626087655197704) (lf 60132005) (lf 60132005)) (node (lf 213321) (lf 23664291888) (lf 213321) (lf 213321)))) (node (node (node (lf 51726981) (lf 51157020) (lf 8600951750447140) (lf 51726981)) (node (lf 6589011471) (lf 16517668303900) (lf 6589011471) (lf 6589011471)) (node (lf 14649955909) (lf 14182002497600) (lf 14649955909) (lf 14649955909)) (node (lf 15195755057) (lf 13491871189034) (lf 15195755057) (lf 15195755057))) (node (node (lf 27686409350) (lf 28505319470) (lf 7331292299425840) (lf 27686409350)) (node (lf 16016933) (lf 8457464676646942) (lf 16016933) (lf 16016933)) (node (lf 8600134121530564) (lf 29972569102) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31779385) (lf 6626088460504078) (lf 31779385) (lf 31779385))) (node (node (lf 14864921995400) (lf 33317503043) (lf 8319479992864828) (lf 14864921995400)) (node (lf 5660817894048289818) (lf 25786604588) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128667) (lf 14525357128752) (lf 128667) (lf 128667)) (node (lf 215325) (lf 8597238751192084) (lf 215325) (lf 215325))) (node (node (lf 15829951136902) (lf 14588952221720) (lf 15829951136902) (lf 15829951136902)) (node (lf 11263474171670576) (lf 28476217390) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 6489413298765219880) (lf 16785836371976) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 218453) (lf 27959271480) (lf 218453) (lf 218453)))) (node (node (node (lf 52252295) (lf 13426109218846) (lf 7331290957248550) (lf 52252295)) (node (lf 14910508559) (lf 14596199980060) (lf 14910508559) (lf 14910508559)) (node (lf 32132931215) (lf 14595394672712) (lf 32132931215) (lf 32132931215)) (node (lf 32409246385) (lf 23927484466) (lf 32409246385) (lf 32409246385))) (node (node (lf 47001235) (lf 16517131437622) (lf 12943168139314) (lf 47001235)) (node (lf 10844766130430996) (lf 16513910226974) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 111303) (lf 29969379348) (lf 111303) (lf 111303)) (node (lf 65918651) (lf 8386818906552334) (lf 65918651) (lf 65918651))) (node (node (lf 19528695167514) (lf 10878089968664) (lf 19528695167514) (lf 19528695167514)) (node (lf 8809175004828826) (lf 14593515615276) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 120549) (lf 16797532743742) (lf 120549) (lf 120549)) (node (lf 210223) (lf 8390118246766612) (lf 210223) (lf 210223))) (node (node (lf 14107824677) (lf 14177439071260) (lf 14107824677) (lf 14107824677)) (node (lf 11428729413) (lf 12806275494966) (lf 11428729413) (lf 11428729413)) (node (lf 32407655081) (lf 11702211990548) (lf 32407655081) (lf 32407655081)) (node (lf 197987) (lf 6203878945082404) (lf 197987) (lf 197987)))) (node (node (node (lf 13764332424324) (lf 13770111881256) (lf 8315766725174314) (lf 13764332424324)) (node (lf 15179471401) (lf 12803044300830) (lf 15179471401) (lf 15179471401)) (node (lf 15192072783) (lf 16520352677966) (lf 15192072783) (lf 15192072783)) (node (lf 64349875) (lf 15968188289084) (lf 64349875) (lf 64349875))) (node (node (lf 8139287) (lf 14182435036224) (lf 8386961177345074) (lf 8139287)) (node (lf 33199842983) (lf 22573767720) (lf 33199842983) (lf 33199842983)) (node (lf 31765077) (lf 15348377084964) (lf 31765077) (lf 31765077)) (node (lf 56895) (lf 16789066016788) (lf 56895) (lf 56895))) (node (node (lf 7824008820894862) (lf 13764315338776) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740697655) (lf 25204780) (lf 8740697655) (lf 8740697655)) (node (lf 28627557) (lf 11291504691208) (lf 28627557) (lf 28627557)) (node (lf 217403) (lf 12116950016038) (lf 217403) (lf 217403))) (node (node (lf 12117354301576) (lf 12081180) (lf 12117354301576) (lf 12117354301576)) (node (lf 60661447) (lf 14180665039926) (lf 60661447) (lf 60661447)) (node (lf 62772907) (lf 25274947644) (lf 62772907) (lf 62772907)) (node (lf 210303) (lf 6697147352768548) (lf 210303) (lf 210303)))))) (node (node (node (node (node (lf 69253) (lf 221567) (lf 8597103459721252) (lf 69253)) (node (lf 87595) (lf 19945500) (lf 87595) (lf 87595)) (node (lf 10890807817) (lf 16517131452470) (lf 10890807817) (lf 10890807817)) (node (lf 15195216429) (lf 31717398636) (lf 15195216429) (lf 15195216429))) (node (node (lf 11279883) (lf 26220194860) (lf 16790399774762) (lf 11279883)) (node (lf 29647401) (lf 21231589406) (lf 29647401) (lf 29647401)) (node (lf 21273161) (lf 17074673999968) (lf 21273161) (lf 21273161)) (node (lf 30729813) (lf 14319189270590) (lf 30729813) (lf 30729813))) (node (node (lf 40185479) (lf 16518487007296) (lf 8390122273298482) (lf 40185479)) (node (lf 16930540702870) (lf 8456778824051752) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765065) (lf 14525353983012) (lf 31765065) (lf 31765065)) (node (lf 57953) (lf 6625951826855956) (lf 57953) (lf 57953))) (node (node (lf 50414238) (lf 16513104893976) (lf 50414238) (lf 50414238)) (node (lf 17071671) (lf 16521157978156) (lf 17071671) (lf 17071671)) (node (lf 28625477) (lf 12940772145160) (lf 28625477) (lf 28625477)) (node (lf 215361) (lf 16240118650918) (lf 215361) (lf 215361)))) (node (node (node (lf 5509637) (lf 42752028) (lf 6909078220601380) (lf 5509637)) (node (lf 14641550885) (lf 12806265531420) (lf 14641550885) (lf 14641550885)) (node (lf 8177095005538440) (lf 8458842824288314) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32275027174) (lf 12116944773158) (lf 32275027174) (lf 32275027174))) (node (node (lf 37033092) (lf 33317488172) (lf 8386136275182640) (lf 37033092)) (node (lf 25146779283) (lf 8738252460682270) (lf 25146779283) (lf 25146779283)) (node (lf 109267) (lf 29976762416) (lf 109267) (lf 109267)) (node (lf 31254071) (lf 6624851509913614) (lf 31254071) (lf 31254071))) (node (node (lf 20574972553) (lf 16520374444110) (lf 16386402865208) (lf 20574972553)) (node (lf 16257413657) (lf 22573783080) (lf 16257413657) (lf 16257413657)) (node (lf 114397) (lf 29975146538) (lf 114397) (lf 114397)) (node (lf 216337) (lf 6626776460582932) (lf 216337) (lf 216337))) (node (node (lf 85543) (lf 12802243720216) (lf 85543) (lf 85543)) (node (lf 25954184863) (lf 24989692974) (lf 25954184863) (lf 25954184863)) (node (lf 27037223) (lf 6626362533106696) (lf 27037223) (lf 27037223)) (node (lf 215373) (lf 16791216646192) (lf 215373) (lf 215373)))) (node (node (node (lf 18616839) (lf 51167260) (lf 12116922753062) (lf 18616839)) (node (lf 8468585999) (lf 25795002396) (lf 8468585999) (lf 8468585999)) (node (lf 11688645605233732) (lf 7473268886903872) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 15195230801) (lf 16790406096938) (lf 15195230801) (lf 15195230801))) (node (node (lf 21241353) (lf 12806293058614) (lf 8316592164207664) (lf 21241353)) (node (lf 30696981) (lf 8458014432464926) (lf 30696981) (lf 30696981)) (node (lf 45639) (lf 15349981936654) (lf 45639) (lf 45639)) (node (lf 17144231350488) (lf 6697144399978510) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 15481371) (lf 20412643352) (lf 8389851421921360) (lf 15481371)) (node (lf 25416263339) (lf 12806265531436) (lf 25416263339) (lf 25416263339)) (node (lf 25475613) (lf 16383601597488) (lf 25475613) (lf 25475613)) (node (lf 213279) (lf 16237689073684) (lf 213279) (lf 213279))) (node (node (lf 14103629349) (lf 8458838260885528) (lf 14103629349) (lf 14103629349)) (node (lf 13288409751712) (lf 16520352668718) (lf 13288409751712) (lf 13288409751712)) (node (lf 33483510503) (lf 8386955540200456) (lf 33483510503) (lf 33483510503)) (node (lf 210267) (lf 15968193531964) (lf 210267) (lf 210267)))) (node (node (node (lf 10760713) (lf 14594742986782) (lf 8601226896791590) (lf 10760713)) (node (lf 90673) (lf 32241664028) (lf 90673) (lf 90673)) (node (lf 8389164252632206) (lf 14595397822536) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408720049) (lf 25269663800) (lf 32408720049) (lf 32408720049))) (node (node (lf 22295061) (lf 26221254714) (lf 16241715605554) (lf 22295061)) (node (lf 8470687271) (lf 13216704911400) (lf 8470687271) (lf 8470687271)) (node (lf 108183) (lf 29973626916) (lf 108183) (lf 108183)) (node (lf 64346813) (lf 8388193296097294) (lf 64346813) (lf 64346813))) (node (node (lf 19662099985430) (lf 11565284741144) (lf 19662099985430) (lf 19662099985430)) (node (lf 8740173341) (lf 25789759532) (lf 8740173341) (lf 8740173341)) (node (lf 124647) (lf 21511606280) (lf 124647) (lf 124647)) (node (lf 219445) (lf 12116681580580) (lf 219445) (lf 219445))) (node (node (lf 14107824649) (lf 22560133148) (lf 14107824649) (lf 14107824649)) (node (lf 28641168005) (lf 13218592358454) (lf 28641168005) (lf 28641168005)) (node (lf 120427) (lf 13076601535508) (lf 120427) (lf 120427)) (node (lf 207209) (lf 6204153822991396) (lf 207209) (lf 207209))))) (node (node (node (node (lf 99973) (lf 21917358104) (lf 8315765919867940) (lf 99973)) (node (lf 14376787499) (lf 32241637404) (lf 14376787499) (lf 14376787499)) (node (lf 5912387942937561096) (lf 13219129229370) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 32274502884) (lf 11704359474212) (lf 32274502884) (lf 32274502884))) (node (node (lf 44898955) (lf 26222821420) (lf 8316453919946794) (lf 44898955)) (node (lf 50422440) (lf 12803044301854) (lf 50422440) (lf 50422440)) (node (lf 15192072777) (lf 29966233608) (lf 15192072777) (lf 15192072777)) (node (lf 65399539) (lf 16793090451518) (lf 65399539) (lf 65399539))) (node (node (lf 41758343) (lf 26894702664) (lf 14318905096248) (lf 41758343)) (node (lf 31748663) (lf 8457053701960744) (lf 31748663) (lf 31748663)) (node (lf 65385173) (lf 16383598451748) (lf 65385173) (lf 65385173)) (node (lf 29672001) (lf 8596276678510612) (lf 29672001) (lf 29672001))) (node (node (lf 26147) (lf 14588952206360) (lf 26147) (lf 26147)) (node (lf 8471211567) (lf 17074673999916) (lf 8471211567) (lf 8471211567)) (node (lf 61196997) (lf 5851894024521736) (lf 61196997) (lf 61196997)) (node (lf 222127) (lf 22858985514) (lf 222127) (lf 222127)))) (node (node (node (lf 43324037) (lf 24470383644) (lf 8386821859342372) (lf 43324037)) (node (lf 14645748269) (lf 14592978742300) (lf 14645748269) (lf 14645748269)) (node (lf 104011) (lf 8742241948459066) (lf 104011) (lf 104011)) (node (lf 123505) (lf 16240113408038) (lf 123505) (lf 123505))) (node (node (lf 20725263) (lf 25007256622) (lf 14317294481456) (lf 20725263)) (node (lf 16654588003474) (lf 12803054269470) (lf 16654588003474) (lf 16654588003474)) (node (lf 109141) (lf 29979908156) (lf 109141) (lf 109141)) (node (lf 65400551) (lf 11703823127566) (lf 65400551) (lf 65400551))) (node (node (lf 29165431433) (lf 16521171361876) (lf 8316593774820412) (lf 29165431433)) (node (lf 16525326907) (lf 8458840408369192) (lf 16525326907) (lf 16525326907)) (node (lf 113307) (lf 16797527500842) (lf 113307) (lf 113307)) (node (lf 213273) (lf 8385995078131732) (lf 213273) (lf 213273))) (node (node (lf 24606232199) (lf 13214560583704) (lf 24606232199) (lf 24606232199)) (node (lf 25819966622) (lf 14182002491438) (lf 25819966622) (lf 25819966622)) (node (lf 61197991) (lf 6697143594672136) (lf 61197991) (lf 61197991)) (node (lf 213327) (lf 13492950173746) (lf 213327) (lf 213327)))) (node (node (node (lf 39654023) (lf 26213898270) (lf 8174891259944998) (lf 39654023)) (node (lf 6319525391) (lf 26868748316) (lf 6319525391) (lf 6319525391)) (node (lf 14918915599) (lf 14594324080704) (lf 14918915599) (lf 14918915599)) (node (lf 15195218481) (lf 13080359631920) (lf 15195218481) (lf 15195218481))) (node (node (lf 36528200712) (lf 13770115551286) (lf 8388197859500080) (lf 36528200712)) (node (lf 14961173) (lf 17063668127774) (lf 14961173) (lf 14961173)) (node (lf 61011) (lf 28361959444) (lf 61011) (lf 61011)) (node (lf 33484820696) (lf 12938336301070) (lf 33484820696) (lf 33484820696))) (node (node (lf 49102491) (lf 13214557419544) (lf 49102491) (lf 49102491)) (node (lf 33738290859) (lf 14592978742316) (lf 33738290859) (lf 33738290859)) (node (lf 113365) (lf 15349991373874) (lf 113365) (lf 113365)) (node (lf 220447) (lf 8597925945964564) (lf 220447) (lf 220447))) (node (node (lf 7661178377) (lf 8742237385056280) (lf 7661178377) (lf 7661178377)) (node (lf 25953394848) (lf 17070915889198) (lf 25953394848) (lf 25953394848)) (node (lf 33481412265) (lf 12938357274638) (lf 33481412265) (lf 33481412265)) (node (lf 207763) (lf 16793095694398) (lf 207763) (lf 207763)))) (node (node (node (lf 4758337233296296964) (lf 17068644167710) (lf 6697148158074922) (lf 4758337233296296964)) (node (lf 8737021481) (lf 11566090571806) (lf 8737021481) (lf 8737021481)) (node (lf 10892384841) (lf 27674057804) (lf 10892384841) (lf 10892384841)) (node (lf 16593399697584) (lf 31175266360) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 20440228996) (lf 25007276090) (lf 8316454993688626) (lf 20440228996)) (node (lf 5588619561984091158) (lf 22573766696) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126663) (lf 28374548560) (lf 126663) (lf 126663)) (node (lf 33618516156) (lf 12116141563924) (lf 33618516156) (lf 33618516156))) (node (node (lf 25677872795) (lf 7470652178059288) (lf 25677872795) (lf 25677872795)) (node (lf 17070637) (lf 17068231524396) (lf 17070637) (lf 17070637)) (node (lf 120515) (lf 12938087790600) (lf 120515) (lf 120515)) (node (lf 214327) (lf 13078754262052) (lf 214327) (lf 214327))) (node (node (lf 23800925833) (lf 13216704909340) (lf 23800925833) (lf 23800925833)) (node (lf 8036632260609156) (lf 13768348176438) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28087851) (lf 16787453306900) (lf 28087851) (lf 28087851)) (node (lf 209263) (lf 6696735035905060) (lf 209263) (lf 209263))))) (node (node (node (node (lf 99975) (lf 13216056901656) (lf 13078728568868) (lf 99975)) (node (lf 31455794850) (lf 25786604572) (lf 31455794850) (lf 31455794850)) (node (lf 31327621831) (lf 13768885047354) (lf 31327621831) (lf 31327621831)) (node (lf 29152847) (lf 12941310064676) (lf 29152847) (lf 29152847))) (node (node (lf 53288587) (lf 51157036) (lf 8600952555753514) (lf 53288587)) (node (lf 32262677160) (lf 16513910201374) (lf 32262677160) (lf 32262677160)) (node (lf 32401366729) (lf 42014803) (lf 32401366729) (lf 32401366729)) (node (lf 65399509) (lf 16245750552656) (lf 65399509) (lf 65399509))) (node (node (lf 7656974857) (lf 17069324955720) (lf 16792815695928) (lf 7656974857)) (node (lf 16255315481) (lf 7472303592996904) (lf 16255315481) (lf 16255315481)) (node (lf 65385113) (lf 14523475451942) (lf 65385113) (lf 65385113)) (node (lf 208131) (lf 6204151675507732) (lf 208131) (lf 208131))) (node (node (lf 91811) (lf 6556820569615384) (lf 91811) (lf 91811)) (node (lf 16545327) (lf 14592978742318) (lf 16545327) (lf 16545327)) (node (lf 62245541) (lf 8174062599686152) (lf 62245541) (lf 62245541)) (node (lf 209221) (lf 16240655521834) (lf 209221) (lf 209221)))) (node (node (node (lf 51714693) (lf 25812566044) (lf 8598065532402724) (lf 51714693)) (node (lf 10562741395806756) (lf 14181197181980) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 54367883) (lf 13769690353728) (lf 54367883) (lf 54367883)) (node (lf 15195757105) (lf 22853742634) (lf 15195757105) (lf 15195757105))) (node (node (lf 27824823943) (lf 26894700590) (lf 16791205081136) (lf 27824823943)) (node (lf 14968357) (lf 13215365890078) (lf 14968357) (lf 14968357)) (node (lf 6128138514200037396) (lf 31733913708) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17075645566134) (lf 16239308625934) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 14864921996436) (lf 32263430240) (lf 8177093236006972) (lf 14864921996436)) (node (lf 5658706694147429402) (lf 8742239532539944) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108235) (lf 29976719408) (lf 108235) (lf 108235)) (node (lf 220441) (lf 6697282644239380) (lf 220441) (lf 220441))) (node (node (lf 15829951401634) (lf 8738938850148376) (lf 15829951401634) (lf 15829951401634)) (node (lf 17071673) (lf 17068231524398) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 6697281033626632) (lf 60657319) (lf 60657319)) (node (lf 212309) (lf 16791485081650) (lf 212309) (lf 212309)))) (node (node (node (lf 43851399) (lf 12803741611038) (lf 12941557526566) (lf 43851399)) (node (lf 14910510607) (lf 25204764) (lf 14910510607) (lf 14910510607)) (node (lf 11759150178274318) (lf 17068231540800) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 29663793) (lf 16241455585328) (lf 29663793) (lf 29663793))) (node (node (lf 4938833749578622995) (lf 26220216374) (lf 8600953361059888) (lf 4938833749578622995)) (node (lf 30702117) (lf 14589760677918) (lf 30702117) (lf 30702117)) (node (lf 12041175985327126) (lf 14522665423892) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 128747) (lf 6909075267811342) (lf 128747) (lf 128747))) (node (node (lf 19524392072212) (lf 20426274840) (lf 19524392072212) (lf 19524392072212)) (node (lf 6697975103968410) (lf 13219120837676) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 52837) (lf 31733897272) (lf 52837) (lf 52837)) (node (lf 199979) (lf 8319474624155668) (lf 199979) (lf 199979))) (node (node (lf 6587435529) (lf 12528165338140) (lf 6587435529) (lf 6587435529)) (node (lf 102083) (lf 6768205708162102) (lf 102083) (lf 102083)) (node (lf 33481411241) (lf 16374331137038) (lf 33481411241) (lf 33481411241)) (node (lf 217441) (lf 16248977021032) (lf 217441) (lf 217441)))) (node (node (node (lf 27017941637) (lf 12804414010408) (lf 12254898578474) (lf 27017941637)) (node (lf 29647407) (lf 11566103679006) (lf 29647407) (lf 29647407)) (node (lf 13040393801) (lf 17070915889228) (lf 13040393801) (lf 13040393801)) (node (lf 124531) (lf 13081970244668) (lf 124531) (lf 124531))) (node (node (lf 28493292676) (lf 13770118172736) (lf 7331430006815794) (lf 28493292676)) (node (lf 25683650199) (lf 12804386479144) (lf 25683650199) (lf 25683650199)) (node (lf 111193) (lf 14523474927652) (lf 111193) (lf 111193)) (node (lf 32811104444) (lf 13078214245396) (lf 32811104444) (lf 32811104444))) (node (node (lf 7821947101064334) (lf 12527360038936) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50690747) (lf 16519547359276) (lf 50690747) (lf 50690747)) (node (lf 100003) (lf 11014210853896) (lf 100003) (lf 100003)) (node (lf 210235) (lf 16239850215460) (lf 210235) (lf 210235))) (node (node (lf 31319216805) (lf 22573764636) (lf 31319216805) (lf 31319216805)) (node (lf 5876288089845695494) (lf 16517131442230) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62248619) (lf 23664334896) (lf 62248619) (lf 62248619)) (node (lf 199555) (lf 6274934884556836) (lf 199555) (lf 199555))))) (node (node (node (node (lf 83603) (lf 26212352024) (lf 16239836557348) (lf 83603)) (node (lf 6588487205) (lf 28476202012) (lf 6588487205) (lf 6588487205)) (node (lf 31325522569) (lf 24989702202) (lf 31325522569) (lf 31325522569)) (node (lf 6597218146260130862) (lf 15964967063588) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 37033092) (lf 42778668) (lf 6697286402335792) (lf 37033092)) (node (lf 30174771) (lf 12528171117598) (lf 30174771) (lf 30174771)) (node (lf 32267148488) (lf 29973616676) (lf 32267148488) (lf 32267148488)) (node (lf 126583) (lf 16798727596136) (lf 126583) (lf 126583))) (node (node (lf 5047131659050690568) (lf 51167308) (lf 16380765699128) (lf 5047131659050690568)) (node (lf 14963225) (lf 13766463885352) (lf 14963225) (lf 14963225)) (node (lf 63051) (lf 14523476500522) (lf 63051) (lf 63051)) (node (lf 208137) (lf 8315214016566292) (lf 208137) (lf 208137))) (node (node (lf 22591915140) (lf 12527371054104) (lf 22591915140) (lf 22591915140)) (node (lf 16543263) (lf 13219120837678) (lf 16543263) (lf 16543263)) (node (lf 118375) (lf 6696456399899656) (lf 118375) (lf 118375)) (node (lf 214345) (lf 12942925920304) (lf 214345) (lf 214345)))) (node (node (node (lf 6907426824589445) (lf 27700010012) (lf 8601226628356132) (lf 6907426824589445)) (node (lf 14911036971) (lf 17067426214940) (lf 14911036971) (lf 14911036971)) (node (lf 14651005509) (lf 14594320930880) (lf 14651005509) (lf 14651005509)) (node (lf 29679185) (lf 14316504916010) (lf 29679185) (lf 29679185))) (node (node (lf 27690344074) (lf 42778670) (lf 8175717235849264) (lf 27690344074)) (node (lf 16016917) (lf 8738939655454750) (lf 16016917) (lf 16016917)) (node (lf 7755433910044820) (lf 15346492262414) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16271069753) (lf 6696457205206030) (lf 16271069753) (lf 16271069753))) (node (node (lf 79387) (lf 33337176160) (lf 8389848737566780) (lf 79387)) (node (lf 5660817756472759322) (lf 28476202028) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 8811378329097370) (lf 15349990849584) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 217373) (lf 12939141607444) (lf 217373) (lf 217373))) (node (node (lf 86569) (lf 20426299416) (lf 86569) (lf 86569)) (node (lf 25954187953) (lf 25204782) (lf 25954187953) (lf 25954187953)) (node (lf 6489131342348980264) (lf 6909074462504968) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 221525) (lf 31180509240) (lf 221525) (lf 221525)))) (node (node (node (lf 70153) (lf 13770109259806) (lf 8175715893671974) (lf 70153)) (node (lf 14914706959) (lf 16520352668700) (lf 14914706959) (lf 14914706959)) (node (lf 27836386959) (lf 26868750408) (lf 27836386959) (lf 27836386959)) (node (lf 32409244369) (lf 12943189112882) (lf 32409244369) (lf 32409244369))) (node (node (lf 47003283) (lf 16518894641206) (lf 13080607617074) (lf 47003283)) (node (lf 10844766128850964) (lf 17063668138014) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 126681) (lf 15349715073044) (lf 126681) (lf 126681)) (node (lf 65923821) (lf 6909212706765838) (lf 65923821) (lf 65923821))) (node (node (lf 9998691925767188) (lf 6414433812757528) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8809037429298330) (lf 24989692972) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 124645) (lf 16247781644368) (lf 124645) (lf 124645)) (node (lf 216367) (lf 8601224480872468) (lf 216367) (lf 216367))) (node (node (lf 14103628297) (lf 14589757504540) (lf 14103628297) (lf 14103628297)) (node (lf 11428727301) (lf 8457055581008950) (lf 11428727301) (lf 11428727301)) (node (lf 33481396905) (lf 12114528854036) (lf 33481396905) (lf 33481396905)) (node (lf 207203) (lf 11429459545124) (lf 207203) (lf 207203)))) (node (node (node (lf 13766479907972) (lf 22591356968) (lf 8597241703982122) (lf 13766479907972)) (node (lf 17064493) (lf 13215362734110) (lf 17064493) (lf 17064493)) (node (lf 25469519) (lf 17070110589006) (lf 25469519) (lf 25469519)) (node (lf 64874163) (lf 16243066198076) (lf 64874163) (lf 64874163))) (node (node (lf 14430743) (lf 14594341644352) (lf 8598067411450930) (lf 14430743)) (node (lf 13081309170838) (lf 17065010289704) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374361) (lf 28362960932) (lf 23374361) (lf 23374361)) (node (lf 26267245665342) (lf 5992633124538388) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 7824008685366414) (lf 20421040152) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697631) (lf 32241653804) (lf 8740697631) (lf 8740697631)) (node (lf 30724709) (lf 11428943645704) (lf 30724709) (lf 30724709)) (node (lf 219451) (lf 12254388970534) (lf 219451) (lf 219451))) (node (node (lf 15966585310372) (lf 24441804828) (lf 15966585310372) (lf 15966585310372)) (node (lf 54365831) (lf 8458429970553910) (lf 54365831) (lf 54365831)) (node (lf 65918635) (lf 25543383102) (lf 65918635) (lf 65918635)) (node (lf 211867) (lf 7330466055086116) (lf 211867) (lf 211867)))))) (node (node (node (node (node (lf 71301) (lf 205185) (lf 12254093272100) (lf 71301)) (node (lf 7931189803) (lf 27669321756) (lf 7931189803) (lf 7931189803)) (node (lf 14112033289) (lf 17066889363510) (lf 14112033289) (lf 14112033289)) (node (lf 12814822679300172) (lf 31985834094) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 19682827) (lf 25007256620) (lf 6697972791801898) (lf 19682827)) (node (lf 29655601) (lf 16513910200350) (lf 29655601) (lf 29655601)) (node (lf 15192072781) (lf 15343537888264) (lf 15192072781) (lf 15192072781)) (node (lf 31779413) (lf 15968456724542) (lf 31779413) (lf 31779413))) (node (node (lf 48050839) (lf 16518897262656) (lf 8601228507404338) (lf 48050839)) (node (lf 17068599) (lf 7049678807921704) (lf 17068599) (lf 17068599)) (node (lf 23368217) (lf 15349987703844) (lf 23368217) (lf 23368217)) (node (lf 57921) (lf 6696320571557908) (lf 57921) (lf 57921))) (node (node (lf 50414232) (lf 17062862805016) (lf 50414232) (lf 50414232)) (node (lf 8740691487) (lf 17070915889196) (lf 8740691487) (lf 8740691487)) (node (lf 30722629) (lf 15964429144072) (lf 30722629) (lf 30722629)) (node (lf 217409) (lf 16377557605414) (lf 217409) (lf 217409)))) (node (node (node (lf 18092549) (lf 51140636) (lf 7331290688813092) (lf 18092549)) (node (lf 14645746219) (lf 13218583964700) (lf 14645746219) (lf 14645746219)) (node (lf 8177644761352328) (lf 8740317803096122) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32275027150) (lf 22316871718) (lf 32275027150) (lf 32275027150))) (node (node (lf 72324) (lf 33337176108) (lf 8597242509288496) (lf 72324)) (node (lf 32664022707) (lf 6768202486936606) (lf 32664022707) (lf 32664022707)) (node (lf 108227) (lf 55384120) (lf 108227) (lf 108227)) (node (lf 61031) (lf 6695220254615566) (lf 61031) (lf 61031))) (node (node (lf 21649239689) (lf 17070130262094) (lf 16386939738168) (lf 21649239689)) (node (lf 16255308313) (lf 16515252394024) (lf 16255308313) (lf 16255308313)) (node (lf 113363) (lf 15349720840234) (lf 113363) (lf 113363)) (node (lf 220433) (lf 6697145205284884) (lf 220433) (lf 220433))) (node (node (lf 7394316839) (lf 7471889128649752) (lf 7394316839) (lf 7394316839)) (node (lf 25684700831) (lf 16517668303918) (lf 25684700831) (lf 25684700831)) (node (lf 62771943) (lf 6696731277808648) (lf 62771943) (lf 62771943)) (node (lf 216397) (lf 23932727346) (lf 216397) (lf 216397)))) (node (node (node (lf 10231303) (lf 32255041564) (lf 6626778876502054) (lf 10231303)) (node (lf 14914708015) (lf 16518473613340) (lf 14914708015) (lf 14914708015)) (node (lf 11688645606021700) (lf 14182007217216) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15195230769) (lf 12255725904944) (lf 15195230769) (lf 15195230769))) (node (node (lf 21258767) (lf 13425310200886) (lf 8598067143015472) (lf 21258767)) (node (lf 16020005) (lf 14589757528094) (lf 16020005) (lf 16020005)) (node (lf 61017) (lf 15352397864974) (lf 61017) (lf 61017)) (node (lf 33484826856) (lf 6626913094231054) (lf 33484826856) (lf 33484826856))) (node (node (lf 15482395) (lf 20413167640) (lf 8390126299830352) (lf 15482395)) (node (lf 25416263323) (lf 13218583964716) (lf 25416263323) (lf 25416263323)) (node (lf 24422989) (lf 16385212210224) (lf 24422989) (lf 24422989)) (node (lf 215327) (lf 16375128551444) (lf 215327) (lf 215327))) (node (node (lf 7663276583) (lf 8740313239693336) (lf 7663276583) (lf 7663276583)) (node (lf 25953925296) (lf 17070110579758) (lf 25953925296) (lf 25953925296)) (node (lf 32407670473) (lf 21512132622) (lf 32407670473) (lf 32407670473)) (node (lf 212315) (lf 16380510395452) (lf 212315) (lf 212315)))) (node (node (node (lf 19149321) (lf 21918957598) (lf 6274935689863210) (lf 19149321)) (node (lf 8737021485) (lf 33317503004) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252630158) (lf 16519547371592) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408707761) (lf 25538100280) (lf 32408707761) (lf 32408707761))) (node (node (lf 22297109) (lf 14182433463354) (lf 16379155083314) (lf 22297109)) (node (lf 8470160935) (lf 13766462822440) (lf 8470160935) (lf 8470160935)) (node (lf 114375) (lf 29977296946) (lf 114375) (lf 114375)) (node (lf 64338621) (lf 11291507836948) (lf 64338621) (lf 64338621))) (node (node (lf 19662099985422) (lf 6555858496933912) (lf 19662099985422) (lf 19662099985422)) (node (lf 16021037) (lf 14594320924716) (lf 16021037) (lf 16021037)) (node (lf 118467) (lf 11288820336648) (lf 118467) (lf 118467)) (node (lf 220469) (lf 12254120535076) (lf 220469) (lf 220469))) (node (node (lf 23800925861) (lf 22560657436) (lf 23800925861) (lf 23800925861)) (node (lf 15696547384002) (lf 8457467897872438) (lf 15696547384002) (lf 15696547384002)) (node (lf 29153899) (lf 14313552125972) (lf 29153899) (lf 29153899)) (node (lf 209257) (lf 6274522567693348) (lf 209257) (lf 209257))))) (node (node (node (node (lf 71303) (lf 26212325400) (lf 8386134664569892) (lf 71303)) (node (lf 5372023466279846922) (lf 33317476380) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5912387943877872648) (lf 8457468434743354) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 122479) (lf 12116676337700) (lf 122479) (lf 122479))) (node (node (lf 53287563) (lf 26886311980) (lf 8386822664648746) (lf 53287563)) (node (lf 63005352) (lf 13215362735134) (lf 63005352) (lf 63005352)) (node (lf 25469513) (lf 15972884860936) (lf 25469513) (lf 25469513)) (node (lf 33484564181) (lf 14319994576964) (lf 33484564181) (lf 33484564181))) (node (node (lf 48053911) (lf 14183106911304) (lf 15968178829368) (lf 48053911)) (node (lf 8739122729) (lf 8738528680768552) (lf 8739122729) (lf 8739122729)) (node (lf 56994457) (lf 16385209064484) (lf 56994457) (lf 56994457)) (node (lf 26404414603328) (lf 11427312061460) (lf 26404414603328) (lf 26404414603328))) (node (node (lf 84643) (lf 20426284056) (lf 84643) (lf 84643)) (node (lf 8471211551) (lf 12806265531438) (lf 8471211551) (lf 8471211551)) (node (lf 61196965) (lf 6203737748031496) (lf 61196965) (lf 61196965)) (node (lf 198981) (lf 12942120613930) (lf 198981) (lf 198981)))) (node (node (node (lf 51712645) (lf 26220194844) (lf 8597928093448228) (lf 51712645)) (node (lf 14645746213) (lf 24452819996) (lf 14645746213) (lf 14645746213)) (node (lf 20748875) (lf 13769685110848) (lf 20748875) (lf 20748875)) (node (lf 15195757161) (lf 16377552362534) (lf 15195757161) (lf 15195757161))) (node (node (lf 20733455) (lf 26221245486) (lf 15966568214576) (lf 20733455)) (node (lf 16655124874386) (lf 8457052359783454) (lf 16655124874386) (lf 16655124874386)) (node (lf 11967695381) (lf 28369819710) (lf 11967695381) (lf 11967695381)) (node (lf 65400503) (lf 12116139991054) (lf 65400503) (lf 65400503))) (node (node (lf 29167530633) (lf 16521179750484) (lf 8386962519522364) (lf 29167530633)) (node (lf 8202774043) (lf 8740315387177000) (lf 8202774043) (lf 8202774043)) (node (lf 114379) (lf 14523746509872) (lf 114379) (lf 114379)) (node (lf 214297) (lf 8597101312237588) (lf 214297) (lf 214297))) (node (node (lf 31052354215) (lf 7472301445513240) (lf 31052354215) (lf 31052354215)) (node (lf 25684438174) (lf 14594320924718) (lf 25684438174) (lf 25684438174)) (node (lf 62770887) (lf 8174887233413128) (lf 62770887) (lf 62770887)) (node (lf 216399) (lf 14317583900722) (lf 216399) (lf 216399)))) (node (node (node (lf 43848327) (lf 26213899294) (lf 8385997494050854) (lf 43848327)) (node (lf 14910510631) (lf 16519547359260) (lf 14910510631) (lf 14910510631)) (node (lf 11759150178276422) (lf 8458843629594688) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 29676113) (lf 13492676495408) (lf 29676113) (lf 29676113))) (node (node (lf 36528218126) (lf 26220206134) (lf 8599304093605936) (lf 36528218126)) (node (lf 30700069) (lf 14177443814430) (lf 30700069) (lf 30700069)) (node (lf 42519) (lf 29972572180) (lf 42519) (lf 42519)) (node (lf 33484296408) (lf 13075775778830) (lf 33484296408) (lf 33484296408))) (node (node (lf 49100435) (lf 13764315330584) (lf 49100435) (lf 49100435)) (node (lf 25684698795) (lf 24452820012) (lf 25684698795) (lf 25684698795)) (node (lf 114383) (lf 16246163167282) (lf 114383) (lf 114383)) (node (lf 197927) (lf 8316588406111252) (lf 197927) (lf 197927))) (node (node (lf 14107824679) (lf 11566088993820) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 32241664046) (lf 35395) (lf 35395)) (node (lf 33483510501) (lf 13075796229134) (lf 33483510501) (lf 33483510501)) (node (lf 211297) (lf 14319999819844) (lf 211297) (lf 211297)))) (node (node (node (lf 22722974343) (lf 22591330344) (lf 8174891796815914) (lf 22722974343)) (node (lf 12869161) (lf 6415121812836382) (lf 12869161) (lf 12869161)) (node (lf 13040393805) (lf 16520352668748) (lf 13040393805) (lf 13040393805)) (node (lf 16593399685296) (lf 31712139320) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 14588969297028) (lf 26221264954) (lf 8386823738390578) (lf 14588969297028)) (node (lf 5588619149531696150) (lf 16515252377640) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 102039) (lf 15346766466084) (lf 102039) (lf 102039)) (node (lf 33618507964) (lf 12253580518420) (lf 33618507964) (lf 33618507964))) (node (node (lf 25677872783) (lf 11565298372632) (lf 25677872783) (lf 25677872783)) (node (lf 17070621) (lf 26863505452) (lf 17070621) (lf 17070621)) (node (lf 120483) (lf 14312477335560) (lf 120483) (lf 120483)) (node (lf 219447) (lf 13491071125540) (lf 219447) (lf 219447))) (node (node (lf 31319216807) (lf 13766462820380) (lf 31319216807) (lf 31319216807)) (node (lf 15696546595972) (lf 8458017653690422) (lf 15696546595972) (lf 15696546595972)) (node (lf 62773995) (lf 22053722148) (lf 62773995) (lf 62773995)) (node (lf 218023) (lf 8174478674646052) (lf 218023) (lf 218023))))) (node (node (node (node (lf 75403) (lf 13426107645976) (lf 13491047002148) (lf 75403)) (node (lf 31451858058) (lf 26862443548) (lf 31451858058) (lf 31451858058)) (node (lf 31325523593) (lf 8458018190561338) (lf 31325523593) (lf 31325523593)) (node (lf 29152815) (lf 13078749019172) (lf 29152815) (lf 29152815))) (node (node (lf 44906123) (lf 27700010028) (lf 8601227433662506) (lf 44906123)) (node (lf 91699) (lf 17063668112414) (lf 91699) (lf 91699)) (node (lf 32267148488) (lf 58540172) (lf 32267148488) (lf 32267148488)) (node (lf 33484557013) (lf 16383189507152) (lf 33484557013) (lf 33484557013))) (node (node (lf 9855475836790792) (lf 27700010060) (lf 14319173532728) (lf 9855475836790792)) (node (lf 17068585) (lf 13216713310248) (lf 17068585) (lf 17068585)) (node (lf 47691) (lf 15348109172774) (lf 47691) (lf 47691)) (node (lf 222127) (lf 6274520420209684) (lf 222127) (lf 222127))) (node (node (lf 84517) (lf 6767926803721240) (lf 84517) (lf 84517)) (node (lf 16545311) (lf 24452820014) (lf 16545311) (lf 16545311)) (node (lf 64342725) (lf 5992768952880136) (lf 64342725) (lf 64342725)) (node (lf 206151) (lf 16790411339818) (lf 206151) (lf 206151)))) (node (node (node (lf 43330181) (lf 26222821404) (lf 8598477849266212) (lf 43330181)) (node (lf 6589011495) (lf 14593515615260) (lf 6589011495) (lf 6589011495)) (node (lf 16108059722890) (lf 8458018995867712) (lf 16108059722890) (lf 16108059722890)) (node (lf 29679209) (lf 12942115371050) (lf 29679209) (lf 29679209))) (node (node (lf 21243958406) (lf 51157038) (lf 6697973597108272) (lf 21243958406)) (node (lf 14968341) (lf 7261196016713758) (lf 14968341) (lf 14968341)) (node (lf 6128983214411523092) (lf 32002349166) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 127609) (lf 16376747580430) (lf 127609) (lf 127609))) (node (node (lf 14863981684872) (lf 33317503011) (lf 8317830725410876) (lf 14863981684872)) (node (lf 5660817894048293930) (lf 24441805868) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128715) (lf 14525088692272) (lf 128715) (lf 128715)) (node (lf 211229) (lf 8315763772384276) (lf 211229) (lf 211229))) (node (node (lf 15828072088710) (lf 7472851201331224) (lf 15828072088710) (lf 15828072088710)) (node (lf 17070649) (lf 14595394670638) (lf 17070649) (lf 17070649)) (node (lf 8671741968485542) (lf 12937530994696) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 214357) (lf 25274906680) (lf 214357) (lf 214357)))) (node (node (node (lf 52240007) (lf 13425303909406) (lf 15965226037286) (lf 52240007)) (node (lf 8468057615) (lf 32241653788) (lf 8468057615) (lf 8468057615)) (node (lf 32132931275) (lf 8742242753765440) (lf 32132931275) (lf 32132931275)) (node (lf 32409246441) (lf 16378894539824) (lf 32409246441) (lf 32409246441))) (node (node (lf 40708755) (lf 16517131430947) (lf 8390122004863024) (lf 40708755)) (node (lf 30702101) (lf 8458839066191902) (lf 30702101) (lf 30702101)) (node (lf 111315) (lf 15348104454164) (lf 111315) (lf 111315)) (node (lf 128699) (lf 7331287736023054) (lf 128699) (lf 128699))) (node (node (lf 19528687039508) (lf 16513104885784) (lf 19528687039508) (lf 19528687039508)) (node (lf 8809175004832938) (lf 13768878748716) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 6381115388755739682) (lf 16247776401468) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 216365) (lf 8389843368857620) (lf 216365) (lf 216365))) (node (node (lf 14105727525) (lf 12803044293660) (lf 14105727525) (lf 14105727525)) (node (lf 104131) (lf 12806270252086) (lf 104131) (lf 104131)) (node (lf 33483510473) (lf 21513705492) (lf 33483510473) (lf 33483510473)) (node (lf 220075) (lf 16798732839016) (lf 220075) (lf 220075)))) (node (node (node (lf 27022144137) (lf 13216730873896) (lf 6626916852327466) (lf 27022144137)) (node (lf 8737020457) (lf 8737290388000798) (lf 8737020457) (lf 8737020457)) (node (lf 15187877449) (lf 32241664076) (lf 15187877449) (lf 15187877449)) (node (lf 30729779) (lf 13494287108156) (lf 30729779) (lf 30729779))) (node (node (lf 28494080644) (lf 25812572224) (lf 8175854943239218) (lf 28494080644)) (node (lf 33201942195) (lf 13216704912424) (lf 33201942195) (lf 33201942195)) (node (lf 25473621) (lf 15348108648484) (lf 25473621) (lf 25473621)) (node (lf 63087) (lf 15964432289812) (lf 63087) (lf 63087))) (node (node (lf 7824008820896918) (lf 12802238994456) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50428602) (lf 17069305270316) (lf 50428602) (lf 50428602)) (node (lf 8530729332999330) (lf 6624438387743752) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 212283) (lf 16789606033444) (lf 212283) (lf 212283))) (node (node (lf 31317117577) (lf 16515252375580) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 17066889353270) (lf 54366919) (lf 54366919)) (node (lf 65920747) (lf 23932770354) (lf 65920747) (lf 65920747)) (node (lf 201607) (lf 12116654317604) (lf 201607) (lf 201607))))) (node (node (node (node (lf 99987) (lf 17068642594840) (lf 16377276035108) (lf 99987)) (node (lf 8200149547) (lf 25189404) (lf 8200149547) (lf 8200149547)) (node (lf 31327621769) (lf 16517668313146) (lf 31327621769) (lf 31327621769)) (node (lf 32409245391) (lf 16239844972580) (lf 32409245391) (lf 32409245391))) (node (node (lf 37033092) (lf 51167276) (lf 7330605104653360) (lf 37033092)) (node (lf 15492627) (lf 7471615056047134) (lf 15492627) (lf 15492627)) (node (lf 63021768) (lf 28364576810) (lf 63021768) (lf 63021768)) (node (lf 31780467) (lf 16386947603564) (lf 31780467) (lf 31780467))) (node (node (lf 9857679021583368) (lf 33337176140) (lf 16793084132408) (lf 9857679021583368)) (node (lf 31748649) (lf 7472853348814888) (lf 31748649) (lf 31748649)) (node (lf 38427) (lf 15348110221354) (lf 38427) (lf 38427)) (node (lf 211217) (lf 8596688995374100) (lf 211217) (lf 211217))) (node (node (lf 30645766818) (lf 8456776676568088) (lf 30645766818) (lf 30645766818)) (node (lf 16539167) (lf 13768878748718) (lf 16539167) (lf 16539167)) (node (lf 29151847) (lf 8174200038640648) (lf 29151847) (lf 29151847)) (node (lf 216393) (lf 15966582919216) (lf 216393) (lf 216393)))) (node (node (node (lf 3936775) (lf 28496930844) (lf 8601364067310628) (lf 3936775)) (node (lf 8468586023) (lf 13769684058140) (lf 8468586023) (lf 8468586023)) (node (lf 11687544482993220) (lf 25795008576) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29679153) (lf 15965772369962) (lf 29679153) (lf 29679153))) (node (node (lf 27690344070) (lf 51167278) (lf 8316454725253168) (lf 27690344070)) (node (lf 30702131) (lf 7261745772531742) (lf 30702131) (lf 30702131)) (node (lf 8600134121530516) (lf 14523469160462) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31773241) (lf 8385307078052878) (lf 31773241) (lf 31773241))) (node (node (lf 8141339) (lf 17074693664880) (lf 8390123615475772) (lf 8141339)) (node (lf 5660817893911712794) (lf 25189420) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 113245) (lf 15352406777904) (lf 113245) (lf 113245)) (node (lf 218397) (lf 13076581085204) (lf 218397) (lf 218397))) (node (node (lf 6587436581) (lf 16513104910360) (lf 6587436581) (lf 6587436581)) (node (lf 25954187937) (lf 32241653806) (lf 25954187937) (lf 25954187937)) (node (lf 6489412817325690920) (lf 7331286930716680) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 210263) (lf 31717382200) (lf 210263) (lf 210263)))) (node (node (node (lf 6558215) (lf 26213914654) (lf 8316453383075878) (lf 6558215)) (node (lf 5444221935647476750) (lf 28479367196) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 32132404879) (lf 16519547361352) (lf 32132404879) (lf 32132404879)) (node (lf 32409244337) (lf 13080628067378) (lf 32409244337) (lf 32409244337))) (node (node (lf 76309) (lf 17068650459190) (lf 13492926050354) (lf 76309)) (node (lf 10844766130423828) (lf 8742238190362654) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 111255) (lf 16246155302932) (lf 111255) (lf 111255)) (node (lf 65923773) (lf 8386956345506830) (lf 65923773) (lf 65923773))) (node (node (lf 19528695167508) (lf 7469964983286808) (lf 19528695167508) (lf 19528695167508)) (node (lf 8809174868251802) (lf 16517668303916) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 117443) (lf 16385220598864) (lf 117443) (lf 117443)) (node (lf 201009) (lf 8601361919826964) (lf 201009) (lf 201009))) (node (node (lf 7663276553) (lf 21231582236) (lf 7663276553) (lf 7663276553)) (node (lf 5840188786643076100) (lf 8738530559816758) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8742248285587656) (lf 12251967808532) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 199017) (lf 6626091413294116) (lf 199017) (lf 199017)))) (node (node (node (lf 7048439726935172) (lf 26216546344) (lf 13079533875242) (lf 7048439726935172)) (node (lf 15183667757) (lf 13765120645150) (lf 15183667757) (lf 15183667757)) (node (lf 29663823) (lf 16521157984340) (lf 29663823) (lf 29663823)) (node (lf 65922739) (lf 16380505152572) (lf 65922739) (lf 65922739))) (node (node (lf 14433815) (lf 14594751899712) (lf 8319478650687538) (lf 14433815)) (node (lf 16930540709030) (lf 6556822717099048) (lf 16930540709030) (lf 16930540709030)) (node (lf 25473609) (lf 29973573668) (lf 25473609) (lf 25473609)) (node (lf 62065) (lf 6203739358644244) (lf 62065) (lf 62065))) (node (node (lf 25946308249) (lf 14176633772056) (lf 25946308249) (lf 25946308249)) (node (lf 17071675) (lf 33317492780) (lf 17071675) (lf 17071675)) (node (lf 27576901) (lf 11703821554696) (lf 27576901) (lf 27576901)) (node (lf 209815) (lf 22322114598) (lf 209815) (lf 209815))) (node (node (lf 15965644998792) (lf 24979724316) (lf 15965644998792) (lf 15965644998792)) (node (lf 60657287) (lf 14592981903414) (lf 60657287) (lf 60657287)) (node (lf 61707947) (lf 26348689476) (lf 61707947) (lf 61707947)) (node (lf 213375) (lf 8174890991509540) (lf 213375) (lf 213375)))))) (node (node (node (node (node (lf 75397) (lf 26212317208) (lf 6626916047021092) (lf 75397)) (node (lf 6320051723) (lf 28476200988) (lf 6320051723) (lf 6320051723)) (node (lf 14114132489) (lf 8742241411588150) (lf 14114132489) (lf 14114132489)) (node (lf 63298283) (lf 32791140468) (lf 63298283) (lf 63298283))) (node (node (lf 37558923) (lf 26221245484) (lf 6909079025907754) (lf 37558923)) (node (lf 5480322201191733288) (lf 17063668111390) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 25469517) (lf 15346490689544) (lf 25469517) (lf 25469517)) (node (lf 30722645) (lf 16243334633534) (lf 30722645) (lf 30722645))) (node (node (lf 41758355) (lf 17068242825280) (lf 13081949796408) (lf 41758355)) (node (lf 14970409) (lf 7471891276133416) (lf 14970409) (lf 14970409)) (node (lf 31765017) (lf 15972892200996) (lf 31765017) (lf 31765017)) (node (lf 49729) (lf 8314801699702804) (lf 49729) (lf 49729))) (node (node (lf 20003) (lf 12527360039960) (lf 20003) (lf 20003)) (node (lf 17071663) (lf 32241664044) (lf 17071663) (lf 17071663)) (node (lf 62247653) (lf 16239307053064) (lf 62247653) (lf 62247653)) (node (lf 219457) (lf 16789874468902) (lf 219457) (lf 219457)))) (node (node (node (lf 37032581) (lf 42753052) (lf 8175715625236516) (lf 37032581)) (node (lf 8200149541) (lf 13768341875740) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701663880) (lf 16517668323386) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32275025102) (lf 12941578500134) (lf 32275025102) (lf 32275025102))) (node (node (lf 73231) (lf 24470383662) (lf 12942899703856) (lf 73231)) (node (lf 12806297306258) (lf 12803049026590) (lf 12806297306258) (lf 12806297306258)) (node (lf 124627) (lf 58529848) (lf 124627) (lf 124627)) (node (lf 60983) (lf 11291506264078) (lf 60983) (lf 60983))) (node (node (lf 21649238665) (lf 28496937044) (lf 16799258171448) (lf 21649238665)) (node (lf 5624718865320136728) (lf 17065010305064) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 113355) (lf 15352405205034) (lf 113355) (lf 113355)) (node (lf 210195) (lf 8174888844025876) (lf 210195) (lf 210195))) (node (node (lf 5299825134215644166) (lf 12802248963096) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25819968694) (lf 17067426214958) (lf 25819968694) (lf 25819968694)) (node (lf 64869095) (lf 8385581150655496) (lf 64869095) (lf 64869095)) (node (lf 218445) (lf 12943194355762) (lf 218445) (lf 218445)))) (node (node (node (lf 18632199) (lf 32263430172) (lf 6697147621204006) (lf 18632199)) (node (lf 14911036943) (lf 17068231524380) (lf 14911036943) (lf 14911036943)) (node (lf 106063) (lf 8458431312731200) (lf 106063) (lf 106063)) (node (lf 29678161) (lf 23659049008) (lf 29678161) (lf 29678161))) (node (node (lf 21258761) (lf 13218609922102) (lf 8177091625394224) (lf 21258761)) (node (lf 16019989) (lf 21231605790) (lf 16019989) (lf 16019989)) (node (lf 45591) (lf 15972886433806) (lf 45591) (lf 45591)) (node (lf 33484826840) (lf 8386131711779854) (lf 33484826840) (lf 33484826840))) (node (node (lf 41760403) (lf 12527360030744) (lf 8390129521055848) (lf 41760403)) (node (lf 33738290867) (lf 13768341875756) (lf 33738290867) (lf 33738290867)) (node (lf 24422941) (lf 16795918460976) (lf 24422941) (lf 24422941)) (node (lf 217375) (lf 16787446984724) (lf 217375) (lf 217375))) (node (node (lf 6587436553) (lf 16513104920600) (lf 6587436553) (lf 6587436553)) (node (lf 25953925280) (lf 28479367214) (lf 25953925280) (lf 25953925280)) (node (lf 32407670441) (lf 11289089820686) (lf 32407670441) (lf 32407670441)) (node (lf 215387) (lf 16792827258940) (lf 215387) (lf 215387)))) (node (node (node (lf 19157513) (lf 26213924894) (lf 12117459623978) (lf 19157513)) (node (lf 12869165) (lf 17074673999900) (lf 12869165) (lf 12869165)) (node (lf 8389164117101710) (lf 17069305282632) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32407659185) (lf 26343409720) (lf 32407659185) (lf 32407659185))) (node (node (lf 28628560531) (lf 14593536337978) (lf 16791473516594) (lf 28628560531)) (node (lf 5586648824694721558) (lf 22568523816) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126687) (lf 58540088) (lf 126687) (lf 126687)) (node (lf 62241469) (lf 11428946791444) (lf 62241469) (lf 62241469))) (node (node (lf 19662099983374) (lf 6766964731039768) (lf 19662099983374) (lf 19662099983374)) (node (lf 16021021) (lf 25795002412) (lf 16021021) (lf 16021021)) (node (lf 118435) (lf 12113454063624) (lf 118435) (lf 118435)) (node (lf 210231) (lf 22053679140) (lf 210231) (lf 210231))) (node (node (lf 22726658697) (lf 12529507520540) (lf 22726658697) (lf 22726658697)) (node (lf 14595424355460) (lf 8738942876680246) (lf 14595424355460) (lf 14595424355460)) (node (lf 28628523) (lf 16237697488916) (lf 28628523) (lf 28628523)) (node (lf 200045) (lf 11704337454116) (lf 200045) (lf 200045))))) (node (node (node (node (lf 75399) (lf 21917359128) (lf 8597240898675748) (lf 75399)) (node (lf 31590274699) (lf 24441805852) (lf 31590274699) (lf 31590274699)) (node (lf 5912387943877871624) (lf 8738943413551162) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29679183) (lf 12254115292196) (lf 29679183) (lf 29679183))) (node (node (lf 40705675) (lf 26894700588) (lf 8316591358901290) (lf 40705675)) (node (lf 63013041) (lf 14589757512734) (lf 63013041) (lf 63013041)) (node (lf 29663817) (lf 28358809620) (lf 29663817) (lf 29663817)) (node (lf 64349909) (lf 16244139939908) (lf 64349909) (lf 64349909))) (node (node (lf 48049799) (lf 26894712904) (lf 16243057784888) (lf 48049799)) (node (lf 8739122713) (lf 7050091124785192) (lf 8739122713) (lf 8739122713)) (node (lf 65385161) (lf 16795915315236) (lf 65385161) (lf 65385161)) (node (lf 197891) (lf 6626089265810452) (lf 197891) (lf 197891))) (node (node (lf 85667) (lf 16513104895000) (lf 85667) (lf 85667)) (node (lf 16545335) (lf 13768341875758) (lf 16545335) (lf 16545335)) (node (lf 64346853) (lf 11288262494216) (lf 64346853) (lf 64346853)) (node (lf 200005) (lf 13491876431914) (lf 200005) (lf 200005)))) (node (node (node (lf 39131781) (lf 25007256604) (lf 8316590553594916) (lf 39131781)) (node (lf 10559441249522724) (lf 16517131430940) (lf 10559441249522724) (lf 10559441249522724)) (node (lf 5948486421909898250) (lf 7261750335934528) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 29679213) (lf 12117481644074) (lf 29679213) (lf 29679213))) (node (node (lf 10615537167) (lf 25812566062) (lf 16241447170096) (lf 10615537167)) (node (lf 8527424342803602) (lf 8738527338591262) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15725791765) (lf 29980432446) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 12940773718030) (lf 64874167) (lf 64874167))) (node (node (lf 11015690987656) (lf 17070935568468) (lf 8598068753628220) (lf 11015690987656)) (node (lf 16524801587) (lf 16515252404264) (lf 16524801587) (lf 16524801587)) (node (lf 128735) (lf 15348380230704) (lf 128735) (lf 128735)) (node (lf 217369) (lf 12251945788436) (lf 217369) (lf 217369))) (node (node (lf 31052353159) (lf 13214565826584) (lf 31052353159) (lf 31052353159)) (node (lf 98881) (lf 25795002414) (lf 98881) (lf 98881)) (node (lf 62770855) (lf 8385993467518984) (lf 62770855) (lf 62770855)) (node (lf 221519) (lf 15966851354674) (lf 221519) (lf 221519)))) (node (node (node (lf 52236935) (lf 12528863702046) (lf 12254361707558) (lf 52236935)) (node (lf 8468059663) (lf 17069305270300) (lf 8468059663) (lf 8468059663)) (node (lf 11757088458443790) (lf 8740318608402496) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 29676081) (lf 14317310222384) (lf 29676081) (lf 29676081))) (node (node (lf 18702447680520) (lf 14182432414774) (lf 8319478382252080) (lf 18702447680520)) (node (lf 30700053) (lf 8458426749328414) (lf 30700053) (lf 30700053)) (node (lf 36375) (lf 14521860114452) (lf 36375) (lf 36375)) (node (lf 63035) (lf 16374323245070) (lf 63035) (lf 63035))) (node (node (lf 49100427) (lf 20421031960) (lf 49100427) (lf 49100427)) (node (lf 25684698779) (lf 16517131430956) (lf 25684698779) (lf 25684698779)) (node (lf 114335) (lf 16247773780018) (lf 114335) (lf 114335)) (node (lf 200999) (lf 8598063384919060) (lf 200999) (lf 200999))) (node (node (lf 14103629321) (lf 21217950748) (lf 14103629321) (lf 14103629321)) (node (lf 36419) (lf 33317503022) (lf 36419) (lf 36419)) (node (lf 32407669449) (lf 14312746819598) (lf 32407669449) (lf 32407669449)) (node (lf 213345) (lf 16245755795536) (lf 213345) (lf 213345)))) (node (node (node (lf 27017941639) (lf 26216519720) (lf 8315629286219818) (lf 27017941639)) (node (lf 17064495) (lf 6555859302240286) (lf 17064495) (lf 17064495)) (node (lf 15187877453) (lf 28479367244) (lf 15187877453) (lf 15187877453)) (node (lf 16593398636720) (lf 31980575800) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 28494080658) (lf 16517681700922) (lf 8597929972496434) (lf 28494080658)) (node (lf 5588619561984085014) (lf 17065010288680) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126615) (lf 14522669618212) (lf 126615) (lf 126615)) (node (lf 33616410812) (lf 21513662484) (lf 33616410812) (lf 33616410812))) (node (node (lf 25677346447) (lf 8737289582694424) (lf 25677346447) (lf 25677346447)) (node (lf 8740166173) (lf 14595394670636) (lf 8740166173) (lf 8740166173)) (node (lf 124611) (lf 16236622698504) (lf 124611) (lf 124611)) (node (lf 201017) (lf 14315704852516) (lf 201017) (lf 201017))) (node (node (lf 31317118601) (lf 22568521756) (lf 31317118601) (lf 31317118601)) (node (lf 101959) (lf 14592978753590) (lf 101959) (lf 101959)) (node (lf 65919723) (lf 22322157606) (lf 65919723) (lf 65919723)) (node (lf 200053) (lf 8315216164049956) (lf 200053) (lf 200053))))) (node (node (node (node (lf 83595) (lf 14182424550424) (lf 14315683868708) (lf 83595)) (node (lf 16105366963338) (lf 19946524) (lf 16105366963338) (lf 16105366963338)) (node (lf 28104297097) (lf 8739493169369146) (lf 28104297097) (lf 28104297097)) (node (lf 29150767) (lf 13491065882660) (lf 29150767) (lf 29150767))) (node (node (lf 53302923) (lf 28496930860) (lf 12255703884848) (lf 53302923)) (node (lf 15494707) (lf 6556821374921758) (lf 15494707) (lf 15494707)) (node (lf 54893768) (lf 22048450084) (lf 54893768) (lf 54893768)) (node (lf 64342741) (lf 16795506370640) (lf 64342741) (lf 64342741))) (node (node (lf 9857674860046344) (lf 28496930892) (lf 15968447265848) (lf 9857674860046344)) (node (lf 17068569) (lf 8457466018824232) (lf 17068569) (lf 17068569)) (node (lf 63069) (lf 29974097958) (lf 63069) (lf 63069)) (node (lf 200969) (lf 11702189970452) (lf 200969) (lf 200969))) (node (node (lf 11817509) (lf 12527365811224) (lf 11817509) (lf 11817509)) (node (lf 8470158879) (lf 16517131430958) (lf 8470158879) (lf 8470158879)) (node (lf 64342693) (lf 6203875186985992) (lf 64342693) (lf 64342693)) (node (lf 209223) (lf 12255731147824) (lf 209223) (lf 209223)))) (node (node (node (lf 51718789) (lf 26894700572) (lf 8177090014781476) (lf 51718789)) (node (lf 8468586027) (lf 24989692956) (lf 8468586027) (lf 8468586027)) (node (lf 10891859525) (lf 8739493974675520) (lf 10891859525) (lf 10891859525)) (node (lf 15195755089) (lf 13079554325546) (lf 15195755089) (lf 15195755089))) (node (node (lf 14177456166022) (lf 27700010030) (lf 6909079831214128) (lf 14177456166022)) (node (lf 30700083) (lf 13215371132958) (lf 30700083) (lf 30700083)) (node (lf 32939281045) (lf 32804509812) (lf 32939281045) (lf 32939281045)) (node (lf 31779433) (lf 6203875992292366) (lf 31779433) (lf 31779433))) (node (node (lf 14864921996424) (lf 33328787552) (lf 8388199470112828) (lf 14864921996424)) (node (lf 5660817894048293914) (lf 24979725356) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 104091) (lf 15349722413104) (lf 104091) (lf 104091)) (node (lf 212253) (lf 8386132517086228) (lf 212253) (lf 212253))) (node (node (lf 8104935117636742) (lf 13764321644568) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17068593) (lf 26868748334) (lf 17068593) (lf 17068593)) (node (lf 119401) (lf 13074970472456) (lf 119401) (lf 119401)) (node (lf 217429) (lf 25543343160) (lf 217429) (lf 217429)))) (node (node (node (lf 43855495) (lf 13216058474526) (lf 6697972254930982) (lf 43855495)) (node (lf 14914706983) (lf 33317492764) (lf 14914706983) (lf 14914706983)) (node (lf 28105873039) (lf 14183076239432) (lf 28105873039) (lf 28105873039)) (node (lf 32409246417) (lf 16791211403312) (lf 32409246417) (lf 32409246417))) (node (node (lf 47000211) (lf 16517144830006) (lf 8601228238968880) (lf 47000211)) (node (lf 30689813) (lf 8740314044999710) (lf 30689813) (lf 30689813)) (node (lf 114393) (lf 28358766612) (lf 114393) (lf 114393)) (node (lf 65922747) (lf 8175712672446478) (lf 65922747) (lf 65922747))) (node (node (lf 9998691925767188) (lf 17062862796824) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8809175004832922) (lf 24984450092) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 118501) (lf 16385215880254) (lf 118501) (lf 118501)) (node (lf 219437) (lf 8600949602963476) (lf 219437) (lf 219437))) (node (node (lf 7661177353) (lf 13765120637980) (lf 7661177353) (lf 7661177353)) (node (lf 100933) (lf 7471893155181622) (lf 100933) (lf 100933)) (node (lf 33483510441) (lf 11289895127060) (lf 33483510441) (lf 33483510441)) (node (lf 221537) (lf 16386952846444) (lf 221537) (lf 221537)))) (node (node (node (lf 11565309168772) (lf 13426111840296) (lf 6697285597029418) (lf 11565309168772)) (node (lf 12868137) (lf 12528165345310) (lf 12868137) (lf 12868137)) (node (lf 21274185) (lf 33317503052) (lf 21274185) (lf 21274185)) (node (lf 64875251) (lf 14318920835132) (lf 64875251) (lf 64875251))) (node (node (lf 77335) (lf 26222827584) (lf 8316592432643122) (lf 77335)) (node (lf 24608853655) (lf 22568524840) (lf 24608853655) (lf 24608853655)) (node (lf 23374409) (lf 14523743364132) (lf 23374409) (lf 23374409)) (node (lf 63039) (lf 16239310198804) (lf 63039) (lf 63039))) (node (node (lf 7824008820896910) (lf 13214557427736) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 97855) (lf 28476217388) (lf 97855) (lf 97855)) (node (lf 117349) (lf 11015016163336) (lf 117349) (lf 117349)) (node (lf 215355) (lf 11704633152550) (lf 215355) (lf 215355))) (node (node (lf 31319216777) (lf 17065010286620) (lf 31319216777) (lf 31319216777)) (node (lf 60658375) (lf 7473267544726582) (lf 60658375) (lf 60658375)) (node (lf 62772939) (lf 42014776) (lf 62772939) (lf 62772939)) (node (lf 213919) (lf 6626778608066596) (lf 213919) (lf 213919))))) (node (node (node (node (lf 6836920372497540) (lf 26213891100) (lf 16789594468388) (lf 6836920372497540)) (node (lf 14642600491) (lf 32241638428) (lf 14642600491) (lf 14642600491)) (node (lf 31329718921) (lf 17067426224186) (lf 31329718921) (lf 31329718921)) (node (lf 32409243343) (lf 16377283927076) (lf 32409243343) (lf 32409243343))) (node (node (lf 37033092) (lf 33317476387) (lf 8175030041076784) (lf 37033092)) (node (lf 30176819) (lf 12528176360478) (lf 30176819) (lf 30176819)) (node (lf 43603) (lf 29975189546) (lf 43603) (lf 43603)) (node (lf 31780407) (lf 16799264467052) (lf 31780407) (lf 31780407))) (node (node (lf 9857679021582344) (lf 14596229081166) (lf 16795500060728) (lf 9857679021582344)) (node (lf 31748633) (lf 13766469128232) (lf 31748633) (lf 31748633)) (node (lf 63003) (lf 15348378657834) (lf 63003) (lf 63003)) (node (lf 213265) (lf 6274932737073172) (lf 213265) (lf 213265))) (node (node (lf 15690632610948) (lf 8738251655375896) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954186935) (lf 24984450094) (lf 25954186935) (lf 25954186935)) (node (lf 27577895) (lf 6204150064894984) (lf 27577895) (lf 27577895)) (node (lf 209227) (lf 16241460828208) (lf 209227) (lf 209227)))) (node (node (node (lf 6033927) (lf 28505319452) (lf 6204154091426854) (lf 6033927)) (node (lf 6589009423) (lf 25789759516) (lf 6589009423) (lf 6589009423)) (node (lf 11688643994620996) (lf 16518473619520) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 15195742769) (lf 16240650278954) (lf 15195742769) (lf 15195742769))) (node (node (lf 14177456166022) (lf 32263430190) (lf 8386823469955120) (lf 14177456166022)) (node (lf 13388309) (lf 7472852006637598) (lf 13388309) (lf 13388309)) (node (lf 8600133718083732) (lf 15348102881294) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33485089513) (lf 6626363338413070) (lf 33485089513) (lf 33485089513))) (node (node (lf 7616019) (lf 10878086297624) (lf 8601230118017086) (lf 7616019)) (node (lf 25685227187) (lf 32241638444) (lf 25685227187) (lf 25685227187)) (node (lf 25475669) (lf 15972895346736) (lf 25475669) (lf 25475669)) (node (lf 220445) (lf 13488899518484) (lf 220445) (lf 220445))) (node (node (lf 7661178405) (lf 17062862821400) (lf 7661178405) (lf 7661178405)) (node (lf 25954181793) (lf 33317492782) (lf 25954181793) (lf 25954181793)) (node (lf 6489413298765205544) (lf 8175711867140104) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 217431) (lf 32791128120) (lf 217431) (lf 217431)))) (node (node (node (lf 6558213) (lf 14182426123294) (lf 8386822127777830) (lf 6558213)) (node (lf 5444222897855681550) (lf 16521157978140) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164252632262) (lf 14183080959048) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409232049) (lf 16241724020786) (lf 32409232049) (lf 32409232049))) (node (node (lf 7614997) (lf 13219146793018) (lf 14317562916914) (lf 7614997)) (node (lf 93751) (lf 12529507522600) (lf 93751) (lf 93751)) (node (lf 108231) (lf 16247765915668) (lf 108231) (lf 108231)) (node (lf 65919677) (lf 8598062579612686) (lf 65919677) (lf 65919677))) (node (node (lf 81439) (lf 10878103600152) (lf 81439) (lf 81439)) (node (lf 96829) (lf 17067426214956) (lf 96829) (lf 96829)) (node (lf 117411) (lf 16799554660462) (lf 117411) (lf 117411)) (node (lf 211253) (lf 11429486808100) (lf 211253) (lf 211253))) (node (node (lf 14107828777) (lf 16513910193180) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 13218587115574) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8742248285587624) (lf 19900952596) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 201065) (lf 7329778860313636) (lf 201065) (lf 201065)))) (node (node (node (lf 13766483841670) (lf 16518890971176) (lf 15965762908202) (lf 13766483841670)) (node (lf 29647405) (lf 21226346526) (lf 29647405) (lf 29647405)) (node (lf 13040392777) (lf 17070915895380) (lf 13040392777) (lf 13040392777)) (node (lf 8813030826419378) (lf 16792822016060) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185491) (lf 25812582464) (lf 8389847395389490) (lf 40185491)) (node (lf 16930540709014) (lf 7471616398224424) (lf 16930540709014) (lf 16930540709014)) (node (lf 31769177) (lf 14525085546532) (lf 31769177) (lf 31769177)) (node (lf 62049) (lf 6274108103346196) (lf 62049) (lf 62049))) (node (node (lf 42286232) (lf 14588952205336) (lf 42286232) (lf 42286232)) (node (lf 8740695599) (lf 27674057772) (lf 8740695599) (lf 8740695599)) (node (lf 27576869) (lf 12116138418184) (lf 27576869) (lf 27576869)) (node (lf 211265) (lf 12941583743014) (lf 211265) (lf 211265))) (node (node (lf 15966585310344) (lf 25786603548) (lf 15966585310344) (lf 15966585310344)) (node (lf 8106588688450694) (lf 8458842287417398) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8812479994762410) (lf 27959302224) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 215423) (lf 8315628480913444) (lf 215423) (lf 215423)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25864d7013813d92ccff63b3647714ba1b53decff63de89a58b0ca1a25e62bf15c9ecd3c4cf163c450034008f5b3f68f597d5c9d621255df070823134fcd3e185a2bd040c10237f95dd576c52e8b255cb167822d4f1cb562f052c7046803d437cd5a363410304095d5436cb9a5708ae93d9c6e692c414b267822d040cf6636293c64b190da4378e065768baa2e68b8657280fe032891a04095c22ba8da23748cc205255d33a08ff639a82a9573c0ca08b55c33038da637441032808a9604095d156fca9e8b054d32a7874653480920bc54d32a7874691aa3fa0a3803d4f1d3c657094d209e8f662898d8e35695be1cd8d8a8aa8e823fd8f9a5758a8657195ca2eaa475571c9fa2468aa1570cf662898d8e3568d523628b4e27795c60be826693595c2575a47656f8f6636290da4378baa2e695ca2ba8c0e3698dd22a5a29a57487ca573852e1ec9f55935c9ce277a2c31d0a2c13a5cf163a564d37da9f8e1669ed1933ca7237664cb175a4c73f88ed5930cfa292fcfe239664bb355a4b73548ae992ccdaa376646f91b8e8192be48e0b164ab01781d600a8145929c4a685f64a32518979927c94625c649b0a186c60ab64970aba4939048e55902c27a07ca40a0b1648f8b48231040ca7e24f93c657381c223f87b22598b828ff40ff03f8006040648b243a3fd921c1ca90a6483070a42b24fa42991fc52e3a4a2ca3ea8ef591eca26099647738195d991cc612175646f3fd8f9991aca9e1d1a46708682e9908ca269084f673d993c590dc9f624fa435918cfaa3c3645f356a45b2878baa3654ff33fd8ff13d9cd265748a8e24f8d0257589ea0728f65915cfe239c82a93d9c96a3d98fee3e78aa224395cd914c74a086a2c1913c81e3cccf663fb8f31912c1ca25a644714b866d909ca26909644307282ad90fcfe23da55c75718e0e575643b3fb8ff990dc96a08ca4333d98fee395642f3d98fee3a1642b25a8f6a3f88e720ab64270be820209964230828265907cd163488ae9906cfaa3a464178b982ad904cfee39b640f02d819d8acc27a8aca40b0aba4073a08ff639a64032858d8d8ffca022a863fb0a482e98c7c1168c763f72d98b6227863f32fc8c45156cad22b681b615663ef2b68ac20268369398cfaa39863eb2c38bbd8f9cb122ef63e32c38c158f6c3228f663df2f9a3db045842d8e3cb568e363d704a8a758e5c3268e563d32c78dd9052dada050c14200281498f3ca1e27863cb28982698d0cb5e2fca3420dc63c72f984258dec3268de63c32d583da8e063bf06b854f0c9854d8eecb4a31163b72b4a3b30c985598ebcd5a8eaca1e2ed8d918e9c12210a63a304681453c8cf963c8639f1e6895e1ef639b0c98ac22b48372007855d8e5c01a00a83722b1855d8c0ca122784d9b01ba301362cd8a26d8d998e4c5e28c6429b0a7829a00f638f02983718e2cb1a8d7629f2f68c15387ce1e0004e67029842a2b083710b8c2e205a4e2b0c6a29d379ce2a3994dd73758a5237947db1e887d98e1c31a01883358e0c0a60da637f2cb833b0c683398c8c31a8c863170c6a3158dec1ae8cd63772b48c453a6cfe63a648bb22e8a752f7cbde2f88a758dccaea00f835e2ba803e358821f08786050d0c31a2cb8cf20d0800e1554ea73fa8ea58d1c3ca0c6a36e0cf8aae2aca3458dbc006002836a2b084298dacbe610a63670c6800a0d063632cba35b0c6a3598d7c31a0d0635b01883418c6c31a8c663571e880722cc87d18d4c7a201c8b321f6634f0c68b1a0ce634b2f98c158d1c36a8d0c01a10a633f26e86058ceca9625e633733c85598ccc31a01c8b320cf632f018813d8cacbfa04b842d8c9c1ae33c868615663232cb8cf2156800e0d0631f2fc84298c6c67e8c5c54e154800e2ad83418c4c31202284960d35b8738e9b5f3fd8e816d5cb22374417b131819d05dc17600681796d3ccf234c5b4b35b8d728915b370208b3e0d35b2b6ca9b366d584a26d75b3711d846e6e15b2b6cf9b4e1229b4911edb366ca9b3e11e9b496cde3126cd846e6cb6313124846a6d5630f26b89aa047812629d44330488be610c630b4b881c659d4f3b3f68f396c9c3920de9b258b5ca9a8b548330458135208c83220889e1656d95a65789e18c1cbf610a48538b182f60a4803d211c85226c88458c0c7a225b8b2a1f662ff2fb8bea29d62fb28882698bdca2209b4b833e78b7f3fb8f652a9cb822a98b7d8bcca8e25982aa8bbcf6a3f88e718baca860aa8aa28b9ce6e3fb8f9d8b8c85a21e62df21988cd8b6c31a0c783f98b5c7ea2324c4f36a8de1312cc4e2b08c498b4ce823fd8e518b3ca2609b62cb0a186ce19b42732fe8a75097c27226e825d1aac69204a842d1a9c6aa29c86a58b1c20e0a382f58acc27a8ac62c30a582e98afc52e175423707d81c608d62bb27589b68adc0ea21262b31c0a2a98abe2ae18b86125f362af4d9860a4cf62ab07e82c58a9ca822438879046c1120468a758a8cada2aca29f01a83418a6c1ae15562970178139) (ReplayFast.packedGroup 6 0xb942eb2a782e90bbca9e0bb65071d2a5058f7c3228f763c30c7a3c18cac3228ca62c72a7a2c5975cb6e36250db3638d8a8268d5243642f72a782f5974c7ee27865cf28e889d972c01e07865c707da5c3280823a930a3fd96fca1e2ea8d85950c94634ba54196eca9a1fa89e196ddad6713839e73c65b316785ae80865af9378e8596ac82a27865a71d2821a17f65a318881f690d4f4f3ea8f4d967cd02362659b0828269965cf3220465939258229963c1f20b165832a381c2926656706e8265957cda63688ae93cdcfe23cd496724f81c2926a2ee259633b03486428ce646393082293a4caea9078d5236146ff30486fd135cf6a040862a135497b3a4a4621dc44d73da897a38396b61b1810259e84d614586ea853652b9268ed61dc4e7f3c58e7d8ceca8e070822a924a49939bcfee39ba50159cc6be37646ff3038ae9186c61a1bf4f6b5b3810225ea5668cea43a5a992ee0a1a52a5a28f6a2858a1e5b296c295781c2280a2e93dacd5a2808a86940863606f8e6e39c8fee3f88e563da822a59c80d23618baa5b0652b4bb862294a633b5b3a33a90ece065b44eeb90e8ee98ced6ce959897a8ce647f0a1a47e95c633b2a18a265a9828696096c22ea86ce8ce82ae39a8ff63b9a5865a2a58b3568d95961cd9e1c795d98cec1ba072a33a5b265832a196a60a1a51b5718f9e3fb8e6e1b382b18b4cfee39b82a96a1c19a0ee819525cc93e25947c325c87c2305597b342a435577c1be2a3a4093b5e4123c04ecf6a188a23d48e393a0ca920aa497b3b3827a36a810265e8ed6946a2d24c0864207ca5823a08ff63948e6a57789e627d97022518d265bc8a9225e658309ea585577d5de08c970206ea54f285a339946cece3b5997a8b48a2609e86da953a582349a51a5c0898e2a382ae39b8fee3a1a5871c482c5960ca2695386da96090de5a665838aca5632a496f1946cd02349970290aca8e90a644b2898d8d8b4ce0e3b55673349a44a24f96c93b5cece65e81025b38e065b4a2d23b5873a59c62d318d860e4bba5625a24ed75b38e065b4827a3b5968a95892ee07c8a020b1a2d294665633568a263638d968238baa9584ed709ea2aa35381fa3a28fe23b5a50e59c597b959a58265e4e230008f963886583383a56595fcb0e2ba657b07c82318b0c9462a5a2c195dc0c608e497b2a58dda25e86be06e82ad95cc7368aa656f5b181422439bfd95ac90e5b1656795696cd958d6c2957c8fe5b1655b37f96d5955e41238f636b2a482b93dccfaa3dc4e4b3c58e493d4cff63d4423f0c8a36908ac23e2638229943c7329444ecf3b3950653dce0e53d4ecf3b3a50d954ca3e28b82ad953c1ba072a33a5c0654b37ca1613b3e54a0408ece18a967a135a531952ce0e3b3633b251a33994bc8f62a1885a6a18e3a3918ff63f68f523e9889e2618aa1947c93e27c81ca3428a8e25a5a8723881991bfc4d61bf877168dce0e65ece025c44ecf5b38ece914830a086874a9418a9e37f96d62898d5a17f86061a191120409672145a382136a3f62d79a7268d84a26a14ecf5b381025a2860e3b3997a94b651726e89de363597b2a78296080997a0bd609b3558b86361608f2a18d265b2893e27aa44a75bcb822a8597b5a29112947a08d3b3c1025a2860e35382961bb868259c834a65e8ece4bb597b9528dfe5b58a2608081025a296720d291122a7a5160b685169539d6e0d9a3f665e9a861299a3575be07e75b84a6826654f040968a59c834a18391128218b5e0d9651708081025a296720d29112945654b04084da59c644b3408d2691296c9950c7c225c653b0c2a451948c1be90d6517145a521943e50e945a53a3839505949cdd69498d8d8cecd268ce653b950a53a9528e0e5c4654b36aa5470a586b21ab83269418546951821a3568605951c122029a36e8e08aca00f65431d2a53b383a53994fc9f6577653b040969a59e84d6186a53194dce0a5c3653314581427236517943810253d96d6945a53294d86364bb653736a82961ac86ae2a7911244582020bd812294d8d5a1518606029a36e00f653736a82961ac8a9e08082f604891125a28e66823c10259c85161cca08d94cc1021d2860e5a265273048c0e92e65175b3829636aa5161aca52694181220868d5a444842a2b0a382181652f4bba52b59c8d4e1cc834a3b365279499689823c34a136a08d949c142732873259c651704086ee1d2968a59c8d4e0d28ece94592ed948ca9e0b99ef2947c0a60d84ecf07d8a021778ece3fd8e52946c1be08c6517040874a5a296720d28a9e4448a26080851605084da71199428fd8365943ce0294365130d285dd3adcfda3ad650f37f96cd942c1c20ab64579248231396e45639665072a7821a0a582f5940c2861b3a4ff06f82ad93ec9da27585fd575cd1e2ba45fb0728a8e342a42917dc5f627785f9040c10257564f7082a4f3286826593bca5229586ad914ca9e91464672958a4691964eb0a285d6939c66e938ced2937cfee3ba64db24f87b2)) (q (ReplayFast.packedGroup 6 0x2db8a1e9c5a71a1af82ae0a1a6b65aaa3ae206671b2d58dd61e28b0e0f68bc19c5c7461b9a5068f087899c4cdaa1b982961d086b28d28dd58ebc0c603281028eb96a99c3cbb624e67072fc84299a8c61290d4fef9a89416504a6de9c194125038a7e4a1a68a356a45a500891a03295c63e78fa22df8f3692f81c63fb670b9b28dd59c1d2869a2940e50493f607d940607186122438232930a6b99c0c56a19b63c73e7a3c63e866ff071a6fb18482319bdcdfe4c266f337f970995dc64a95d66ef9aea6eb243a6e737f96f95a0cdfe5a066e304584299b7cdfe50666db37f97159b5c61214b82329b4c5d69b3e4b239466cb3318d899b1c90e24696d99b0c7aa29d66bf14487899aac73a9aa66bb29f8aa19add6aa24696b59acdb5e3e695c505ec7461b9a50605e87899abc72e9aac1520b366a71c882c99a8ce06504669f18d81013dfcf7e3c887b95a9c1565a988a19a6cbb6365669728e88819a4c156065668f05582c198fc28a98f668b9a292fe28097019a2c9f627a930195ac0c60d5655b928a49e37481d290ecb221f456cf09ea5714ffc27a0b149632a2a2e296c8961445e56a0b05113734859a70c4f6b90e93fe5b38f6a444911699ba5599a1c20603d5d630559d619a0cc121f4666f2a58d2699b667f06e826999ec20a09b66771fa88bd99cc27a0ab56d703682068f256cb2168ef91f3c0661f356c7289a6665b0c9de09953ff5b596c25b396ca29f89ea5b188fe1ec8aa23e78b7e25c81ca4ff666f28990d999ac1560b26667289a6632eb8d95997e46e2a8665b1528cfd995c7b2746485f2178001823cba62ba56d790e93fe13596ce5b28a7e27aa08e5b596c62438aa23e7a6532dfa51d993c2020c1608f2ec8f6a03a8a22362a45a275a08e234884d992c90e2a86647288a45a990c9de09b6633080826d75bdd6e25a660b75b897195bcf9e2a8656b267889d90ee43a5b3650f1c6828a8aa56d335485515a9ca3a0b052ef02683f53dad6ce95aa50e4bb93fe5b39b363e78f2e9048f6a5b28a962a18a025b1a2ea0ae8a3a0a186be22096a6300968b36a8ddd3dad6ce5a2a55a4ff92ee0708a860c28f6a2eba6323e89b36234a56d5a2d6ce5b4a60a4bb96ce28093fe0708a865b489226cd8f9e2df89721eb896a3408fa292f8f3699092ee3da8fea8eb80b65a281f608b66435b080ca2068b6e98c644f1ec8a8a913897198fc72a963663b01987d1981c926981481f2eb8d890d5c35625a481b207881a257814998dcf4239d66334bb89f690fa59e25a662f00781d598acf5a3a366279578a75988d4d2212661f0538195986ca929048f2e0aa887b28e8879985caea2188c3a22f417b0538179984c2960bd660f00a81d53ccc81e3cc8961982ce125b566071fa88c1980e09a97fe55e37665fb0438145975cdbe29d65c73e69b5e0b0500390182c1226d00222665b33d08f6d965ca8a1eca59625c650f4bb81be4ff64871ca82c5920cb2a1f463c72df8f3692f8fef25a822e340899e3fb636f3008dd5197c65e3be4ff72a481c294f87b23fd4e233888f7d0d5e43208b421f0d5821d8d0c0722cca35d8bcc3d21805b372a1a3fd6c9cbb636254d32758d95402ca969274ff790c89713fbe5d62064feb2878bb621289d63644fe71fa88413dacf6a4ff4fe3188a5c53f7c0520168975027c09e27847c325187c13f6ca8e9214fd708694d13f4ca8e92048532a788513f3c93e8bc4fcb353a50d08dc9f608d4fb716aa5b1399c3223994fb30c8a3c53eac3228d04f970e39b253e4c39e6cd4f170c8a36d109c31e109434f0c3834d106c31210647bb1e687b91efc79a1ef496b24f8969258c93e2584ecb3c58ec93cfcfaa3cf4e7b3ea8e793e3cfea3f74f1f3fa8f1d3d2cfea3f34f433f68f493aacfda3aa4e473f68e453b0cfe23b04f2b3fb8f293cbcfee3d04efb3fd8f2d069cff60694ee73fd8ee53accff63ac485f3be885d389cefa3894f8b3be8fd53e1cefa3f24f273be8f251f9cf961f94e333e58e313e0cfd24024ee33f48ee12aacfe62aa4e1f3f98e1d2aacfb22aa4f7f3ed8aa9290cf8e2904f3f3e48a413cbcf862904f2b3e28a41269cf7e2694e4f3e089a5217cf3e21747e73ca87e5389cf2e1f941a739381a5000ce2600065f72cf83530c3835197cc69a97be5de2b4842297ac02a8ec65e708082e9950ca9695065e3289a5898feca9e8fe638f0c7a38d8e9c3228e963830c7a3818c7c3228c744330c884316d3cb2e6d363370c9a3358c1c3228c162df2a6a2dd1f2c7a21f247d71e887d533fc94e33f46ab0c886a90cfc31a0cf43370c683350dbc31e0db43730c78371108c322108436b0c783690d9c31e0d943630c7836125fc94625f4977251897521ac7aa21a47cf1e887cd1f4c7a21f448c32a688c11ffc7a61ff65df0c8842510bc32210b442b0c88429231ca9a23148bf2a688bd232ca9a23248cf2a688cd157c32615745570c98555154c326154629b0c9a299976c20a8b342f32a782f10b9ca9e) (ReplayFast.packedGroup 6 0x204e2e22588f463cd8d6e20465232a381f6948671709ea58d34fc1fa34f66fb2b48c159bce41a3b666ef03286ca6c166db77885727724d3f1c68d3d923c1fa923a2a99adc96a3cecf3a16c669f92b9cad994c716102a0ed972cdfe5d164b792da6529729c5d994c4361139c69972c44272464b7706a4b6705611710d8452113a11595ac442111a17992dc43a70964af10d9c85918c006972644f01aa3c72cba35d544e3c6544873a1c9952d544d5121ca97198f1c7321c7873654563af1c69f51741c9fe74162db07ca4ad79fc0ca9705d0727c8a0e4e04b532d48b4e27856fb29f89695b6d38a28098fd4c2d2f695752fb37e98054bdcb129c651472c9a35d44fc1f608c4fef1ec89713f8c7361ce97253dbc6ae8c186a53cecf723b14ebb07d8ea714b871e353a58693885d5143c50e3a98eb912ec7ea249884d05ec9fe8ba40d33da8fee12e80d25c192fe9a297022f595023cea6f22a18d5a91696de571891a0328f9e3eba412392a50205e96b13ced69607d8a8607aa4be3e88aa224396ed2f5c2be0bf485f1b9a71d07ac1be9be414b3068cd5034cfee2a3893e12e8f6a9a280d24c0930605286be1b992ea0a18d9e07282ae39a8e729048efa90f8f9e25c8aa221b92f5052e68a4c081ea4b98a8e0528d02072896a2df8f9e5718dfe4bca45e4c2414b9a2814a4c041eb2a381ea1af86e64ba828696181ca192c2ae087ce7a3bd41eb0528d022a381ca25a8b7e3e78aa224392f5052ca8e3758c023048c0e4bd814a3e7a4123cb8142243888a22087b228e885a4bc82aa4be895e2499d2d052d01a4058aa237f88fe4c292f2287a5be826a4b5042e46e9ae40d39a28fee3daa3ae3f8810a0348d0205286be1b98fd20a196b5077c0c608a40d304280d25c481c20698d0a18f9e8d052c10a034971207082fe1d1a6be040864a031822a9948e55034c1c29a28a8e356a45a5b880d23408d2225a81a63dd8e7e94096b61b9873e9af96f21f281021ec863679f40d33628b6e2eb810203496f21ec89723db8f763ce8de60528815042c1c29a28a8e08781de0428d029cf41df1b98dfe2a396be940a4129ce41a707a800e077410b042874608781c29af96fa04080c6918a6ed042c10a07c821e53e410b08781c22a382fe1d196da042a6be5be8102340a569042c6be1b98dfe0708a8e24f913e45196be0a18d9e9408fd239a8e72904856e3b98efa92fa43e3e781a619d822e25c8aa20428bd602f80ba21b88f621756fb1e2a6be9cc8dd6332810219281425be890e65edd2a37c9d0553ecdfe543421f0708a8e356a45a8b681ee07c997a53e874617f863604085122eba6be0878d8a1b9a3368c8800e03c840153ed4fa9138d0225a8b7e9a7597b35681c22a3a6b61d185fe181852a65e8d0225a8f763b28de616c822a1afa6be031810165ec746356a45a0708a8e3628bae9c5997a04086be8f180c65aa828696466b7356a45a0708a8e53ea44e340896a3dd8de639f822a94080d253c81021b9873e9af644f3628b6e2eb8102034a44e53f62db35681c22a3a2da0bf874608685fe18d81021448bae9af8d8a1b98d028c8835602d84019a7cf9e2a888fe53f64373628bae9a762db356a45a0708a8e94fa436395a4be340a4123e88d8a3638aa226e82fe1d186069c5997a1af82ae0a1a6b565ecdd633187893f8c1c22a38fe25a681f68b6997a5c462db07d86120708a8e90d8d023628baa5b88ff65bc4fe33da8fe28b696da18496a19a8c90e8ba62db07d96a337f96a15b6e53e92fa7353f8c1c22a396da07da3c63f88d0225a8b7e3e78aa224396915b6c1c22a3a3c63f88d0225a83562df80b60318f9e0408aa21448bae234890e8b68cde33883fe2d78bda449a41d3f8cd8a2eb8baa040968e0318fe224396d9913c8fe91363af3fba68a12e8f6a5c3a6da5c3a6a25a78a8e0bfa3ae9d08aa19a8e6da07d81c22a3a3c65b9a6a23628bb604080c63f8a74324396f59cfc96a2dfa73b3e7a6ed9cdcfa29bb67331e28cb237563c703295c6246a3c59cbca1e2ea88419cacb560dc672700280f19c8cefa39a636f340a36d65ec62665e66a3340a6a190bc2c690b89699c4e4120ab44bb12e8e065c044bb12e8e0637e9711399cf26000481b0488e6512ecfee2a3a68a3158f6a9c48d5a0bf8746086a3ae18183469c89302070881a25a8f623dd8eb239f84b99c8c9222a8671f1cf87899c4ca8e0bf8e064c0969a07081f69a881c25a68c563408d8a2dba7125ada71e18881022ed96e224780ca91396f19c7c28607d81c22a38e5a08c67131b9a7129c6cb0e37544bb94096b636a86e60a5a5061e286b205384c6101967a30884b9206c1c20868d5a1d186062a38c563408d8a3638b6e9c58a1e5ad96e29c6828624780ca1af82ae39c8f3692f88198ebca8e3e7a4122dfa3ae9c78d0207289699c7c21a35687461818a8e3628d8e9c58a1e4baa71a0a186be91063af3e8a4be3cd8f9e2dfa4120868d5a1d186062a381c225a8d023628d8e))) (q (q (ReplayFast.packedGroup 6 0xa56cdfe4846957625a95337f989da53ce065ae694b0fb8519a51e93e5e7a94337e9799a4fcdfe38197a159fce0659f693b0018369a48c422977800aa4859930578c32664693765599361169965a4cc11608f4f930c38f91a4bcac210a692b0c8842e2b5803d680c4366805aab6aa9a6e1149a01a49c062a0869232ac833da47c0661f6691b0458421a45ce0e4e469132c6a90f018833d197c75e19749cb27289ce27489ae656690b64f8446659690765199561139935a40ce0e5984a070a2a58d204ca062045aa32c683ea645c0560cf590f64399fa64583b66a868ff2b08c15a3eca9e0bf68f7515871e51a5a2f20e80f5683cdfe5ec598f5218dfe52359730559971106cbce106554b2a795161ce872655259835318dfe53357675d78dfe5d959772d78365642c37666099760ec83ae6639a76642591b0298361545c70e54557872a68a9e54981565e157570559755545ca9e1be8712545590f64383c60eb9a0d643d91a0ec990d676c05203d5913a2599da68b9a660df83ae64459dba25837667a99fa0e283ba6769a766435a2f0dd837a0e883a668b9a7664559130dda89668a9a766445aaf02683696a2c09a0d85a770269a332d58369674cdfe4f954db1ce8732536597f57c8dfe57d448b6749a32122997d68cda3269d59d36649aae1219a89197e8ee674465b196865da3cc9fa61868ef2a78305a3ac36a0098ae9a39c03e0d78601a38ce0e4f957372a797361ca9519a30c082a30597f12d84ae65fa89a68a5a331238482661a89a68c68df2d78369a36c0820d468d72a68a9e05d68d32a68c49a33c08a12ca8c1a32c71e1ca94d9a31d5e61ca94d5a30cb420d368bf2a68caa31255132a79511a2eca9aa2dcbf22d78c51a2cc27a2a182a9a2bcf9a9aec9ea9ae68ab38394e5a29cb76a28cf863a8689f2d7a381a26ca9a2a78122029817da25c5d26a89a660ea99f9a24ca263655a7f163859681645d31749a7e0ec99e9174c3a20ef9a0d173c5d226885cda23ca1e28980f9a22c0b202988c1a21cbe68e9482f20ba355a20e88279785a2802688315d85727804ebb1848eb9a1fccf2155687b013a5f9630d8c262e88e66366877165856a7f96017a1d859615aa015a1de03615fa1c5a1cc1b2179855562bc90a62b686f23788ea62d58af23c891662b58c323688fe630686b2858a96349a49da19cc1a2336693238a691047c1aa047803da18c9862678aa291b82c5a17c05a2c588361f4685b2f98b2630567c346991da9949179844ca961f65b2f004802e04d5b1b2c88b2a375481323f88116c5db1a0ea83920f09b156c6db1a0ed83866cb5b1b9f09b19836c00e04e5fdb7f6a112813843685d5fdb836843a1139fd9836dffa110a0d9a15ce12516564b4fa965e595964a24381ca75b68537079c621109cb5a13dcee1109c31a12c1ae15768472a58d31a10dcf671a8446709683f71f844270e683b002802a07668370e183927fb683332aa3e90b4c2d20478169a0bc0320058145a0adce6743844a71b682709380eda08cb260cf4c0b3208af2302681f499921e23a924175bc9ea75b681b35e9cc5a05ce4a3eb42eb0be82e9042c9ea04268131b38fd9a03d10214b9109a02ccb230568074bd8bbda00dbe21109bd99ffc52e5af67fb2fca3d99fdc52e72c67f3809a2329fbe76a73267eb10d843e802a1c69da9cb19f9c11a8a55b572a58d2e6d5a49d9f8e18a198a1499f7e12e854866283367db18f8a0e06fa57a9f5ce5690482a59f4e2e60ac60777f8a07610fa0059f3e32a2fc86aa29d67cb134a0d59f1c5121e440db03880da00f67c30e79fb19efdf6e1599ed59eec3e20cd67b72fca5dd9ecc1f69d0ca029d05fcb7f2a7b2850843680567b310f84467f960f300a81e57f2e0f283284527f267af046a7ab9db81359e9e7a69eaa01e1679dfd9eac59a1659e719e9e1ce79785ae80262031669cc1870e7a68808d7287067a735e8d6e87367a3707843672245fb27c85f99e7cb260ce679b01781e50aeca920ad42a70a98a320ae67972a58c1234b8dd19e4c8a29e3ca2a2a844bb2ec84b99e2cfc62dd678733888b2335678301a897d176c06a01c89750c5c30e0c585d98b4ce862a4a2d19dfca0e08c6773927a772928677b0a582fd9dde4a292781ae9dcc06e0754a532948a561ac4867219803d7c2c47e7c2489b1cc88999dbc05e0198975226cc321f8885a2268df59dac0624516767043817179fc91a79f48131ec87e229f88119d8c7420a586ad9d7c9ba27688499d6c4527f567572b48d319d4c57617566db9d4a6da15f85767b467537769f4e1689ec996be5ae19b420f0a3820e0ba674f15e85d59d2ca86574636f1208df54e5ce064e54a3b27a8a8e2438aa28ba8f9e28e8f2e2df88828db89693cee51e07286ce14b8f399d1cdfe610674306f8a86915e456940673f22c89319cec85a22867371339c919cccdfa4e3671b1b89ce534fcd3e9bca50d938ccfa155648f07089f609ea48d3d1cc3275a4963938a585) (ReplayFast.packedGroup 6 0x29816901dc7c63f7a76e1768075a9dc5024f26a7303a84b9a9bcd62974662b055885a98a6a6b140965da99cfde09a6a6315b866d98ac2ce98aaa618b8c8e28b86a63238889da97c9060685b8738e819d2eedb8606644fb2c38bb9138ea5e13884fa59e6a5f5e684ca5c36a5b1c287025ca6a571ca87126056a5388985a280f6883a20a02286c857e79d6a4f0dc87f22d788cda92e3f60db4d672b28ade359a0e18e3c3f28e384016d6caca1e98ad61ea9b59a91c10ea8f6a430828605a8fc09205a6a3b18185f6357a3b1a8dde9e165a065a8cc0ce4b56a2f6c687c9a8ac06a0cf6a2701a9145a59c40a301a965a88c10e05a6a1f06ba3b1a86cabe2b68c15046da0204640af0da80ae17f66fb2ada6f9a85e32a29d488b2f9842d21fc87e28a8889a84c72a1cd97b1a83e14e15da12da82c9b626e8601a81c9b626e85fda80c09203b69ffa7f9f79a43cb2ea4369ff77b82266c36243857a24231ca249118c40a118691f2caa91d17ac56679a45e717a85e627869fb26b8a75a7dcb1e2c8897d290e43e29069f32cb833d9e2c72a1ce974595dce8a92fa5758c0ca9a1faa3011f9c7e69e252ef4bb8401a7bc72228169eb26da33da79c51257852ef4bb80f1a78c1521338199a77d1ae46d803da76c09a03d69d723188ce1fa89399d5cab29d569d305482c9a73c6caa72c40a19c47c328487c18a4c006002816986bc85a05582c298a889d837dffe95aa0dd869c42e2aca35d838c7a625289e181de076838845210da129838e1ae111a0e1849e1a68a4843e84969c772b895e6ed56c326d96c1a70e79e0ce8b2e37469bf6f39bae1149bb5a6ec3260c78601a6de3b218069b3024804e03d69af24f8a8a3ca68eb41e907e00f505b416905600f50a342790a200f426308180de0984fef2a28feda1bc31ea3a66472a482b107ac1f607a6577283a575965c0ea991573727ba595552d54a5cd58c362b98c1a09c8f2a1b66af014a82575bca7e75b5a7f1679a7d95ac43695a56db74196d999cc1fa9ab4e272a1a6711e7c79e38947e71e787e508dc61208d466b2ca8669a0ccb4aa0c42eb08082e9a6ac1168cb67bb015a7b9982c12210863270c9a325950c9ea29fa60956fc20256f4867284a5411fdc8ca23187f621955bf0be95bd8c0c9468c069a70a582e5a68c71a1c891518a1c24627862838a0a18e319a285a67e7a67a385667855b5b31188cd6cec3e20cf5b1729c8ddd3e5db166d68f967f083a66ce699b1e887a62888849a13e84e71d69971448bae0ff6993031a5c1a63c5121e5698b0caa842116a83da61c566a60e97e8408452833697f10d844685762b728887a21e98bb28ad4fe72a38fe599ac72a99a5da785b9da611ca10d485c8d29cb921623688fe486521748a88e6485695b383a959a5edc8e736843e7195b5b6c59b5a7fe8382825672f1e887a69cb69770f9a91129ece0629e6973289894a1e9a77b356820a278642f080a4798acc6ce0a182ad88ddb368b9a50187cc1c606f907d042c10a0b14fe7072827a90b4a7b2ba8a7a88d4fd31b6a1f129ecaea3f98dfa49d803a8ac903629e91da8ec8fd2469852e184a77aa5bc7a2a1a677b40d801600e925207881c67974fd32ba8fe600e8a7a8ec91da37e92768ac8d5a40d87a2005803aa1a925207889f642186ce0a1a77a3f4877a34085fe26e8d8d9dec1c61b382867989e7615ba8f929ecaea37e92763f9a2b240d875e31587a200587aa252803aa1a86e649481e227d81c68d7a96a9de8a7a4218c163758d0225a8f7639f80d29f0c6e20a9677b36aa77a29d62b31e88016252803a1e982fa42190ce09ea7c2476a86a49481e6072a96e46996ce3a1a4128ac696f1b98a26356820a8d789e2a5ad9a266d858a66c67c30be90ce421827a28987a2005894a00e87a619486ce8eca86a49481e60728a8e0ab8e6a6d7a50e4698d5a08289e217f877a66d677f287a6998acce8248d4fe72ba8fe688dce0a48061f30728a8e8ac60630f98d893f9e77e2ba8dfa49d801600e8032009a35ea5a91da8eca96e1dda1f28188fe6469852ea4aa7c244e4fe71ea87a617d8d5a17f89ba3658c1e8f08fe587ccc563116063476a0621c99179818e236818856687c696f00ea3b2005a35e315917a3118c22a5ba97280e857288869731598562815696b1b9878e315803a009873e45e8c460dc91a61558c22a5aa96f806a1ca162a1d9a5acc5645e8c46308a96a158857280e696b88885c282f677f2ba879637e92769df9179a59c4d2837677f1e8801600e8032009a86a1b99252421a92a44e81e6476840a13481ca7894fe7233924125bd1ee1ec91f9191c6469df47d72498fe519ac96e1f5466719a8a3e199608f2e5a08da3ec9f63f45aab2a68a9e54196fe057967969bc1229c15a4b093a8f968ee906684a932680da3a6809a4a11399e1680c43a6805a3b69b99ea1109a396a0c00604fc01a04f5a136aa9a12113845a6a05a1367a845668440670198b221f669632419865a57d202)) (q (ReplayFast.packedGroup 6 0x3a1a4de9c04f3324187b23cc6c532a3a441b13ca269a66c4b0b68175abccee23f04af70118af6202895e1efaaf22de6c471a1a3b1b10c48230d6c3f35685fdb0ee42297680520796c371cf86e6b0cc2fe1e36c2f144a381af7ebde0bc6c2b0798269b09cc3a24b6c23007a335b07c90a2a869cb0a186d2a72645702c83692d3cdda3628d8e2d3a55d8bdc206037a2f58aac1be18ba45525ec60a25ea2a93f7cfdeaab6bfb2c38d893dfc79a3df6adb0509beda8cc6c6ab669f7a7d897e9288a1298e63eb2d5a3817ebdfae7789f8e1679f697ebdfae777859277c5faf16385aa7df563b7eb80c658e5fafa8c93697e8c87620187b9641d90637eabf97d0ccc68fa5f0b7e89f427c29d697e8dfa212384b27bc5fa375684827545f9f7e78c763239fad7e7dfa23179f9db06c13604482e5877c01a00280f5816e05a877ac1a169857279c605bb07ac2281685868036c2315d85aa8076c1f77f9e0615e9e15b06e1de79885827a561df16b85a215fa1dda10c01a00280eda0fe842a0f844a7056c171c4a40944fc61e44f648b2a0a489b04c64a5766c0f024a765b02ddde8ef9f49b01c74608682ea0be828eaf6aa3a26da38217f8ac68ec6ae73d49b5e09eaae59a1c2669a1825d021c0860356c032878939affc8622336bf7007802a05c5907afd8e0a3839905afece0237f98a1afdd88e6294263001801e0798261afcd5b637e95b1afbc1aa0a86beb37e926598dca7e2a08a86528500309e9002a2c4883220a6360ad6be7af896663819661af8cdfe37e965d3adc27a1ce8eb5a05e8160666b9f10083f60268371ae3eb8eae76bdf289abdb09b826602480520476bd72c6833daf4c2fa1e46bcf254894607965d7373a5d5af2ccf215455d72a5a7965758dd1af1caf22cf880e3218b75af0cafa3e487ba3c78e9daefe51e0728f7639f82a5ae5c00a05c6b93ae5ab9101dca1201d6bbb5a096792fdcbf610b61cfaeea01e877858a8736bbbaeea05a159a225aeec56215ca03daedc73ead660eb1b2840a83a6b1b0c6ab1a8d76bb30cb86ca7b44b2b0cb860e7b3405b0168b2a34987d99fdc5529fd6b033558d522baa41eac06baf0068369aeac0568d76ba7022847e0d36ba37faa0320e49fb5ae7dec67b383be7b86b9b780858680f6b97ae5ab9a1139cf5ae6dca6ae5c45a1149c91ae4dc3a70684567096b8fae383aa0e89f75ae3df3a0ec9f317b6deea772895e7b66b8b1d786328ab45df35385ddae1cbf69776b8306fa409adfc2020bea2f5445cf526d79115adeca825b24ecf21688e20568ecdaddc1aa075678f246a78dadcc90e997a671adbeafe3d68a333e68a31adac68210863b7003800a1a1a3b610b6b6720287b9abeeafa619891e6286b6379d9e8e1699e01ad7ca963498f65ad6ca26082a5da9088d5a97890de8de83ee69d8601a04c286a046b572fe8429ad4c1c28b64fd70be820a8bd80e63f56b4f0f5879102bc5f62b18d5e02b6b4b070a409ad1ce0662669bb38197c99e4d18e996c20a356a9b98e6c60a1dc63972eaa5e128cc2ce0b2898e28c56a73d49b5e5a94f5b3a3a7923d6898622956fb27a96f9552cd5e9964fef27b8fed098ca2209855175459549178c5e21a6a3968e6842d9ebc9469eb655b2a5a559226cd4e2264f3327b8f313fdc9f63fd435727d83558cfe33e365699318da99199ac72a0a2815623da66aa18889dacbc9faacb67031b2a701acbc91a055ab2dad0ca1634990dd534c9b25346b3f98f96bd5e2c1560549789acec6b2181ab372d7a3f1accc8f6a2beafea2b4f5f0558f5e2286b2f1f8889dacacb9a3646aff23daafdac9c1c675b6b232ea8d89ac7cd563656b1b0058ae958ec0ca58e6b172c68e29378e44ea898de1ac4c67e18155cb15185fd08ed5ca08e6b0f02d8fe9623ce0662a585f617988e61a585f245985dac2c0c61888239ac1c02600c87a605a88c1ac0cb9a3626aff3d49b5e055a5cf0b382ca267a5cd9d7c0ea9d74b9f18f86164ca4b8b2e78b899d7ca229d782692e2cb8a2ba66c3252a6c1abec91a2489869abdc4f61408101abccf1e3ef56a705596a626788a59a9c28a9a9678f032819d227ce8e6d78f5a3e6a78e2276aefa2186b13adc2ca12f8eb63a36aeb23d8a822a88f9a6d78f52ab9664b2a0a64928cca322a86ae7216911705591159e4ce8e6d78f5a3e6a7919a9c1529a96ae33778dda3048d31623c916623585f23c985d1fcc7f22786adf1b882b9990c9b69906adb1b48f69ab5c1c225a6ad300480360756acf1b4a645ab2e4a225f8a128d5588f239988dab1c00eab0cab68ec6abf37f9629aaec1aeaadc06a0796ab31ec923519ac06e19a4f8b3e28ea1aabc976920a4a1aaac06a0cd4f4705f8c520578f45aa9ca220748075aa8cd1e9966a9f0e3a8c1aa6c3260c886a5aa5c06aa7c651307e872e9446a932c88b1e9274f5f3d78e960b046ab2f986a9aa3c8fe6186a8b024803daa1ced60ac6a8309ea4292eecbba0b26a7f1d485fda9ec28a99a47c7) (ReplayFast.packedGroup 6 0x46b933a51798062a18a026cd8f9e3cba4121d8aa620a98c021af968a51791ae4ce98066cd8f9e2808a8602e8b7eab58a965ff476346b933a06f945d02ed45e46b933a34080ba550827a191876203297da6018a866cd8f9e9048e660aa97fe06e8a122a5a4a11d8d45e5f98a9219180ba550827a46b933a07c98060bf9b369708f9a3e78fae6d7a412392a58e0ac81a21bb86be1d884c61e197c946ae412399ca8e07082a902ec0ba191e9d260140bb60197e651791ae4ce80ba5ffa6ba3e7a41207080bf0a986be28e40bb191814e601a9d246b933a280895651791b246a9b363e78fae39297e606580be03280ba06f8f2e9048a86a98a61a3a08b021ef827e0a08e655cbcc3237d56072a4a2e13faca8e24f82869608d9e9c84647601972e5ff8fea601a9d2a1997b651791ae4ce81c22a18a022a88fa292f8f9e2df97ca0c2a9a607b89de94f8646190980e8ea96053fae9d25ffa8665ed945e46b933a070a5421eb8a862808aa23e8a4be340874298481ee94f822e02d80ca03197da5818fea35c980da19d45e46b933a0708a862808aa2af68f9d5cbd806a74972e5ed97e67e6d45e46b933a2a18a022a88f9e90482863a081ba953ac815cbd72e5f29f9a60162f72a58a757e6cdfead7980d46bd72e46b57f76d793fd5cbce0e60147cf20087b22419bfe1f39f9946dce7a0ac51af601819f06797ca46ba4125178a86b2382b246d86ce5ed51b75178a8646d97da5cb95c546dec82a74ac7646b945e2a1ac8e46d97fe24fac925ed8d9e3ca88565fd954208082faadf82e68bda47a014828e0a4a9dd5fdcd9e5178a86a748aa23e68ff26d7872a99a93fe5fd89a21faa86637d6c935178a862a8972f3e69b5eb2395be550972eb22c152b226c7746b89fe27a980e5ffa9d246dd45ea1aa54e5f987ae06ea61946bd45e2a18e863e791ae5508dfe603a9d22a8945e26389ea4ff97fe1caab5e5ed51af3e782020be82e60a382925178a8646b91b65718dfe5f6980e288a47a09ba2f6014803d067d45e2a197cab23814e5cbac763a18e3e3e795c65f6ac8a550ab7e02d80ea58184daa74819db22c73a0b26c779048dfe603945e2a1ac8eb1d97fe953ab5e06e97b61b382adb1de412b23814eb2286eeb24ac765506c935178a8608082fa56f97b6af681ba91eac81af6ebda5176c8f517827a0a1954256f97b5b22d45eb22827609e82ea5506c8b5cb814eb22878e0be95421ceac77b1d82c9b22d45e1afac51b21c0560976c8337f980db1fe6a6243a65db1ec9ea3f66c776d78f9a9aea9d324397e51c2c70aa7463ab08b896a0328d028ea97d9b1cca1e2f06c6f9e384c61e565bb287a5b9b1ac72630c8d9e37d6bdb904a2b13adc7261ce94dd081c1523ad411f0478206af66c5f0c9831e17d6b672beab650d3c34ea288b71b16c8fe9ae6a639a5a2e953ed2b24e794f254154f78ca8be68f5842d53cd4f61d781be2a18a0208894fa37f86ee543ac5a53c828694086ce39a8e723b9a4be07a94eead0950206980d23678fdaa989dddb16c75e088873ead794ee06980d21849ddd53ed4fab16ac5ead0ab5e53b8eba53c6c5f1d781be2a1822206980d2777861218d94ee0408512542892288dac3653c6c5b1d78222b1680d21e46c5b1e28dfe5438d2628590de53b8eba1b994f1ad8c5668826adb253a3b1a94c3ee09759db02699d9a50c2020b967030498171027c20602766ef1988492172971922ae2fe22a886995acd5a99963cf2f08bbe356a3cd7f4dfd2845a56a8345fd37fba05210f9fd16dcc9f607c827a072ab828b685923f94b4f2858a962d35b1f59e9b725d1873e5ca8742548a6ee5e79b1e349978e50e827a1b896ce901ac516dce6ee5e79b1e1dd877e1bba9425ca8746aed95224c6828a367967a6dc9f6a2818e86937866e9c085669139ed1a50e6ee5e79b1e14b865216f8d161548d265e38d9e1dd86ee59e86ca86ca70206e943a0a18a8eb0466efa50877eab662270eb83967ee5e7782c837e8124fb7ad88fb6a945b1f1dd877e6c7ac5a5e787761dfac5eb1a931a18f8dd659eac56a89a6ee870a2261619e75b1acdd6a89a7ba0976c5f1dda1ceb17857a164ac67169a009b16ec5a59e6c6315ea1cd6c7db1e7eb6c5f1dda00eb176c5b36287769bbac56b16ac5eb189b1e803ec6615b859a8036c67808858286c6c631dda70279d6c5f1ddac5a7a5a1ce6c7db1eaea6c5b69f8fb68896c570f9a34d6c7d67a6c7a6ef1b894396c7db1e9bb979ea50c63a57c8512a5066ef1dd877e7da5b731b494396c7ccf233d8d8e287976e912931a3628ab66dc9b1e0f983396dcc7761df863618495f25ca83ee1cf967a9bb97456c7ccf633ca4025e3a44a4c681c63638a1e5db8776ad881ae07880520329b726c785a66da6bab06ba29a1cfa3b107fc25e90896c291ea89291281fe2c4a87eaeaa8819c0c77e9c0931a097a4225b0972aa24860e0fb95f19c0c7761df86ee184972a1d1873e59e95225d186ca367828a98f9de2)))) (q (q (q (ReplayFast.packedGroup 6 0x5a7d6a25a654fb96182861b38f933bd8e7ab144f339bd93013c9ca8a3cc4f239e7a37e3754f1b4c0967a07ca5769aa4ecf243a235390cdfe5414e37031a59138bd306269c9a65a74e1f35381fa1c086c2367852e93a4d773718cd5351cdfe5af4d434c0969a5048eba5ad4d3f4c094122838b3134ecdfe44d4b7b2de971238197152decdfa37f970d2ccc1be53e8b0709ea2d92c0c1c606f940d2bdca822a84aab1378c323b349a75ae8eba505495b2a4ab81250cbde374487306e81c69539701200c8e69ae47e75a6950634f96b51efcbdaa0247bb5d880d73839799010e9a60108e1d021cb3e0e6808a125834d010c0428d081426fe404708980460354043a698e1e02180b60108b02200843e1ee9f3a70080628f187be38a8ab68e183ca1f99f767d7856e7ea47e706ba29aa8781d619fa642a9047bf018a3c67ea9f761679de91eecc028e7ac565f64087010880210f80861ee9afe6b1a9766c247bb6a881427004543286a49d010e9a60108e1d01fd6c2a244043010880a30097fe9ee81426b14043200843ea69804201f9ec68e19be501fc0422c08802021807e8e183369ee833a0019ac62ab836a6f783130e78b3101fe3860c4807e6fd431312484a21279bde702a89e6e2407f1dd8515010c802a69807e010804a387831234e8b3e0dd8b060f8a3c66c087e66c4a31235da5cd0c4c3762c1843e7b19afe8f183ce2509f467bc9f3235d8b3e973a31101fc80210fa9a601f8b3e0c49ec66f99ef201883ce8f19f327d1859e15ba35a7759f2e2ad81ae8a685ee07981d6286826d0c4c07e2cfa9a626980860f29efa6f780628f19f0e167856e8d69dce7bd8ab606ba29a07981d6286a679021e9a6387407f0dd8b06200843ea69887201f9ec66f9894201887e68f19f327d18d762bd8b7a8ea9dd501fc872150807e0f29bde1899d5101fe9a621c854234e83762c188022f3843e0c4a78201f87ba3c88fc635e8b7901fdbda753810e6708b061e68876301a2962dd9dca3ee8fbe3f182262aa8f1e38c80861ef80d60668d42256807e3de8e3921cc37621c8802a69a3127c48d460f28e1f0509bd9351c1426f74d3b2699af60f29af1269c3d60f89ebd21ccb063a7a69a3a845430dd85422cc880210fa9a621c49437b19be6756805697e45430dd88022f3843e0c4a9a61038496126849215088731f998060f89bdaa1e9d4d1f9daf26b19ae6189c06297e45432c1879a02085423ee8fbe3f18e9a2aa8f1e38ca8da2509fa2ad987be03581f63518c0621c89f60668e3a3918f5222887e626945430208b061e68b7a2ddabc6301ab663df8f1a3c98d3a3a68e1e38da8da03581f6150862606685d69318e412c0c80210f844aa698c02988a6927cd80622c083760f883e60f29b067e19efe2cc849697e9d5d2cccb3e202804a2c1abc23e48c06a294b03300a9a62c0a621200df16a699ec2300880238b9f2a0cd806a1679dd12c0e3869a448030dd8b327c78b062c08802a699ec23009f1238bac569ee83ca7ca9f226be9eee35d8b3e2de8af66f88fbe77480628e25f1330097fd2cce9a68d09ec12c0e9a67b0a8a2300a9a67b0a8662c09f120dd83e67c88af20f29eee2cf9afa2029f1638b9f2a2cc8d7601a8b7a6f8a3ab3efa38b3c7a9d17c4e9a67b0aaaaa699ec28dfa5c10d4c0822cf839e0d44b339639dd12c0e9a67b08c025f680620cda9a67b08c025f680627c4a3c67ca8b02a199afa0dda38a38a8b1a2cc9f227c7880a322a9d23c88fc68ea8aa5a74c04a20287be25581e600aa2958e2e9a67b0a8666be9dd28e2a8a38d59f1d8e2c0460dda9a67b08c025f680628e28f2638d9f16089a8a22029f228e7cb1a8d6638b011a9a67b08c025f680628f19f2a2c0a39e202a38a7c86867a699ec230080566a89f222bca9d27c497da322a3c67caa9de0dd83ce7bb9f162cf8d762dc8fba3a6aba6a1969df0158335a74e9a69ee9ec1a69c4460509be14f1c3da4f168a3035807aa19e5fa75567837b384467c54e2f8dfa44e2cba3c68d6804201c80560dd9baa5f69c066fe9ac6b1583ca2c19c026f79bee2028b3e02082260358e2e38da69b3c78f861ee8c062dd66936fc9be21129c05988dec27b9844a7b463e3331a3e1986cb3e0d35b3b0159b39156c68a15665cfa288b79970ddd27caa58f1679f158eacd767c562e38b89f7e35e9fa98b8cd7235b9f75603c142601980e5ffa2e23719c0d8b8c1426019f9a5ff8b2638a9baa1679bed7e6dbe210d9bd9603dbf210e9be1601c1426f957ff05097d95f9c68e33ea3b15f6dbe6701843e6f857cb3fe8e861cea6aab228c222688a3e37d4f573d58e8697357b7287a621550ca1e356a699517e3c2362533b0298171229c0729e047e31f888ee22946df6989a5a1709a25132c6de132877146cc1c225c51af2a5a54e349a86a374806e90e46471c9a9c902ec64602e47872a3aad51d8eae638ea69102ed7e602e91ae4ce945e6018a862809b363e78b7eab597fe1d89f9a5ed4763) (ReplayFast.packedGroup 6 0x38bd6b608d8e2e50482fa0a195069a98e8690486ce99196f138bd6b638b8e41398c6020f79a75390d506504828a08da6a63a1a4121b3ac525c0a4f606e8d9938bc236082913a44d87461e482f2ad68b7a144ac05366ce825bc4d4706e819202d80ce8be96e1350c20a180873e8de4d3f33ca2992f5df020ec9ebd2e1c1527544a33055ab2eabf8a312cccd562e18d952c0c20a181877eaed4a07277a2ba03a8d9a8be472f144a6662078bae355a44eae7423708d8f6a68d83569a2872e4c09702382970e50484d6070881e34087860698f7618b86daa049dde3b2a5225ad830216c969a14a8d5a969472f08d8e0e3da46230c29ddd0d5ce0e68da86a1e89136436a53508dc75e0d5823603489462a5862236a86e6ad78dde2de8f323038b02aee8872281872e5c4861234f4b032a787420a58a761ac812e10a4a071d782360348622ad783563cc86125a08a0221c872e2814873390950d188c75e08d80d20d5862225088723cc49432a58946a1a8d269538d8a90087a22c5806eab489ce3558d52add8aea9578941188c35616f8d4108dc35616f82361b98d4208d86e61af8356188901a4058f324c192864ba90da0a1a5863e492fd269c6129ec462308d86e60d5887218486e61af86221dd9f6e1cc871e59b462316f8e0626987921bb862121ccdfe4508eba5af462318881ba9538b01188c622443910a43681a6777462335381f614b8eba36785d64fc904a4118ed293190da9378ffe069866637d847679042370d585be1e38b3208d86224c18e061848e2e1bbab5e1d09706542a48e505462308d8b321e383565c3967a4c0887218481f635386ee3088622175852e5adab5e1d097025419b1250446234c086ee3b6a4c63988ffe37d8d9e5adab5e1d0a68a95e950508dcb321e387960d585129c281023c88d262f5930259e970207d862203182363f24bd7340810216f8bd64b88d4e0d2860e67092b21d0abca4baa88214ba4620d8a09d2f5c1022f596768c28a7e9684bd704080c6040834a18885be2f542379b382352ccc78e1e5835616f8b7a3cc851204086222cc9682031834a2f54b3316f97122cc95061d08d412f5db026a29ef90d5cd4644191025a78bd638180ba43696961d780d24b98a020d594ee6be94f21b993f606996867cca81153cc7961e3a98e9c287420408f22af28636400df4a8af9f69351cbd60d58d4653c939d351c75e1d1821a35180d27cb820e1e482f2a8ea3c20298f1a0da85122deac3e8cd8d893c6cac63588ecf8ec85fd351ca96ad090023cc9142351ab422a18ece9b94bd70d5969a5418bd62a58f1a40096b61c99679400c74636aa5061b98296abb8ddd3c6d3022f5ab425c4863e2de941206f874679e9f6e3c6878a217a1521af96b60a190020609d9a732810e8a55003504930206fa5629644f1b504930206f874679e8782144a20e04086ce03196b66dba506014aa012f5d4124c081be1d1875e03481a67cb96b659e872677943570d5969a504875e2f5ab4203493025c09f2e5ad872a1b395dd2f5d3020af97122f586e65ad863e1ca8d3d2f5d7122de8b322f587952ccc5123c681010d5c3564004a072cc91410d5c3562818dfe5b98f325c286be1b9a6de5af8a861caab815c2c35637f8a065b9970a2a58f325a0873a7b196be2178daa1cf8512377a6e60408cca18d890e88a5ec73cca63e3a1a4129b78a8694056e71d7ab4291780d24bf96de7cb96b20a2a63e3a18e8e9048e465b99676054ac6d5b9c6be5038a8693f4a072deab4238197050d5c75e25580d27cb83562dea94e4c18a061af8a7e381872a7b153073819305281c78e1bb9f2ea53828a07c8a060428e862df9f1e34090de2878e065b988fe5bd5f1f29f89eaab592f338194150d5c75e25580d27cb8a7e27a83563cc92f21e596827c78d023518a7e27aa9ee3a18b7eab591417c7cdd6331a6e68b8ac7e5af52f31d789560348a7e1afa6de0699f1e09e82ae777a8fa39a8d726d7ab3d0d5c75e25580d27cb83561af81a64bc9f1e7ce96fa7cccd027cc5f3b3d88f766d78e7e389a63e4fe5f3390d9ddd4bcc95606989ea4ba9286367828a1caac52072a81239a9dde15b8ee68b24357917875e25580d27cb8a7e1e5a98e9c2810234083564b892ea4bca6b29a9435729f81f203181c60d55f2f1b9873e1e350035a7910244192e638181f202e90da5a5966a4fd81c20549001436ca962858d2643654f353c92b13cecd0a1858f397cac1c6184ac097c8c62e7775f1f2558b017c5c6127d25f132a0ab717c3c67e1ba5ef718781f67bce582924a53d7bbc04aad944e71398bb97b1eb4a5055ec382a83aa8215dd38899b31756c2c23e69d4f2638aa16e2e08a76084968345b1309e89f6ad45b0b13594116bfe6823745afb06e81c695396956bdca0207a5af32809ae707dab096b1e86a3498a966c6a601670e5129bca671258d6be9ff8961601e4e617357ff37f9149450e6de5044d3b34e9141258c962173571730696bb249a675)) (q (ReplayFast.packedGroup 6 0x37f94393dbcdfe5cc4f5f37f94413cccdfe5e54f2790f89693bad31a3b6ceba50e4ed36c8838e7ee4ecb8059e85390cf6e10a8ad21554deb0fca72a1004de30dfa159366cd5a9984d4707d852e91c4d3b357854a17f476323887612eee7be7d44b7b05081a66ea4b0309e8fd9264ca9209e885a238a1ae9a38f5e2648e8637a8f29282ca0a573476b2a381c21c4ac161da9b1120ec5da8f146b72a3a509139db121da95dd08dc61e94842071ec9d01047c27a05484e5008c11e20e80221ad82362dea44a3568a860818e0e3818f6a5c180baad7a54ea5381ba192c6ce0a1864a96144d74449d2d081c956047883a00886b608d8b7a9128d5a3838e063da80ba53ea94e56f8205008c83a2de86b620784d604082369128d523568a262c080222ee87a2a1a9131008cb0220e8b7a1ad881e13581023628baa08da44a35680220c9801244b911a44080f6ad780ce183a80e6d84bbb436a5265a586e618381429fd96b12c0cb02047883a2de86b620784d63628baa08da44a3568a269ae8f9a3b98bba447911a5a3a52696186e65aa4bbb047883a9ae8f9a3b981ca9508b7a1ad881e13582369128d5a28987b24499692448a58694986e65ab4b7b1ad8d26340883a04782363838e063da8b7a5c189ea072a8125be9d6ea538f6224395be6d794fe09eac8a59f4b7b047883a1ad8d2608d8e0e3da8b7a34e96b256f95025bb967609e83561ce81525a5885e1318b022ee4d3b34986ce0a18d3a99196ed34eca8639aa4123b98f9e96195c65a5a45e5b74b7b047883a34081ca75b8b0323486b60478236016a6c5258c27a389a4060b1487327aa81120ec83a08d86b6289811e412904638390da3da940e21c881e949a44a36290de04086e63548b9a2ea93f615493fa50087ca14b860e50187b286e4873047883a41286b641190da5038a7e27a8e0e3da82362898b32348a41e9578c0e21c89621b995be377939e50193f22918a4aadca77a4fd496321c883a1ad82362898b3241290469078c0e348a55e4fe896230e88622ffa60aaff4963047883a41286b641190da5038a7e27a8e0e3da8236289940a99a939e08082fa91e826e01481e606aabf60b9487320e86b608d904a4118d02436940e275a892916a6662db940204080ce3c9940520ed2f2047405b289a45a2ea89d63628842016884d1adc6b69ba811d1adc11e1ada6e51f9caa28b9a6451adc11e68d8f6a1ad91421b986be2a097fe34e823637f96be0a1a64639aa4126d78ee63e7a5865718aa25a896ea2638fd692188711adda363da811e2de823637f86b61e387961bb85125a081021f9969e353834a18399c254395be25891411f9c11e68d8f6a1ad87965a084c61e38dfe2a082360829f2e1d196be21c828a054ac8ab1f8e8e2798e46903826d1adc11e37f9a363da82360be914221c827a0d596a25a0873a054ac8a2ee8e86131a412217a6461b396bd0d5c27a35396ce07e87363a18e8a904a4c6a2ca64615d858e175420706794165c1950a1cd81fa09e96f6243810907fc83a24e411f0d582361f98b7a5048b025a6811e0be950609e96ce3a1a412937a5865adab5e5c081ca366411f0d58b025a6811e1bb871e1e386e65ad411f0d582361f98b7a5048a265c38b025a6913a44d81fe1b996b614b8e2e3068c7a3178c1e5bf8a9a081a3be1ad8dc6373a44a36289c22758d56354a6422c38aea0148bde047abfd1ade1421dda1ed081c7e65c38b025a6835608d8b7a50481fe1b996b638b8c5e14ba54e5b0970291281caaf28dc679a41ff1f98b7a0d58b0208d878e07f8d465b0a47a9128d16a1c41ff0d5879613182361f98b7a504970e2c0969a07f967a3088e2e5ad8daa56fab5e541970209e97ca081a412101ac521ad85621628a567b28de20729dd938bcd4e367a5863ba8df507fc35638b82361f98b7a5048b025a68d4e07f8e425ad852e1b3a1b1390d5be54181fa1759f6a15e85727dfa44e7b34e2f0d582365048b025a68ed23b6a4de906a5865ad95be5b39505351ebaa34f8d5291247e72c0969a0d582361f995be54181fa59e873a5bc8e2e5c48d4e50496ce09e8d463a18e8a904a4c699186169d447e738b97122c087e6504835608d82fa59e82022c08e2e5c4969a5ad871e3678d4e185852e9618eee937a43e9318ffa94785ce37d97020d28482286810209985128efa12d38bc3562c0969a44e913608d90da50497020728d4653e96b5351d5be54196f209ea2d25b343572c0969a44e913608d8f6a68d835638287065c0970e6c2a6662078bae27089ce354ab023698c0e18294121b681ca3f49506351874e0a58e2e37296f2281aa2e5b887b28844e2f27389c28bf8a763348862281892d351cda68839e7a1ba8dca8a6829609cc2721ae4b0359e82360828e2e390885e56f9506504873a054827a0b28e863a3a4123918d462de851a356a5e20f68b01351d5be541827a13185125bc81023518e81390ce4208d4e2f08d8e2e390cf6a68d8e0a978970e2eb9b09) (ReplayFast.packedGroup 6 0x266822e19491f1485cad62b78ae62b28aba06751f32b58ade2b98aca2ae91f2067ca7a06751f32b7803a2b280260828d5a0daa9b542fe65e4ff4ecf0828d5a3b34f3f1659f49190c7a21904ea73a990862a391c93a9ca8629f919d200c28a0a1903d08bc22e2008e0e2e18ea64728d9e216828aa6b8e86a9e4ea73839235266ca7a499422f383822e2e190363678a9ea5c91a6421828648d885a2a4a5861828ef63a9899a3cf480338390cd190e86a431422f47c8a9e08b81ee26381f64548e0e469916e42f8a1e494921e2a3aab2259422f08b919e08b91ca2808a868aa42331e8a86a496422f2b78ae62ae8ad62b28b8647c8a7a27d823245b8a1e45486c60a1a8fa96081c22a39ef23408e729048966190a4be3e78d8a08b92162eb92662009221485d0fa43c88069ae5153383908508cc9f62558ade2b98aba2b58aca29e801600e803200991524869086416861e485a6ba3e8a4be87c8231486c6c60a1a8fa7bc8d02187864220790e1454d08e45480b92bdc8da2bd51f338390ce38390861da91cb1e8a86a494519f1e8801600e8032009a86aa3a51531879ef144ac27a925a57941dcdaa41d50bf2858d5a8384b872e191f2383924141dca9e0a5a6c12e1d2422e18dfe492502f9e9a99e15a857e80f4b8742f8b863f5902e467a96e48f8ad62b78aca2ae907647286e6ac6912941dd02e467915226b90de340a96e48f924227aa81241d515340b919e42f8b86a5c82fd44ad0760bf81caa5aa97142fd02e4678d5aa5b923e44a90762879242072921a246a5421ec92292e1d02e4678ade00e9f2e8ec8b8642f8746086ac3d2e1d2422e18e064914fd7a5b80163f5502f490a96e4b8902e48f92b24548f9a6d7907653e96ce42f95be47252e348f89ea07181f6184823292f8fa245492b3381921649151b709ea74a5b3516f356912b2a7821a8384d772b78ae62ae8ad62b28a792e1c2be2b58ade00c8aca2ae802645b817e2e18c527c2a86ea638bae35d881d2e1c0320af802605f916e2b58aca144836a44a842a0548b860109d561269d6632c9d69456ca9625d515709ea2d24ff515348fa6ba490514f9da8cd9450e3821815133725843671b51237089c661119cd9447e8162a8511b1b482b1444ca566c5504736a9045442c0427de51070f4aaa9413ca8688d504b4c28ddd411e4ee377501f4078d6e35c9cd5407dd3635e9ce13ffcc0e1474ffb1a1a1a53dbc78a1e58f370b6aa3d20dc7421d185b23b682fa20d8f363d7ce0602e4f373cd8e064c74f374128e0650f4edb16c8eda3cd8f3b37f97993cdcdfa3b6ceda16c8f36a4f979d3cde86a349a4023628942a17a6413b6c5b21d087463b680ba5d2979253e943d3b6ce0637e87421d1972a5d19b1e5e7852e3b6931a0808a2691ea6328ef8052079967a00a84fe04d9c893bad42a50b87b250d4a3b0798006ae548177239c2210d9c6516cc7421d185b20be881620dceea5d1481716c877a0be87421d1881620d91063d790463db48371de82fa1d188364c3901e4a2910244448371de874620d941e45391025c981c228e972120dca021de81f63ae904e353910250d911e9bf481745691565089312972974e4369742070910916cc7423ff8ffa44682023ff87421d191225e7943a5ca8f3a5e38a1a2a58616961852e1b38ea63bb898e2678ec23cd85b23408d6e928a49e8ef87ae09ba1c202d8836205976d16cc61695985b1448c74644c87961448f22450912e1b39121450d66aaeca9e544ccf6e1af912244bcf9251051230a18a8696191b63bd511b3ff87461bb8eea44691053baceea5ca511b3db8dfe44681be510511b07d8a02353a6d5441cdfe4c84fff4418ffe44687425084fff4488ffe44b5123446928a1d18ffe446a98e5078d4e4479af24f2511f1bb8e5292c8d45440e96e440511b3ff912e448911a1d18942443911e77886d253c512fa638202289826e90b8796014a70a34981e6007828e03d82e6afd91272498059448d11a1d181ba90b81ba95381be447d1124c3511b3ff87424569156440974244681ba070a42e4c4511b45691564409742442ca3a5cf4fff1d086be3ff915a45594222a190da5d081ca0a98e72904a43e3e796fa5718d02ac897393ffcffe1d08746413905250790da14b94364429f2a4a2510b4fc874650787760808a2609ba42e1cb80520cd93ca183832e406c4ee7fa4fff1d08746442a42e3ff8942406911353e9315442d10a443c942069510b0808a2609b80521bb874606e82862a187761af8d9e4428f9e0ab95c639a8ee619b852e5c780ea2ea8336ae395e1442c2862a1a711441c7425d18d9e6c7917a45d87465ca86ee441931a080a47a1e581ba1af943a0a195da3bd8e7a436978e2a382b5441c7425d187463b6ceda5ca51032859ac5412ce063ae9749406d0462509019411c1f6184a7423fe501b0698612405c1be7774fff4c38a02454914e436941e5c981a606fa8127778d0218d881e5784ffb972974d3f5c03a0794f93))) (q (q (ReplayFast.packedGroup 6 0x2e187a21e9823224b8a1e2ea884a02d85b223d855e42e86422a089ea1968aa1157c7a2a1a88f6157a6ba196cfae3928195157d19e1d8923108cc7a223da72e08c815677087a2a1a815e45c916a1ec916508cc7a2005803242e864242d87b204e9d1908bc932009803205b8b862b58aca310822e0558ecd08bc8f62b58ade2b98aca2ae9dc629e823243441e30678ade00e803200981e20a5822e1d08daa1b986ae05ca506155422f0678b8623d87a200587a600c8e0e47b8a82a1a91fa04e906a27a8aa23e78fae3cb8e4a581896e4798a1e1578baa21280b608b8195157cb862b58aca24c8c424828c1e74a41e305e87a2a1a91d24718a822e188f607890228ff8f9e90481c602f9061078c17a2a78ade00ea972157918a0788e0e47041e32a7a9720788f55195ca1e212415f0578c321ceab6d08ccc1e23d8df2a2b823116cc156426436f2eba59d081c1c244f419f0678b860569181067c032009817205e91e208190d694191ba0678b86195836e0c2874216c9181195d276424819e40e8b8623d9b363e68f52306a73a48e45b330c873276e436f75a8c324604207067903a49d8b8623d815607c909209ea5c66cd419f2e1819e435927623d8156424827a07b82062649239081c98e267889e37c82c907bca8609e88f60558f5a5a99d59067d27605e91e256f8e0e484417b2b58ade2b98aca2ae819e05e81ee29e927907bc17a0678b8607b820640ea63e6d78f9a49d8a022bd9239081d276424872a36788f60a28206497893e9ae8f9aade9239081ca861e88a9628689761b381ba3898962904898e95b41ef0db817a0678b864358a9e36781ee080927623d915a46e8d661c78a222869226497820616c889a48e42071e8a82e081923907bc17a0678b8640e909249d88f607b914905ecdfeafa8dfe48d8dfe421828605e90362e1801600c885a2a488e204e85e64169252367893e9c88e65179d036005802603c892e48780ca6b6417b37f92362e1803200987ce8ad817a0af828a05b85e627faae9179c28a005803204e885a43e88e2055911638e9a866e4417b1f38a2205e9162433417b20087ce288801600c813a2e1885a0db819e2b7894a00e87a600989fe2a08af63e68f9e90485e640f8a9e367901209da9ae05ea8e9179c6520a1a64664a99261968efa6fa865615785e66fd48032e1836e0be880240f90ce27f8af63e7a41299186d242547cf0db8b8600c802624b87ce0be816e23690b6433881205e90c5236c01600c813a23881566e747cf24b8b8600c802645b88da255892e3b687ce42d4edb2e1836e24b801600c813a009820205c88e20bc8eda0569b9d236c92e2368b8600c802645bc2be05b88e275848db2e1892e05e801600c813a49488da6ff417b2e187a22868a9625d81ba45888e205e51630db819e2a78202359915b1d18f5505ec80240f817a433501391a901143cc03204e50e337f90cd426c15a426436f0db8e020678a09416ca121e8801600e8a960758975404c202359423b08e901140cca1a4564a0ba5692750dbc19ea57423b03280c643c422f056916107bc2862a19b361b4a7d1078cb862b580322b2802620d815a30c8c5205c83720db419f00e86522b7a3b206780162ae81ee40d91ca25589f607181e242182863ae86ce90a91a63408d5a40ba516362a2f20cf41ef2e188f606787a2a1a81ee40c8a7e403828607286ce43841ef2e188f608b8ea607ba23641a41ef23d87a2a1a916e00e86522b7a3b223da3fe3e68ff2280a66a005803a00c802688da1f2ac9903e08e81ee26881f6b1a905a20dac3d08ecd028ff8fa292f8a021e8a992282823a410ab0e41b516f005803a00c802688da8e940bd02e9e9856e160ab99438e4169ae436f7639d9e1709d79067c36e06782fa3f5a42d428e86a079419f0678b8642881fa1c78802438908623d810a46750e3428a50e3a1a4de96150a340f94fa1904f2b29e908d3b3cad62b78ae62b28aba29e90d1350c02228ce98aa0f493744c9c291cbe1ce1cbac66803472f8738592803436f08b819e41a87a2a1a94fa47e419f289822e2e18032009819e464a97245b90b205b830665c419f289822e1948b862b580322b280260db8d42067a972356916e999816e10b8c5228c89361cb88f6a074a3303a8bb6a66472f6ae998a6938c1e1299785067cad62b78ae62b28aba469819e2e188f61bb801600e8032009a2b64658a3242882fa1cba42d350c36e1948b86005803a00c802635091a623d8ece8ad8f5646590a21ca8a313b3c65235091a608b9215350cade00e8ecd0dbc6522b7803a3508f563b38aca00990e20db8f293d5c03200982fa08081720bc4f2b4698b86005803a00c802605b90a2a68815623d9d9a75daafe0e5838a6e14d4347c8d4243891a61bb8b86005803a00c8026367919a3ca90a216c815a136a52e4164f2b2a0885a23d828a0558f56aba89823ca4d4328980162b280260828d5a91790de03d836a350826947ccad62b78ae62b28aba) (ReplayFast.packedGroup 6 0x777568f162858e77245a7934968e16985927b3568f7df858a7ba568739e82a55a0d5f21ce94e559fdede7dc85667d6567759d9fae8cd800ea7c567701aaa1e2ad833d59bc61691d566b883a04259a859a165a25e8de9e9159ae20e81085668745667069902d579c20e08682f208b8f1a8e04eb73ada8c5578d4da578871e57954db1c9873257e51c353691c25784e5b2a1827a3964de337896cd581c2fa080abde97955df154abca33da44928eebf628e40db036825d38ece3a8f240bf243a6ba0728f9e90480bd3e9c26a38ee64e09742c338e8e466d78fa675382c1573d13e729487b39e8f4e21ea645552ea861dc46c31b686c251d429f10a8f5a977829e29d45fb09e85f9543dd0e70a844671b550b8418d6e83f54ff53f950a8528566801550b166856e7f95507722856e72b54ff8599fea160a12d53ce13a855856e86654ef270a2fe92e54d78238d8950ac6da072ac52505e2ee3fb540b02488b2502540f17185c284d540b0488171501caaea3f54036168e0e62d53f33458cfd4f2d75e548978e5ca8fd250e539f00890170109c052f0c62e40542e32c683e62f040a302882e12efcb1a0f98bbd4ced6da74189ea27d93914c7cee619d531360089a663f530b97e80069d9530739a898e5fd52ff48f93314bcdcc2745866272152eb7a79e3a1989e714b9c00698b4e3706f863638d52e31c5834a60150bb42e92214ace65a468527b3bd8e7a991525f0d68605492c1ca06f9359361c00a9834b132858b1234a8d85491d4ca18e93e5490c1c65204b1718f81c63429e8d2c4cb162c4a49d48fc71a91f5237165a01148ac00e03d52271c8811d488ca86571521f507852e508434f0228b3e11f834d486c67211d8771485c06aaf5521312584a682f51f392d8021479dfd200851e33b98efd254c952ab651db28990dd471c9c227185fd470c73653551b31db93d5469c5c202e494f0c8894e2528be695f519f0fd884a040519b0f39aad45fda4245f99de46699a664e80628f1859e694519b2518952aad5197120aa9d45fd17e690518b202986d460c3d669d517f16599a664e917b017abcd45cc04e2528952043aa8945bc9aaa7e516b2d0a8ce30dcf8a30d516744f915a6f3516310e9cf5456c43e38a9bb1452dca6717844a724513f44e9c3a10d9c7d44ec43e1149c15445c59aad850fb2ab8ab231150e3246892262e416b009803205a50d33ed867e40b50bf27ba4d942ee46e9a950b7244892262d411f244811d22dca9a26f88b629d4fb73ed90b669f9e061669e951cbc72e803a1cd1cbec621cb50b73ed9a7e1628592785509b1df90970b68305416c51a4168f5a14588c65ae8092048a60a03f95be05a505b69ba7063d6a606877441b0f58419414e9c6726503f7e69be535dcd76416918135dd17a05b8d7640f916a249916623487a2a1a91721eca5420729051416cdfe45e503f35d917a1e8801600c8dfe460a86a9cb916a04e9172459890e9954d7735d917d40ec10e22c933940dccbe9cf50232a39b713cdc1223cd4e2f1c78e2d387c60a3874ffb27d91b1041c43e0414ecf8ed8ff91e1c9f61e14ea71ea8ecd36bcdae3a950136d6816d3d6c12ead54f5713784ce3da4f478e08ac28e94f3fb17a3713b6ca1a9564ecfac1816d3a9cd5eaa84de3901a645310c1ba2584c1f0f79aad2e1cd562d5a8912bdca8642f499b07e8961264cdae552496fae48021106c09aa37410711c810610648ef1a281b68cd455b156a2fd236e03235ba03d227c4526f6489b226889e7fd839281b489f0e1837a863489b830a0920ea9fbd212c89a212aba20e2839a7fe489b2269ec20e883b2825489b7ed9fb20ef9fc1212c37a0e18de1204c5ca80248030cb80211f3c00a10b42ef98282ed196dbbe6f5856e6ee4643af89665179e60a17982ef0bb829210845e71dd8836982a7b67c245b315f8f3d08bc21aa8e41ef7e49f627c9a6ee7c141e328982fa98c417f1539f5105bc17e05b817b37f908505bc17a05f8b86078801600c813a009817a0af816e2e18ad62b28156314917a30c9ba5078c9fe2a188f62a88f9a07b8df2abf41db37f926505ec17a08b91da05f822e16c9036078801600e855e076908649481c2157925235a80162b780322ae8d3204e8d0a6f545b307885b256f822e05f8e0248045b308b817a476455f2a5907508bcdfe05f41e3438817d067c27a0b2417f078817e480822e433817a476819e005803a472895642185b207981ca157a97246981fa1cd915648d45b343390863a990366dc90ce1ce9179157c6e666d86e244e417f05f81e208b90ce2e18ad600c8aca0098f4645e417f078908608b90ce1d7819e2e18ad600c8aca009830215791a6a5c917a05f8c52664455f078822e433819e3f491c908bc1e22e1822e48d8aaa45e42330cb9c2908bc1e248081e205e91da1d095be0058ad62b78ae600c8aca2ae813608ba61226689de078819e2e1a45a48788ee179422f00c802605c41e306781e208b802600c816e)) (q (ReplayFast.packedGroup 6 0x1de86e641893aa1c793cd508e01272e845210da1ee8f7a0ed4f3c77a14ba1b687d8022166859e8049e668a8aa2687b843e72ea3da83b53ab1de8782094848a41893f651684ee13f93ce02e881e37f9461418d06253f945a37f8e0651880ba362881e8d3527f527a151418c71e14ba135122c2521b994461228616184860e51d92924f482fa51b93aa418881e471ce0651c50631cd86e64fe87821de8dc6349946aacc946638194725088bae13381529e19d85122c6e64fe87821de848a86d906237191675c2a36273250631de905e418a23a161858279ea0268a8aaaa38a8ab62c694d688b8d6e51d448b1b98252511873250842531e0877a1b98252371848a459971e508873a4ea821a51bac3e37f9475459c6e612293fa0948dc61e0877a471a44e8f18b2e8d8800a508842249f93aa1ce973a459856a72e573b792856a84d527f0be821a4a4ac3e18f9475471c6e612293fa1de91c60948dc636e8dca1e08f9249fa8765ce856637c9a5e851a7ce7f2573b1e099ea77ea7e6706527f13394213e4d23649f9ff2682a7e65af448b1de82523718dba37287821b9848a8df80223e4970a49fa37e5c291c67fc9a0a5afa7e648d527f49f856684d527f114856687b4f938df872a49f8f92406527f8df8d26b0f820a08681a64ed939a49f88020718636780501b4fb93c20cb82fa4ab8636406570f95296df37ca03a114a249122c5f65c396de3e4971e0088dfe35e848a5cea186835a18211183d27fc448b12294395ced73a8d8973e8178436847573f10fa7595ced13e0f49d095c8e3d61084f931c98f915c7e15288c802210f9ccaa46a0f95c3c5f61d78d26b0f8d5a26e820a0868d9603481a60f496fe48d970b854a232114a0255bfc7261ca93a148dd6fe48d9e655bfc56615a9e095b7d41a510840a1c9848a83ba0fa159856a7f584879139e31094c7821de86e65bf8486094941a51d9442542c726133a151094c77a5bf84861b99476094872651042531de8782094949f862856e84d42531de96fe121941a1b9825287d856615aa0667a7aa268a8a27e10fa5de84842531de96fe121941a1b9947617d856e166859e799a012094a34238aaa268a8aaaa530a1e22c6886687b83ce87a949e10fa5de2029b41121c02212186e6441cdfe51b44871de85f61e086e64ba84869ed950a5b7a2526d285861609e8a441a0395b7cdf288e85861608d6e79ea026441a22d542e1b637ca1c9121c6e61dea60a1e0863e5428d728529d9287d8dfe12196dd542c63e1de86e6159856e15a8dfe35e950a81987265b7c72a5b79289542c5f6a4883d2977a2a27ab52eb54292ea5c28d729f8570b10d843e5c2856e198a27e4bca76a819570b8708d7280797070f4a34d4bad2ea35ca0f54bac56615b856a7f892ea38aaa2635e8b1a849550b9f796f6841a0e654285861609e2e4419fcd5bfe516b0f56f710d843e9fa86629fc56f39faa0e523fc7b223fa5415b4d0de5b48d8d5bad1da57756e7108802ab118ad297756e3154854e2b4802a10b5537445a1c6160a24d539e33600a8421487c32a840859615988968de9fc9122e32a108a60a977a7b604aa756122894629d4a43290859678984467944a43a5fa0cd28ac8ee29d489778d9e261149df50b1de427a1843e78b42531e0877a25586e606982520be82c68de90de00895361ca88950b1c95606982421deac3e0be82c6225d6de21bcdfe4f042c70088d9e25581a609381ba24f86e60a2872a0b1886e2258a7e29096f9225c0221ca828a225a6a650e48973678e86937a9ce50e42c72158a2a1ca828a36787821de89561af824209395365398f626d78ee63fc82ca0b1866ea73814e2688df63068896487943293e88cd54dc1aea8781e62b4800a017806a10b8935539c1ba0a2877a1af886e5be896a26389f20b194ca3a1ac3e937a446516486f0a287821de89561af886e19ba1366d98ef690681820b2486f15b8582809806a079802a8cb9cc916dc02236787821de893e1af81ca2a3828653eabbe8ac8e6a39ca4126d78ee63be8ec290f8f9e16d872a0b1866e19c898e14a8406a04856e160a7de79ea02610faa2688c45b70be80221de86e61af886e54f95b616d820a356ac3e8dea44921bc2fa27a8aa25be897221b8d0256582fa28990de54d45b754f95b60828d5ab0f8a269788606912852a09a8d0216d83de0cb94e55b7c2fa4ee56db77c8dc677b56bf743845270a4bd75af8bd67be56bf5af9f760df9ee15afc3860e69ecd2bdc1f22808af50a4c09205d81720a482eaa1056ab0a586b15a8c57a5aa96a27eb800ea1f56af00aa0d95aac57aaea8d3e2adaa2a16956770729155400c57a40085a68de968d400d67615ec57a4009f4e5aa858a1649ecaaa59f65400c56615b856215a9f8e7b4aa96778457b7da9f4a400857615e9ddeaa59f7d5aadf4a7d3858e77656a737f96595a8dfaea7c968d5a7cc2238b56972b1a3755a4c6a693886b15a3d68e7da9ed21659de15a3d68e7b385a2) (ReplayFast.packedGroup 6 0x159859a1659c8a72ba37a6ed48db373917a5ba47cf5af9c9519ddfca19d8df2508a13519dc6761149a9e8819a9a9f346776979a5a9f3a145174cd9e1e086e61af88da06e80221748dc68de82521f395361599fca101867554dc7821de901a45946770a186765a18ef5406d76e406845273647cf1b9877a1e080221748dca36e8dc6236a37a51987ce54d9fca44f866245e99e29f95467519970954dc78237ca7b66869a169f996e11f3d9ea7fc99e67f98df2198a0029f39fc5174c8da1e086e61f3953653faa1e33e97ca1748dd15f2c7822a595f68a59c1954dc7ce2368022507877a1b995363738a96050913e710856e57d842e2b48bf2a87a01a37ca01157dc00a83c55371f388da008941e1e086e61748dd23688da6a87953615b9fca8f69c1d54de0768f69c411f3c8da008941e1e0877a166832e57d95361f384525f2973e45e996d5f2cdce81d9d3e5e1c1168a547cf54d87821b994fe6a3aa1e06b8ad25cf8dce2a5a0761f381e55cfd73e37455371e086e63689536a87845253f573f1e086e636f94f65baa69d57dca9e27489ce6ac9a92a32843637c8606695a8ba6af45d3236802250787821de86e65cf95f626b8a9e2739a0a6888d8e1ca8d7237c94ea686a8be174573f687895215b99ed57dcdbe00888da1e0877a1b994f65ba89361ca872623696ea36f86e653d8022507878237c95f670656eb36fa7e557ddc167109c3e198a7a235ca3be5cf96ea069ab4257d573f0ef838a0ee9c367049acaa0c809a014a88e5b456eb0be96ea53a541f1e0877a1b9973e67ea02667d8df25078dce5c3541f5079c215c3cdbe5c3573f1e0877a1b9973e69994fe698a152a878cfa5db8dce5c3576f4069c8d5cfc7821de86e6114843654d973a373970a4069cd954dc6e63688dbea8795355ced73a1b98dd25c3994e8f79a455ced17a652570f1e086e653da7e6205531f3738dbe53d5237093805207548db008931e2368dc636e8dca1e0877a1b9970e48d91655c3d31e2368dc636e8dca1e086e65b74a2b2548a295b7e9be5b7994e16599355b7d6e2165a9826529c8e9f396dd5b8cdf270e99327069c3e9f3913948dd23624d89ca254970d4c7c8da371877a1b9931e5b8949e48d56e300886e62368dc64c787825b885661658a4222581169fe8136003a33637c9e6d290c40610d8a415c3c8eea8556e31b988da371931e1e08df252796e215a9fca9fea0195b8ddfe78486629fe8895596c20ab0f549f5aba3354c7c7821de91664c7802237c941d4c7c022406e9829fe970d236cd9e1e0877a1b986be40b852a4068022236949e596931e3e48df250785ae491a7fa7a2541f7faa03a80d843e507531f0a1859a1679dfa78382a610f931e39a565b5149c2216ba9bd527d01a23680221b9902e25487823738dbe0509452205994e53d5453166944f1679bad491c5ae790843678b48db00887821b988da859944e80f48db1b9877a1e088da008902e35ba0667858df207281be81e949e1e0a0061b98dce710a9f613b965a5ba92d535bc596796845210d9bd67ada3de78e48db2368f9235caa35236cd6a491810237c8d6e2368d7a514a07a81ca832527e0769fe9c41514c5967ab9eba796a8321149eb5236c8da859944f1148436738a24e8f7a10535bcd6a35c8d6e23685ae7a09e8a790a8321149e85236cd6a236524718e8d6a0088df2513501b1e0877a1b99062008901a37f92463e48df24f9944f0cb88db2369fea80ea83280d843e708941f9fe9fcd406d3ee406832e1ca9e0a819859e3e453db102929a1659fd54ead4c237f94b9418c6e6094a5ee418529f2ac8ab64a0e5ea10b506312286e609496d2287875e5baab420348782418a3b22ad92821d780d24e993f61de81c64a6943e38194394a6c40a1c99e314a0c81e1f293aa4a892a64a692824a7832e23f87b281a859e80a53ab4ea863605088154ead3da4f893e64f781c623f50631228d5a1dea51618186e609496eaad0801e41893f64ea93a74e992a54fdd4be4f3ce0652e53ab094848a356877a945860600790621b9875e5baab4203487824ea94c650e840a1c9a7c94eac1c6094848a356877a945860600790621b996d22878e0652688fe52a50633628b562078369122c2521e0877a1b9abca8efa31615396e200a800e12296ea5b4a54e28790624a39456516944e07188fe5145063418861218392824a9881e4e9ce064aa448b1b98252153800e00a96e28c5a3beaf287821de848a418861651d941a1c7813624d50633e4871e4fe81362054f9388e9e7a16ba025122c6e6094854e003802a5b8a3161e0877a51193f6518814624d88161ca863e4e982fa4a34253094848a3e487261c7941d3e4d0623718dba37287821de916600893aa69c8f9291397394eac77a1e09062371916636e8dca1b993aa4f38452519da063e453cf1b9877a1e0906237191664ea9422159a05d4eae44e8f1a36200293aa87b856a7a653ab10f842271b51674598021418c48a0948782))))) (q (ReplayFast.packedGroup 6 0x2059a667fa88da49145d313e846e33e8782166859e67a9dfa2369c1913ec46e33e8dbe3718dce1b98cfe2548782859a0066a4973e35b446f33e8dc63b087821b9846e10d84fa8419a5635b88da92b44fb11b843633e8dbe3718dce16b859a5ce901911bc1423b09c161b98cfe1e08cfa2548ec22058dc671094528ef85d206b92360fc85ee10085bea878d5e3398ac635c867611b83761d7840a64d9aca3c9864e3b78f8e4418d122c29c2e01b8822079a68290084f9441c95616d81a53c9c22206989425e7818e4134cfb1b98cfe3b087825f2913e3c9910633e90aa167949e81d4cfb8de8cf9441dfce10fa03542ac89610f9e0d33eea1e06b8cfa9e68a963744f2710da982114859a487a12933fcec211b87821de80223c990aa33f91063728dbaa619466198917e6789fce15aa7e6225510753fa07615b85825bd9fcd33fc77a1e0846e3b080223c990aa14b85d23718dbe40b88da26b89d22738a9a69285fe33f8d8e05b83f2100831e4ba8b5660286fe3d750ab2058936159856e1989fc67f88dc644f4f270088ec21e09fca371902e53f8f2623690639e89c613c9da3e10d99f13b0c6e6108a5de00a8ad28ec8f263b080213c9cdca2a58ecb57d902d3b0c7821b98fb2108811600aa5de2b4a3b2214812a002ab868ca8dd23b0abce29d485321499353b0c7823b0a9bd17ac45280585ea3b24a2b1149cbe1599cd9214c8521149a9e1599aa5214da661599a5d19dc46e1e0877a1b9825219d82fa00888525b996fe4e8840a133a0d5214c46e09480221b987821de872a5b9814224d4677122875e28a8676034ab4250647cf38194cd19dcf2628a8676510894206987ce50d4677094846e1e0877a1b9872619d8d8606b8422075805e24d467711b87261af825214a8f2619d8a2a0c9848a1de86e642a8f9241893da42493c2108a60a086801a002885142ac46e1c982521e0877a1b98dc653993da4594f2728a825211b877a1b992864ab89420699062539928a10287264f6a0f928aca2a37f92a528acdfe18f846e1e0877a504950a50e4677367828a1caa5ae98f446f1b9846e19d8a2a2c5d10651d4a2b11b86e64a493fa250946a06987cf0718b1519dc6e611b848a174946e3818dfe51ca56a51d446f17487821b986be19d802211b87ce28a8dfe3c990a642a955e436a54ead08d26556a3be13f94fd3c9ce2639a9b5e5b38f26953ab42349a3be20794fe13f80b93c9c27ab22974d28ac67606e846e0088a961e086e60bf8a1a9288dba3718a2a3b0c782508913e539a0161149c2215a9c1d28ac1ba92896ae9eba76e8cd81365afa016045843e11499e11f3c02219d8a961e0877a1b98a2a06e81be4d38a1a9288dba37181425b787cd28ac46e1b986be555827a0a98e6a6d7ac8a5d149f3250935111bc02219d8a9625186e61af8a9e0be894227c98524d3863e06f82a611b8e72507970e3b08d0254d85b927cc6760be89421b986be27c81be28a49f30a9a4123e789f228acdfe4d449f337fa48a60f467700885d21b986be28a8676072934a0be98425548a8609e82b239aa4126d78f9e5b38dfe48897ae6129542608467717487821b986be19d81a609382fa10089f23c992cb9d198493c9ebbe614955e27a827a381a2ea615891a2ec982d27cc7821748676069824e10082fa1b986be2eb8bb64b289f23c9984e13f81427064f273c98e269048e063e7922260a52cb6109552608827a24689fa8ba49f31b986be4b2982655589f227baa814b2c6e61af89ea27ca42a09e8f27381955927ccd02166941d19dc6762c592c919dcf261b9a74627c86754b2cf261b9984a19d89ea6144f271e0877a1b99e0a3c992ca37c9e113c9de023719e16050945128ac22206f81a611b46771e086e61af901a29088968ca867666a96be5b88dca36e8a2919dca8e11482a67a18e721668f2511bc78211b8676406c7821b98dce3718dbe40b89525b88436406a3de64894f511bcb161e0877a1b99dfa7809e0a66799a218f8df278492ca3738dbe53d9df611b974d4b2d31e77e4b171e0877a1b98b1677e9e0a37c9e124b2931f6eb9e0e9fe843e77d52cb1748dc6362881e2e9a29d2c5c7821b98b163738dc636f902e25496d226b94f640684365b8501b78b859a78e4b171e086771b98a4222586765b9902d19dc7821de86e63728dba54d94e61598675174d6ea17486e61af93d25378b16250961a37f96112c5c6e617496ea4f486be04094de4b281be1e0877a069960e4c795fa582961a2c5863e3719e7a4069e014c7d6ea17486e658386be4f4810253781a64b281be1e0877a184a52279e9e0266b99b2491931e406560b0a98e72904a43e3e7878634090de28796124889609537c2fa58494de2a1827a0ac8e6a9049b5e3e796ce37f922257e961a582a45e38196155bad6ea5f2c7821b98142508576f371a9f55c2ca2634090dd5bac4ee00856e3790859a79656bf5af96e2790857e84b56e3165856678f56bf7faa87677e54237069c8e) (ReplayFast.packedGroup 0 0x4fb5739c1a1119c5d11bc0223b0878233e846e13e85d2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7316170302288301060),(8,44),(16,22859012653),(17,4758338403678032390),(22,17143550808729),(25,31865277069),(29,15146926024837),(31,17142330241684),(33,1108825958294313782799),(39,4439367835569164935),(40,25675243146),(43,16724382278824),(46,32260022326),(47,13041441309),(52,14590178000940),(53,32241648174),(54,1792384319381897815178),(63,26887663753),(64,44062760),(65,20493046666767),(66,1750392832935080982),(70,605503770734584722433054253),(71,3981133779582493),(79,37031556),(80,141),(82,16593130184815),(87,6676547395103),(90,51199119),(91,105667),(93,54082703),(94,51180060),(95,3429292538468006962),(103,19662099986958),(105,55652501),(118,32263434864),(119,19248980439572),(120,17137095488136),(122,19253279078937),(123,1116234287738172089122924),(127,32273441417),(129,5047133657292880409),(131,25543392915),(135,161565),(138,19248976242696),(139,6697837124992658),(140,6696319497820713),(141,4087237056412185),(142,7050297304174601),(143,62215818),(148,13288272904732),(151,21515020424),(152,14595548852871),(156,1182763120097559780877466),(164,7261269054791305),(166,6838640511356036),(167,8812203233879211),(169,38133578260),(174,9997661133616148),(176,4921350010118616078),(177,4257602199915354644),(180,21649759878),(184,8460291861996197),(185,11016497343630),(186,13288402138265),(187,13081709985951),(188,13078217174158),(189,13078081645710),(196,1967268544432590345),(197,10915271776421398),(205,44124804),(206,59855013),(207,30645766788),(208,32931145381),(211,1108825958293239254543),(212,20217633197577),(213,6676138442269),(216,24471752326),(217,30917873831),(218,30914203270),(219,33483477621),(220,30917873286),(262,32124522121),(264,48846474),(265,31455794855),(266,61429386),(267,31455794826),(268,31858448015),(280,5408123596130246189),(283,25953650849),(286,3428939870916075016),(289,4420224369993208852),(290,13288273953308),(302,8494304916230792),(306,5766898775356103197),(309,16795512674384),(312,32237453873),(313,2995146723179033),(318,4257602202084859949),(323,5390250208644323368),(336,16797136160921),(339,25012299410),(340,32529542323),(341,32528492178),(342,4313724856513952435),(343,28639590047),(350,25279680672),(361,32798492832),(364,23932717589),(365,3483439843048191517),(371,10911423485731878),(374,15147331832453),(375,10911423485725718),(376,25682597543),(377,3483441563472314527),(378,4257672156340836901),(381,25549431974),(382,8326480936477),(390,11263473901919785),(392,13214579453972),(393,43327117),(400,17074686582824),(401,11056284543244829),(402,6330125138452),(405,8776878598490248),(406,16791481948180),(407,29980394046),(409,11052161512006698),(410,32935873173),(425,13081982624938),(426,31859234459),(429,9998210889430041),(432,17067426218557),(439,7436158243466800),(447,8531211309384866),(450,19662506835482),(459,32798500004),(472,5439181568520),(474,5849887816217),(481,23380213643801),(487,14327059314675206),(494,32262643758),(495,32140282033),(496,4403973803595639497),(497,22455852682),(498,30657319109),(499,17074673992220),(500,30654171780),(501,8495405637407428),(502,30657317508),(504,22967089926670),(505,896327513970438060570),(508,4439684908055109270),(509,2198916836179791387780),(511,15833181032070),(512,21029),(516,3212337508568026660),(517,6204153847115821),(518,24472538767),(519,33484300969),(523,28103232137),(524,44898948),(525,25954172462),(526,16865856432805),(529,15970888681608),(530,15966584522793),(532,4259256418945800237),(535,25953136304),(537,60140233),(538,31461054090),(539,17063662074908),(540,7984500733469),(542,7731419430710704157),(543,22829382801988),(544,510865574243483033809940),(546,31858448010),(549,2179892327468521247764),(550,4186670920545378345),(551,5781250957926957),(553,16797136145029),(554,2208392868298450875530),(557,8811239142405263),(558,2310156276534588814479),(559,16383207118022),(560,14321487285390),(561,16383207117966),(562,16383207115918),(563,16383071587470),(571,32932980379),(575,6677217972756),(589,3428939870648695853),(592,65383064),(595,16317849118379),(596,55407795),(598,2713465319602713),(600,1749582213826227220),(601,850138489812765391385),(602,11970670340647444),(603,16243075664012),(604,11969020535539732),(605,15147331848340),(606,1173121464749014554),(607,16797136160916),(612,32812922551),(614,1749582217047980564),(617,6673722522137),(626,29980432446),(636,7507073510175768),(641,8707407369032345),(642,33337213048),(650,8315762683173413),(652,8316453934667821),(654,28508236431),(656,8315626316912165),(660,15212555105962),(670,8530729332982897),(681,12674635349135400),(682,10623418927),(701,3418389980396057),(704,4087445900508701),(705,1587452352362983956),(708,17144227412181),(709,33334785052),(714,11291483462185),(716,33483509464),(723,4494185912330713250),(724,8213862748890262),(734,28496179220),(735,213845),(736,181077),(737,33480855193),(738,4367979984651125922),(743,6767926818668601),(750,13080634409022),(751,8742248285561509),(752,11014997555737),(757,15965241819177),(759,8354875116201114),(765,33737496202),(770,25028547105356),(775,31333109385),(781,5318195852086909998),(784,2687562530674194966),(786,63037134),(787,16799285475515),(846,16724383329942),(847,32931145365),(848,16243074091148),(849,10915272582786585),(857,8741009044106390),(861,99886),(865,39922315),(866,65399016),(870,17143552896681),(875,32670840503),(885,64084156),(888,2713327209560602),(889,221977),(890,6415673073930374),(903,8739647007),(904,276136600307031751799606276),(905,9999035523676692),(906,59853461),(907,14779444765),(908,207625),(909,3241090911319065),(910,17136959694984),(912,1755833985929707070602),(913,217873),(914,221969),(915,15207769473322006),(918,19323200223764),(920,8671391780514953),(921,19527747515417),(923,28668385311257),(926,219933),(927,221981),(928,19526673773588),(932,2300843185038520583330),(933,221983),(934,199463),(937,54625950),(938,217901),(940,211759),(941,12804412702248),(942,7933278745),(946,16796053227659),(947,13012050987658),(948,1736990112672209195556),(949,164637),(950,17212674248857),(952,204601),(953,211771),(954,14595390725148),(958,14539541818414106),(964,222017),(965,22995357317),(966,8140671665646738),(967,201541),(968,49369253),(970,2236387737540332700700),(971,213837),(972,17070909859886),(973,13148413566601),(974,32244031534),(975,1144975072032787807147140),(976,217933),(977,22995357327),(978,201581),(979,219981),(980,211791),(981,50356783),(982,104107),(983,32260014646),(985,32806896315),(986,50364460),(987,6803526734648457),(988,219989),(990,14539266403634198),(991,539329297475363698656260),(992,204673),(993,208745),(994,188199),(996,8598065540791352),(997,8174891275718697),(1001,14869216962696),(1002,32125834919),(1004,62223531),(1005,32798492820),(1010,10911011032551958),(1011,3102075033760788),(1012,5849894108701),(1013,65373845),(1014,4087445900507674),(1015,7755433907398793),(1016,14592978746911),(1017,2092772301328890390),(1018,2995765608462873),(1019,23376050819604),(1020,211839),(1021,1533938094002418198),(1022,11969020128410137),(1023,31871303857),(1024,25281777824),(1026,32805857988),(1028,63014542),(1029,16240655538221),(1031,32810014841),(1032,5849485163033),(1035,32795871380),(1036,28639834772),(1037,32132915855),(1038,16452050296461),(1039,6204153852401709),(1041,16243347257010),(1042,4259611841992947874),(1043,6676542143001),(1044,4402421487771888176),(1046,7332598127612041),(1048,3212767088534905901),(1053,29579114143),(1061,25819955855),(1062,25682068111),(1064,17137495516292),(1066,1116104871663883416520724),(1069,26873209416),(1070,3417908545601053),(1071,11970670339856969),(1076,16793237014676),(1078,17143552115874),(1079,33484288183),(1080,16519543431756),(1084,51190404),(1086,63037157),(1088,17143552112802),(1090,16240655495213),(1091,65351829),(1092,61962395),(1093,8601228505281061),(1094,9998691795745306),(1095,3419218116632590),(1096,8315216172445741),(1097,17143550546585),(1098,850137609374258180628),(1099,65035292),(1100,3428939867407014437),(1102,5992632068366893),(1103,8315216172442157),(1104,4439647520219540623),(1105,62212740),(1106,4258024827672092717),(1107,8495816872381069),(1108,51151388),(1109,2713461426760724),(1110,2105997087206264822292),(1112,4258022345425574443),(1114,1035021001272032513551),(1115,17209454072986),(1116,14521590422153),(1118,55388813),(1119,55399466),(1120,31319215753),(1122,2291005908501770043401),(1125,20218437193225),(1126,30913940105),(1127,15966584522796),(1129,8456771293439527),(1130,28667437921305),(1131,33619815112),(1132,6766951976423452),(1133,6673179359764),(1136,12529534795304),(1137,16517664371740),(1138,33471381588),(1142,33484271257),(1144,164667),(1145,8316454741559356),(1148,12942928595084),(1156,4294052922707957263),(1157,31316855445),(1158,396900595139718002742319406618),(1160,47270105629),(1161,3981133376929309),(1162,13766482530950),(1167,8391709441565),(1168,7472289619653141),(1169,3176525667124664869),(1170,7472301440252437),(1175,8671255282406038),(1182,21656985680410),(1183,8598067427179568),(1184,16661569169067),(1190,3428727238470425108),(1191,30784710315),(1196,17133067354166),(1201,605513308098220364005706884),(1202,17070933190714),(1208,576683178055931193479706),(1209,39922311),(1210,1154013075274284772128301),(1211,4186389445971357828),(1212,4402210521931114555),(1213,61196988),(1214,16517133811766),(1215,1002823090565919553632792),(1217,19597012516381),(1218,54075021),(1220,2291221729437341727257),(1230,33341648985),(1253,8742237385048600),(1255,31720030348),(1257,32252114968),(1258,33341614108),(1265,8460291593560743),(1266,7472305491460142),(1267,28483823644),(1276,17213354010290),(1277,32267872284),(1279,19662099986966),(1280,26893916232),(1281,63036135),(1282,16452051345033),(1283,3429010637326147623),(1285,19596479599124),(1290,2995972842207770),(1299,5780426326307364),(1303,17143945318031),(1332,65392839),(1333,4494186877221950114),(1334,6556822718406184),(1339,1178151740606210692957338),(1340,8599304377770032),(1342,11424001565),(1343,16791489300528),(1345,8597242515583536),(1347,4258094783294110765),(1348,29979405375),(1349,29980980287),(1360,33472999081),(1362,849723348855522605594),(1391,25953123993),(1392,32812422876),(1393,47270115401),(1394,8668437381196947),(1396,19734845469716),(1397,2310192798877575644322),(1398,11056284949048861),(1399,17136162006681),(1400,12806294371880),(1401,6697837125517471),(1405,55650955),(1409,4492424285449174681),(1422,7472853366646793),(1426,4330926289629263912),(1430,17136699139225),(1433,16796053227672),(1434,6697974966025276),(1435,6697279020365367),(1436,33618507837),(1437,2995971356899862),(1439,14317584990288),(1440,11566103690792),(1441,57595148820),(1442,31733151931),(1443,25276006548),(1444,3429363253768696978),(1445,63824111),(1447,7773234159133),(1448,6803734513930400),(1449,8740315381147688),(1450,8809175004828831),(1451,75405),(1454,16593392080073),(1455,12255732246576),(1456,33193800340),(1457,8777492768830100),(1458,7444245411029359130),(1459,38400704029),(1461,17133872687239),(1462,6660861335754772),(1468,6274508072182317),(1470,23380216818196),(1473,61165221),(1474,33468265077),(1477,16589230019183),(1479,8316593524210744),(1480,4511425704497869995),(1483,13448829772528687),(1485,1876493624525753364),(1493,7261183391841807),(1497,33336361006),(1499,8353843107932301),(1505,44903053),(1506,17070110555663),(1517,17142341011592),(1526,8315629299898413),(1529,33738286738),(1539,23666966573),(1559,4330717392616596032),(1571,8742242753757760),(1579,14183085425233),(1584,16520375747153),(1601,65134784),(1602,7857613177377294),(1603,15972892217385),(1604,29976774697),(1605,30645766793),(1606,24471752335),(1622,4439155489700911166),(1629,32125833383),(1630,16383202629712),(1631,33330060328),(1632,33348968476),(1635,33336360988),(1652,22580318236),(1654,13766487779977),(1664,7859057904404525),(1667,12806282048566),(1668,8318861535430701),(1675,8212343651896452),(1676,31316856454),(1678,15349722466349),(1691,62740111),(1696,72327),(1704,61164169),(1706,29955741711),(1707,30914203273),(1721,19253279085081),(1725,19254487038489),(1727,4512201205134494340),(1734,60132028),(1737,33484280489),(1738,4294123993434185224),(1739,83597),(1741,24202295917081),(1742,30648126089),(1747,17075369240229),(1749,33614573781),(1751,211743),(1762,1737170469836129591343),(1883,7984500744212),(1897,1811173830294194124847),(1908,1736990112672211292710),(1949,1921853942472090087977),(1951,3419216097063446),(1974,4402420664750877220),(1979,22279223282185),(1981,2995146326817305),(1986,8385997507206191),(1987,25819970227),(1988,3418941755776543),(1989,12253556139033),(1992,11014997553684),(1995,25953136288),(2000,8742042127131304),(2005,8706511868364936),(2023,16386965454961),(2036,4258024827678390317),(2038,4185967233640484909),(2070,16792832002196),(2072,17143945319077),(2083,4494115958587740834),(2086,17143962128088),(2103,2180108711771348426797),(2106,3392981428257447469),(2116,30659676804),(2117,8316453904472613),(2153,12804817228932),(2155,1443936746956665878),(2167,26887657097),(2176,8597237661983781),(2185,3392558803611570697),(2192,4295746323640277048),(2208,2199422119911302156368),(2209,2272956331817456446089),(2212,41492101),(2213,39131786),(2214,32528492181),(2215,32275028708),(2216,61688469),(2217,22827905619012),(2218,1660425362308608534),(2219,8738942885097529),(2220,19528694905364),(2222,8706509853774489),(2224,32805040788),(2225,25543124622),(2226,11056284949046301),(2227,17132664728712),(2229,16383207117454),(2231,16383070510219),(2232,32810025081),(2234,3418942151603220),(2235,174877),(2237,8811377389573274),(2239,8425243860378778),(2240,16933634019990),(2241,65885834),(2243,17209454042763),(2245,25012299429),(2246,13150835009189),(2247,62740109),(2248,32932193957),(2249,16861685962389),(2250,53310635),(2251,43326090),(2252,51728549),(2253,32932193938),(2254,1533796807164049945),(2255,8777844829810342),(2256,101029),(2257,23801450149),(2258,32274499755),(2259,61165733),(2260,55675557),(2261,52529829),(2262,59853453),(2263,59853444),(2264,64309901),(2265,59853451),(2266,19526681901588),(2267,6885800841249578535),(2270,32932193941),(2271,64311461),(2272,30914203279),(2273,44124813),(2275,6415673073933960),(2276,13150834216613),(2277,17143548964505),(2278,11263474171670064),(2280,8811378329066116),(2281,61429391),(2283,3429009538082956319),(2284,32529540754),(2285,25414162053),(2286,32275027177),(2287,25012299413),(2288,31319215759),(2289,64309892),(2290,17131724417160),(2291,581386830296207356271087766),(2292,17211738929340),(2295,31858448013),(2296,31871062705),(2297,8742592823282856),(2298,31316856463),(2299,31585291913),(2300,32275025067),(2301,8142874722520726),(2302,13078217174155),(2303,24202299088921),(2304,33484826837),(2305,147229),(2306,1659510221278818836),(2308,213789),(2310,219935),(2311,8777776389260450),(2312,17135753573012),(2313,17137095488148),(2316,174873),(2318,31862131332),(2319,215893),(2320,9998695289338394),(2322,33484826777),(2323,64309909),(2324,25146769567),(2325,30922330279),(2326,33484825289),(2327,33483494071),(2329,15212553781407),(2330,13287462878874),(2336,32935873156),(2338,47270107673),(2340,146201),(2341,9893138809500692),(2342,9998692604721684),(2343,16797136956100),(2344,16797136956052),(2345,2198555448270330287631),(2346,39922317),(2347,4401504215877573157),(2348,211767),(2349,6626779440683053),(2350,8777913827689634),(2351,215833),(2352,181017),(2353,215863),(2354,7588217796536591382),(2355,32806893723),(2357,37033097),(2359,213819),(2364,14658763566228),(2365,14661852410516),(2368,19528694905369),(2369,25146769038),(2371,38401764895),(2373,65398935),(2374,3419216097851930),(2378,435058354614234811218452),(2379,3418323278641678),(2380,25813872688),(2382,13219286302360),(2383,9857472864203286),(2385,2310335292417660244127),(2387,65383060),(2388,19532855917076),(2389,146193),(2391,17279518606498),(2394,17143544238745),(2396,38400704026),(2398,9857679023157780),(2400,9998211568384537),(2401,42159861277),(2402,33481142455),(2405,8777497066160281),(2406,14868009003144),(2409,16930138055839),(2410,2273154701721233337481),(2412,174925),(2413,4185966542411823145),(2414,8777841881485974),(2415,17144231355081),(2420,4439684908055106198),(2421,8353980147661466),(2422,17135753573000),(2423,61437099),(2424,33481125529),(2427,48850603),(2428,50161323),(2429,10351428197436934),(2430,37558916),(2431,4403621339513583778),(2434,48846479),(2436,13081841052814),(2437,1145039672863351646028962),(2438,1108825958292836601350),(2439,36544749576),(2441,1088251226835910505612442),(2442,2784866206236182),(2445,55624285),(2446,30654171789),(2447,38401752601),(2448,33193800328),(2449,19526681901594),(2450,47270113357),(2452,1755653235342194531885),(2454,33468270233),(2457,17144230531737),(2459,8777498683327641),(2462,14868010840712),(2463,14863981678613),(2464,16593256024708),(2465,3898158518852987012),(2468,8316453933619245),(2469,11688645606021659),(2472,3418941748950036),(2473,38401760799),(2474,38398606870),(2475,11566520275590),(2476,38545963081),(2477,1071571583011993445396),(2478,47270111824),(2479,16587347818665),(2482,17143962131121),(2484,5066202005209113622),(2486,12943195455636),(2488,61429389),(2491,6556808622396967),(2494,63824109),(2495,9857682921763350),(2496,27702140550),(2497,62740106),(2499,17143423148713),(2501,19662099986969),(2502,6697968765262365),(2503,13288141057712),(2504,10035942191043610),(2505,13764332950150),(2507,17143550808771),(2508,16513107279896),(2509,6626775386840621),(2511,32275014287),(2515,2861375151289443315222),(2517,33350342356),(2519,8176613290488468),(2520,8809381163263135),(2521,27686410886),(2522,62212749),(2523,15147331820165),(2524,8600134121500818),(2525,8600134121514648),(2527,33484804777),(2529,8495682662785167),(2530,24989695519),(2531,9576824807895566),(2532,8774124707282998),(2533,33617726165),(2534,28493292685),(2535,62214309),(2538,15147331820170),(2539,8811378330675853),(2541,62747819),(2542,46484105),(2544,38129646100),(2545,16587347808928),(2547,2310156276534584112299),(2549,37730925076),(2550,8323117890073),(2553,8811378329070221),(2555,16312060640312),(2560,5992634760854061),(2561,8742248285567144),(2564,7983292773917),(2566,12938083881532),(2568,31853726340),(2569,26873209423),(2570,4258096021049998381),(2571,99981),(2573,3392910653373043239),(2574,28494080651),(2576,22588495497),(2577,17075377129693),(2578,16655125669525),(2579,3753621256284446765),(2580,3392981442373903405),(2581,12523214760988),(2582,32274470565),(2583,61180553),(2584,1750639124755791386),(2586,65383108),(2590,37558921),(2591,32931145362),(2592,12943195449400),(2593,62215823),(2594,14321487269511),(2596,33484820633),(2597,15972895377449),(2598,29975465615),(2599,32122162831),(2602,11566095552542),(2605,32132126375),(2608,10351839440555529),(2612,63037151),(2613,114319),(2614,10351222039006729),(2616,22565638172),(2617,595884162545024490019558532),(2619,58556577),(2620,3826102565609973824),(2621,7471893155184156),(2624,17065010299432),(2625,7859057902819373),(2626,8318859110013477),(2627,32927468173),(2628,31316855437),(2629,17062862815768),(2630,48846477),(2631,32939018893),(2632,25009410213),(2633,31853726349),(2634,6556063871077508),(2635,60642954),(2636,62215821),(2637,8318861532272685),(2638,30914203269),(2640,11016497345166),(2641,65134638),(2642,32273425033),(2644,8740318602373184),(2645,17070934763584),(2646,33337213025),(2648,7050081463474752),(2649,2179892323954302148141),(2652,17140997254809),(2654,8315629294612525),(2659,16587347284640),(2661,8777495992421512),(2666,44911245),(2668,13766481484425),(2670,8457467893940278),(2671,4257601787620514324),(2672,33612189861),(2674,5660817893910927901),(2675,5660817893910927898),(2677,16524672603278),(2678,13766487773828),(2679,44124809),(2680,18702447434271),(2682,29175148198),(2684,32927468164),(2687,8314526829172761),(2689,29175148210),(2690,29173310630),(2691,6626917656584213),(2692,12806275497503),(2694,63036067),(2695,32529540757),(2696,21243959942),(2697,62212757),(2700,25785824797),(2702,6697837124988050),(2703,21243958409),(2704,16930540702873),(2705,21243959945),(2706,2051487103507484191878),(2707,7297070828166278),(2708,8210144768897684),(2709,13219129228831),(2710,12519846739487),(2711,18702051598344),(2713,3970782154280478853),(2714,8455809230996017),(2715,4169151857939541654),(2716,8494304916230809),(2717,11553609112604),(2719,4438310239204883606),(2723,1958964513591634729536),(2724,16317309628629),(2725,32927468181),(2726,25550747299),(2729,15146926027397),(2730,44124821),(2731,7755433907398788),(2734,28501166741),(2735,13216719863848),(2736,30784710290),(2737,30784710277),(2738,16797136145044),(2739,9997661003594266),(2740,42807445),(2743,9997659120350228),(2744,4512342014166149308),(2748,185145),(2749,44073521),(2750,16519568335424),(2752,8777914768786594),(2756,4438204754808360086),(2757,61164181),(2759,33481150168),(2761,7984500744217),(2762,8777846453816024),(2764,6677218491423),(2765,32274994855),(2766,605626829883528584093316246),(2768,65383095),(2769,8458843625662528),(2771,6803663240380553),(2775,33476149947),(2778,25685218954),(2781,20843670148),(2784,3241230900935193),(2785,65893547),(2786,17066897736249),(2788,8316454739974189),(2791,8178604278108836),(2794,16656067552917),(2795,30914203275),(2799,16262658077),(2802,32932195507),(2803,55388804),(2804,13288406597273),(2805,31316855428),(2809,33348997160),(2811,12803069782666),(2812,17074683953182),(2813,54077071),(2814,33484298981),(2815,16386830994574),(2816,33483240145),(2819,27686410889),(2820,576978380145319107376148),(2822,5640446100970116),(2823,12392677319422029),(2824,32932193927),(2825,16593533641416),(2826,3898579699181883524),(2827,8495265103564431),(2828,13288409742488),(2829,13288005778584),(2830,8775501783052946),(2831,17136699139222),(2832,3377775690885187002919),(2833,16655527532178),(2834,27699004047),(2835,17144220045977),(2836,19527755643418),(2837,61170341),(2838,24202297252425),(2839,49901219),(2842,26266698544687),(2844,4494045520730370728),(2846,4088064375798298),(2847,1750639675316133407),(2849,11360228681861),(2850,38398606874)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32053,get4 s32053 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32053 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ed9ace0899c8d557c7a61ea88be05b554f00895377f49536553843a1159fdd553dffe1129fc554ddfd2845845a837550b290802153ddcc6723845673654e7a84953e1c79555504d4e61b386ca50454e75ad86e251b54df14b9f15527cdaaae1546737f98e5514c6e65a2542307a953942fe4be07a4a8b2a290bd27ccdfe27c541f3ecab86377541b2a58da23478dd94fed3fa820843682253fb113844281f538b37f93894f6cdfe4ab53c337f95ad4dfc73a5e342ab9c5827a3a1a41206f82a944fd13e9e28726548532f72b9cfe10e9c85452d32e4529e414cbea0e452d32e16391494cbde461589e3d458dc8a15a9bb5452c56a84c50ab651993e10e9955290d14a290916271f8a43115843e71a48972258a4242a9df94c9c47e8205293069aad24a4531f1679ee94c3c9468bd52f340f80214bac01200d81e54a4e55e575528b2898b32907ab029124257095abce8a15287108a5de006802a2b08ad20daa3b217d527f007800607952370159145487ca26437820a908a37ab0f51673b78116227514f84ba00a114a1c544fe78a555510707281be4d250332868ec1406ea3a18181ae5b04f8f92e8d8d3c9c9021ec887d3b7c0423c98ede7cf4f270109f253b7c4367b94cfb1b98fb203486e62368a13a46889f6f9889e70145b7034879113ec04ea1eac19122d13e13e4487108a60a04a82e5034c02212186e609485be03482fa1228a121c78736554955602f954d11bc0566a882c78f18d89034ca121d780d209482c61c784850b1c77a1e0846e09486e616fa316122875e28480d206982c64d281ca16d9e7a799856e7a7a3626f145b709485be1228a121b9877a1e0846e8c5875e03481a60b1934a07285b633e42c716f861206f9e7a7978df21729e8a7868faa0b14a1311b8ec22848a1a279a342a1a825216f848a1b9a3161de86be3b7a5860a1871e3ae8ef659b8e7a991937d3b7cede4d381be9f581e93b7ca8637f935260b861207d9e7d3b0ca9620ee34220e4253094802135bc90e41342c70b1a76a6ef48232a5897d0b2c2ca78ba106161a0e50b2c2ca78e856a83d42cb167856e78a425311b86e60b28252208a322913a3622368d6d208c25212186e611ba3421e08822373aa269da914625f800e01588da35ba3b27178ec26ec4d6f7199bb215a9c61208c2521b9846e1e0882205088da718a97a344c56e72148230ca8cfe2088ce7a5e9c861679bb1094cce606e840612186e61de846e19da3421e08d123738dc69da914625f800e0158ede1338ec28ec825217d81ca35b4edf723859e72b4ec313384fe3b0859e7339ad22578df206397927378cae7344ec32b48ac66b88df20639d4274b8cae3114d13101846e1e086e6344a322208a97a1679cae10f9d3d344c7820508d1135bd7964ba9741344c406a5e856a72f843e7224ce7101848611b878233985b6913aa26050a97a541843e198dcbe15b9d3d16dc46e1e0866210f8d127a19e6a6f3856e8d885b5344cdc69da8659339c6e61de846e19d87828c88cfe2088caa451805616d9bbe6ed9ac213384fe37c8d720639bd25e88cae6f24cab6ed843e6f348238d696aeab045b77969bd610fa76a7ad448711b87821de86e62368d12121882232a85b6339856a8d89cb9344c7821dea32233f8ce723685b6339a1221679e31339cce632a4cff38a8ab6a874ce716d859e8629d1610fa76a89f45b79fb971d121c5b683b856e15a848684848db97784222aca36516dd71e3eca0f90cad29e8eda35d0b2c2ca122846e8d086e60ca88da16d97b2339a86a5eb80be5ea45b7122846e8d0872a16d933637f933ea1a933202f932d16dc48a11ba3420be85b640c9539236c2ca1b9846e8c587821dea44eac58d8a339872a23682fa54f8dfe5514ce768397b90cac46e1e086e6088832a339a44eac5806aa898d86362813686997ba18fa979339c6e60ca848a06f846e8c5878219884ce5c646637909e3e6ed856e8d89e590cac48a1af81be0a98e763aa82220b286e611ba3160ca87821de88da3399e3e198845d339c6e61de878211ba316122822223681be0b28cfa1988ce69da9bb933ec6e60509922196991e6ec8df23728dba9f39bd1339c66210f9e69236e44e01aaa26361813686992f2a5e856e5419c6210f9cbd0b2c48a1b9846e8c587821de86be2368d9e0a182ca06f82a639a8ee619c8caa208e44ea89927e10f882132ade4a6f1843e9da9e990b2c48a1af86e6236828636782ca0be93362a182b239a8ee6a73930d0b2c48a1af86e61e088da0a18d9e11ba3421de82fe16d82ca5fe8a96286883b20ea49d0b2ca8637f82b239aa4126d78ff23e78e0602e82ca54ea86a55142cb2a182ca4ff898e2688aa237d88d20628c1a4539c95236c8da4c982fa5ec952e2a1827a0ac8e6a9049b5e3e793fe2638aa224397a9236c1be0a9a4123e797b292297a9208e1ee88c856e89f467719d970617da32217b46773568d8a365a32226eac3d17bcd5a9458605174cbda32aa3b9) (ReplayFast.packedGroup 6 0x8086763cc45e70318d6e0478af601682862a48d9e5fe871e17998fe90981ba1b3ac11179c11e0318d6e2bd97fa1c78d9e0a182fa5e386ce185852e5768e2e4b88eee594a4c614485ce1e58346120849a179a0cd2bdc2fa0acc7461e4851222d4197a5c9605047cd6e0168a920478196554984237f984a0d597ae5b89741065cd6e016811e2a4819656993c21b382b239aa4125c38f9e54e9222917957d065c0c635b805a2a48196008911a39a9b5e9a98e5d065c11e2a4820a2bd81963cca45e9469769065c90e2a48722b1f8196279898e02da67e4554af7047978e2bda6a5397e50e5c94d6f0318d6e08082fa3979846495925a63e96ee581867620d4e5f39780c635b82fa37e8e0663f924e494828e58197fa5a7883535bc05a2a48d6e611811e1b382b239a9b5e56a4d6f3978d6e0168e06489978d397ce066104d6f51795a52bdce8690486ce9914677008814212182ab1029be1065e6a60548e8e3918195047c27a0a19551031c05a19d80c652e92a228086e64ea8e0652fa48a3e88fae92f8e4a0aa8742047a6be5159ae64f842ab01680c652e92a29228f9a6d793b607ca6aa50d411f1d0a5060868d5a05386061e284c68f0a78e3658a1e52440c719d80c64e093861b9938a04787429af92d60779332050860e3979315077c74236a86e6951411f03193824e293860168a924ae827a4da83564cc40c719d805a04786e60aa890e9228fa23eba4be3928af61d080c69af81be6bd95fe18d81dd031c742941a6be0538196031963a91796a52bdc05a0aaa48a3e8a4be2438a020bf8d6e5088fe22bd4d6f7cb86750aac11e19d82aa1d08d6e49e4e5f1cc9cc935bc7421b9a5069af814e59481be18d80c608a8e5e3918192136978d0aac05a2a495a64df82a9047c676016811e35b890e9228fa23eba4be3929af63d7a506053885e131819935bc676047874235b927b5fe978e1cc81a606f81426f14d6f19d98fa37e98fe016811e24486e61d08daa0a5a5060868d5a0698606217ab3a06fa3c25e38d96308ac027a8411f016811e280945e35b8f5e7c496e9047c05a56998fa35b97fa1cd811e5e34d6fb0d8675351e9d624c467701692ca35b94ba4a8946a49ea48a3e6a4b219d9456a3d8d4e351467751a828e1d180d250d802219d87261b2966949ecd6e52e92a2280805a2a0946a4ed9107b1f943535bc05a4c48d6e4d2a48a3e7a41244182a61b896b135bd3124b2805a0a18d6e4bf973e4cca5861b392795cfc28e1d180d24c586761b3872659a52ff0a1805a2a492ba4e18d9e4bf936b9179316590936935bd31235b80594c4c05a2a492ca4e098425cf93115e5c77e724573f6108d9e5cf53134c495a54ceca4e29a8dd94c4d3820168a9239bce6e98f52cb4ea92ca4ce93125e54e6f39b8e855e5d33a4e08eba5fe533b0a1933a01697964e281be9a857970a1805a2a4938263f8dfa63e81a61b381be18fa7da38d95a659487469af80d277757730a1aacd5d3c836581573f3aea5025fe8e6a08687463b9ac3e5e3852a1c9a2c95cec7461e2571f0a9a5560684e630828a269768d5a908a892363a37a398558b180958a00783695c6c0ea38e570f3b9a58556ad5aa9a997915bfe4069a956f73b995d9446c28644656ef3818dfe64056eb38197914e1ce064e156e738397c14c4d38a37f93115b8e45e60896439acac89450e666941874a450558b2898b3299994a30da9aae001ac29519c8ce05b545f38195a94dcce0ea54523306f862e79e522f383ab4542ec6be03482ae09da469396c9c6984425392ea459016d642396958a01690ba5f7874609450bb396958a01682fa4dc90ba528405b6379466396958a48c922e517937258187465f7a42606e98de98d94a2016864a60c545f6379466396958a52890ba5f7805a0a3c21a1d18d5a181ac3e91a828e0bc87928cd945d42ec05a3ae9831396c05a60c8d9e63794a238198e2519923e5f7a45e62c90ba5dc405b637946663796ea01694a2396958a1d095be914937206997de06f9de61cc9771396d8de5288e5a5b956a31b882b1396c27a637805a39693725dcac8a6d78f9a48898b21b99f2e96596a21e34e5b637805a06f8e5a6bd9f2e5f7405b01696435b89875016c05a1cf825352885be6378e0663882529af96ee05096423c886e20cb9c25016d8de5f78d4e5dc87325288e0e61d805a56282961d082ea4dc81f636a80d21ab852a184a6d26bd405b63794a237f98e65b39b5e3e682be0bf922262c8e06638805a234892605798d15bace0e61d56e738198e15b8ce0e63755cb572ac39579dd3270d845a73c48b791495e502ac0aa26f8a7622da701492c056a08524349292424a556df9078dd55b4ce02a4056b73838e025e75633aaf9631575d6ae9e653fb4fe837a0e095d5585dc4272b844e73f51175859c1e11491155a2d616205566f304a86a92e806e96fa439585c566583c56e710560b74f858672f55fb451a3c637555d76d484426cf55cf846848e75f55af)) (q (ReplayFast.packedGroup 6 0x18693c91dacd8a2ea958e02395811d5c756356a666a2a47571d7830638382ae54f860a1d3c7567db44e71a0868617f43173308cce25b42370358002139874e0c58e0e08d474f1d78e81177d0c218144e70358002255875e0c081a60c58d5a91684e61c485de340881e362a34e2e687ca7b6859a4348f91177c7122ff44e725581a61d7830235b8e0e4af431736987121398e0e26142af1c1871254f41a382685160d98142711400303580020ab831635691da916a6663408e0e2a3876a1b681a207285dea04820627b862a58f45df609808e60d431703580020ab875e1d38316383875e1da86da1e785dd0c5c0d600082ae1d7874e383a666207896634083161b687b653e89fea0449672eb8a051edc75e5ec860a177c6ea88342af0a085de38381a20ab879f182862a58045df383a6662078bae0a085de07286da5f88a0602397d5177c5d60a0831607286da0b9a399175c4f613796790c5c70e1c18e0e5ca42832898b3208082810abc75e94c4283356914109fc8d233441a314084de57c40cf24180ce068422b2ea87d5023d4160a94003035808e383800208a8237356a45a397414b131814908ac0024d394fa4cd42071b1a529000ce0e000895606986da35681c21d786ea00882a639ca43e1e18d0296f8dd6304881e0ce82067818fee0cb963d081d83662da33a59140031b689f62a380025f897b20a18fea259942a21687ae5f597f22ea8a1e1f540037bd800260d408f0238e0e1d7a53a4cd870637886da07293020a9a4123c084ca4c6408f383875e94e80d61b681c23c1800218b808e34087863dd8e7e8da408f27d81c22a382a639ca4be90f822a25c8fee02d87ae5f58baa2879f5696f400327d81c22a3893e08d81f6081861e35387063fd8f323948e563798e4e1e68b0a1eda4b23fca41217585de0c582ae9548cea0238b460a0827e37d80023888c261e74f075f88f065dd476b1c386fa5d140d738380d6382870e1da86da44c907e56c51331b681ca1c38a8e25584e248691326138d9e8ac8e6a9048ee63c0a2ca1dc862a15b965ea04954227b98c944ccd5a08086da1d2a5a618185460b9877218a965e97883da0f4a16a7929ff21a1a79a44c8021486c0ba138860a1b681ca1c389a30b987711dace0a4e389a21da95b1268ce0a4e389f6035870e2a3895606986da18b8f0602e92266138286367a5828aa8e6a90489a23b98ff23c0921a37d52271d292313c1c62e1b681c21c38d4e08181f63948e5692fa4b23fca4123c185de954a36e8e640d738280d5474c01a0dc51cf1c1a399441cbb6281ac4d431c1fa455507f3f4907e29150c3278a3f6915507f5c280b941ec20a35695c9081c9f60814ff707d861e3fd500702f95953fec27a63b979e5bfa6453f8d80a1bc98513a0c3023a04f332a3a53e90c8ff93b5dd82929a0d12becafa0d34e8f3a39f693a5c48a0084e8f1db9f353a0c9560698d6d397d34e4db93760a19429378c60a4cd4da725581a61d7830235b92b6072860a7774d6f0709f2113ac4ea1dc4bff1b68a4709e8a45292e5de4794a47b1493063f649ff27b97d527ec7b273a49873f493351f8e956380867b38398fd19dc4f625e45e705687e10b9ced60a9415f5b997f9047c37a81240c7031811e41f907a05793b656f82020be867a90981e201485e652f928a3698c0e57d81e606a82e6afd8c3a21884222ff45e704793cd057c11e41e907e031805a52e85e624386761b9867a4a28c0e50d94520578a462928a4e52c8d6e30e94565ae9f1227e949119ec11e4ea4677016811e03194ba179890e2a0907a41f946a0a28676530928a3698c0e2619456a3d81fa943852ea188e863a58d9e353a62a937900637d867a52c8c1a10188622ff49870478676530828a52e85e60168a829179436590949119dc11e52e805a2a089fe44145e74fd811f1798986031811e56f86e6547814254084ce1b897966fc45e726180c604795be17986e619d951e36a90c2431928a3038dde2918a4a35b953a1cc81429c6950135bca262cc820a1cf8d5a9af89e2915860519dc67626180c604795be4f049871798676031805a2a4827a2438de23978d6e6d78f9a5718aa2263898686b83565fb91265f44d6f09e96ce35b4e5f378805a19d8dfe0d59801378c05a19d85e6243811e1b9827a2a480c6082873e9af80220b08f322898d5ab0f8b32181854652842c3a7881520b04d6fb229725179c676031811e56f945e19d805a17983563d745e719d80c6047820a1cf85e65bb4677031811e56f805a569827a19d97fa15dc1fa37896ce1cd8d4e4558e8a15d858e9324677031811e56f95a61b9873e4df81429c69701179ca26356ac3e217a5e218185462d583da528411f0318d6e04782fa17991ce47498422bd97ae37f984a289a4260788b324a280522b4a84a57d81e604e801e6fb9bea0dc85c26f745e7031811e0be82020168286179890e19da42607881ba02d80523a081e639d81aa391a61e0b9467717980c604782fa) (ReplayFast.packedGroup 6 0x65c746b178a9e0654677358925d19cdf8a1269f1919bdb5285c880685b434b2a38349000ce02000461f3d0887d186ca82b1f45cf2d0ac41105ca66105454755787f50a3e4520a3453f35493f114ec0c6520452b3498b4d142c1223db441729388a9104e6fa37542d78289d8a12ca1d9066c9d6357a615057c89212c9169030c1ba8ac407b5e2952a05695a100fc0ca6de400300f815e383985236786c65e784de000980a17391e24734003057803e38398521b1979e030807a00040c36148ffa56d4003151820a137803e0578e0e61486fa00098fe1518a960a186c628698ee2a4954a18a826a59880ea3f7407b151820a38384de00f815e6148d9e1be800263f8a960a186c6286894649c926a49d926e14281ba63b8a929918aaa5528e6a63d862a3b985d6598867219b8416104852a14e853e01eaa72633407b9918e763918e6a3fc8a922a7820a241819a5c7807a12980b60308df609b8d362658d4a17f8efa38882d62158aee98945e730c85e5173c03e0578e0e614980a3f895d909fc4de5ad414b5c38e6900fc546057875e173814a09f86da0c18e0e56d827a5ad870a3a1a41200fa4f5175ca9a35887f109fc546052820a1738a1a251850a0578a9e0a5874a9418e0e49d926e2a58daa36b8a763b080229eb96b602a8f5a1c389e25438d621bf414b057827e0528e0e60295b61b6802209e867509fc5461738a1a251850a0578a9e08082963598e0e49b980a1b68a9636a870629da796215802213da39a3c08f0e9048f2e0a981ba25da4a21eb8d1e5ad85d663d886263b8aea2a4888621e8c3e2d48c0209f45d70578aaa63b45cf000815e19e4547057a91605796b606f862e1b680221c38755142c15e1d79905140c7a61ea9465130cf1a6ab4263349a54e2a595c236a966e37442073499afea1a41a334991d9057c15e08182622858a96349a54ea1a95c282687a201b84c235691da068a5be9a09291130ce0e13044e3a1a87a243644c3349881e1e784c2a9686da13844eb7e59ed61609f51138cd26207a54e06e84e9130e86a1e890ca4364263081815e0008e0e1308d5a1d795a61c484e24e0820a47682620aba37aa9f4263356a66609885460c1ac39138c6da0d2ab81130ce0e56997fa1b6827a1c085d625e420700084c2ad08205130c002057820638384c21388e0a02e8e1e61344e3a96827a3498a9636a8dda1af8e0a02e84e225e42071d7922e08144c338295b1081ce0a63e41a32858d2aaca415f00081a238391ca08185024ac815e3498e0a47684c1057c50228982061b6875e610815e0a186fa5e384de38298fa366805a5948a9218a9549140c75e0c289424e081a62f042071b691ca1428d2695381ba17385021388205140c81e43690f61408205173d1d638290da613450b1c186da6108e2e961852e1828eee937a4c63c085ce47384825e344ebabd89a10d2ca92016428376584b288841a300084ea0688282383855e4ac84050a0c1a213a8e0e5fe8e0a0a098f9068c1a23838daa3498a9659ca54e15781ba1c1840644d91761828755068ce0e1b684ea5e384de1c1875e38298fa8e68f023c2a41239181a201697020a981ba050834a59485168df832e706434b38e971a02daa5e63141a35e385be289881e594834a06844eb12f84ea1d7830a9148e0e5fe44eb13a84bf15784be95344eb383978e1b684de4e0861e1c187723c0a41206f82a5132c50aa9a44c343680b9081c60a1bca39a0818efe28b96f512fead210144bb056a52d101e54e3498a962518a9e0a58daa0598dd22f7966e1f042e7230816d059cdaa46b4163a72821e5dc403f06e82a5000ce0e00f800261486fa367828607286c22a3893e1d7a49a39aa4123b98ff23be8f028b28856641979e137877215ba81226289eeb1a8df6633971663d403f383861a00086da00f95b609eac5239a9b5e1c2403f18680020b9895607286da1c3a4521d2a5061da84de053821a1d7990649b927649a8a8e5c482a639a8e7239da4123aca43e3918eaa3c0819a06484ca13a80b659887b6058816600f8c2a30b840627989ee12e98cd101c96a25c8d0e341859a201804a3df8876119403f13084be0d1840617d8606152854626d8d6200fa59a1bf805e01a950d1edca3a4c29bc51dac75e0c242e7000861a1b681ca60284de0b991cd1d5c2e6132461b38380025e744eb18a84e908dca56933414b1c1871255140d7288aa71000c0d60008236383814a1c4827a07286da3f48a46b148d0239aa4124769b5e3c0969a5f893fe50a898e3f397d61eb8baa96fa2ba1e784ea58042af0c1a421052c9561d583760528d5a91691da340826214a8e0e2a3958207286da18a89ee9ad42632898b320828d5a562414b1d58e0e0dd8a262a389561d790ce43282ae54f81ca1b6928a303876a340861aa2489de27089ce05289ee56083060998262aa5aa4a2f5414b35386da0728a8e25a8fda3d88f7628f8ff23c48df605291cd186d53e255875e2ea958227b896a3dd8f12))) (q (q (ReplayFast.packedGroup 6 0xd88366006a92d3c1d09a6fc4f032cc837119cc6727bf4e533c08e5282f84928464f03842a25a126a0ad3bbe9b2249ac0d3a0e0b67ee83b28294e5312b84a28204e4f2338657195892d391dcfa12c9b9521ddcee21d9ce9129ce4682fa0821299d71391ce46484849a76c4e4784684b275f4daf38394a52c8cb4a2eb8eed1ecc0baa159461123c3826d4447f320a17509fe90e375425b2aa827e35b8dd6123825a42387b211f93ea3b48eb22d78392a7c80560f0447f096827e35b8dd61ec8d2634894c6397848e3838dae1e28e4611f8b225424e3b042891a5264b235318e0e36b943e0188b223938e522d78e3911fc78a2c894be4238bf28fca4ba50f8b5ea2483fe4aa81a63cd81c6751847e78747b309f8d6e660825b1ec825a3b44e1fa3893d5096c25a1ec848e3a0827e3388d4b3ac8c3e35247b33978dd6096848e349827e33888d23408f0aa6380c69af8e461ec950a01890f23c0943a20d9d6e0bf81ba4a2a35230e8e1d1ecc48e09f8f0a375825a34980c63978ce22fc8f068c796de31487a241c892673a87b241b4f0b096848e09f8bea3ba8f033388f023c1cc3e3388d4b352892d3c0ce5e5b78eb230e91e6542892e01895423944eeb50e8e0e5094bff3839069096d12e09684da291425b3bf827e375848e0968b2e391a6bd096c25a22cc14254244df2f08d7a2ff425b3bf8dd612384de22c8ac6a11825934dc7420bf425b3779452ae1424b096824a27848b3123a31e2fc827e3388e5e314892622ca35627e9cea4668f022a58eea34d9b953c0cdde514a55e00c842d3bfd98e3bece0e38094c9397c31a0c891e536bd48a38194852fbcb4aa44abd654280163ac4beb454906909fc48e09fa8d24bd8b4a37591125a58c468fc8bee2fa91e6542930e018a9f20f48dae34c427f1238b4a09f8e5e3a08eef3ac8ed33c891e53acc3222fc96dd3a0d0421368d75397ca46136912d291d9d24fb427f09f848e397848e32d91e654283ea018a5fa2914e5f32d84de0faa31e06344df25b8a4a045813a001804e9af873e37a427f1378bae09f998d292d1e62fc8a4936bcdae38e943d379cb4a8fc4d1b346a401137cde6137aa75394c13a4748e39393d73a97882fd391d1e62fc8a4a1cf8d0d38ec0628c7813a0438469063c18e6b54e1f32da75e24b4de750984da4f543ab29e8c2d0e4c3aa0de839281343ab7ee83aa82d4de35ad976536bcc923298d6e9c3a269369c71e1cd955935bcc92327a271359eaf63d584ee57a4d5f2fc9976aeba71e10b4d4b2878b3111cc01a10a446b11c9d7e11a9d7134dc47e713447311c932534adaea11c9b45063c18e73b4a472919b7a0629ae9343c3f62d7ab9d307cc1e757470b1c2840130bd20a38392652d3c1564e8448f1238aab0509c91288e95a4808e0249d476f20d82da11d448f27f876e335848e2d393e9123c1421db8a22335950a27f8aaa27f876e3358a5628883ce123943d288c76e33589fe30b876e050950a28883fe1e2879627e8b430488b41120dcfa1209c4d288c76e3358a2128bc1221f1476f2959aa21db409702580ee0928795268d87e626986a23f98a1123c48e82f847e76c40a304880a11dbca2e1db81421e2879627ea3ea27f89a1341ec4a2c6c88e22b4a2f1db814227ea3ea6b59c4e731838e46c49a322b888eb1289f922bca2e6b5476f29583d205089fe1db8b2227e89a21e2ac4a223943e28b9b821209b311dbca560f48b1a050831a3368bb22e3a3561db878a1e5911227f892e2a6888e27e88ae0b6816a957930e28b9b826cc9b761208ee928bdcfa73d8a2e71349fb33a9ad51dbc1422958bb28d59cc61db8b8e2c6831a51f947a41aa55e3778a9627e853933ac1826e54c373ce97a12dae41e92e8d9626c8b69027c0f603f8a260274c2f0f093e90e2c38a6da4c2b0eea0a5309c18e7e04c1f0609b050f0c3c26df83ba88643c30f083be6da4bff6da81827654477573847611c9db12f0db7e0609dad2e6c38a80843a70e99b220f0a04d0e9c3aa0e99b7d2d3c4da50f4b473b483a60de9b312d0c2da1f14b231e58e8e5224b0b25b899301389912bbc90e5e64aab14289a1123c4821239d71295c14225b4a47063818276a4a3b2d08c36a304a2f2f285cd288c9a227fcc9231ea279268d43e1379489265e08a0609d71264c832479498b375930e34c49873ec8daa0a7497b9078991255cb4a30748c32d78bf222c8c5122ac90e4f7489333081fd221ccce07f487b0139a2d201c90e43845cf4658f8a17347f72c99b391fccb2298e450761e98961ec9865132c4ca628850658a47cba9687365f147b7a0998be24098d51e7c79e05497551e7d56a05695191dcc0ea24b4157054815650c476b84aa20a89fa6ee83147576ea9bfa2579c0d1c4ddd6772845277b470f0109ded1c2c04e4bb4707a77833601a825d1bed91243046f30cb84f211946db1599c89187c61e39d46c761a87b261f46c3a8e8f1a0da408f070808d19ecd5e152a5a5066c926066a301) (ReplayFast.packedGroup 6 0x11815e02184960e3804605780861259cf6011815e11f808617084960dd849e0f89cf22bc808a9ed82826e59cc612a9ce6295873e469428312b80826b5408b2bc8b3e022808212b828235e8b723ee8e9a0b5a5f512be81a986449f12b8021125c11620ca32e01383f9021c15e0218656011814235083e20578376125802273d9cf22cf9ad6a069cc62bc8b723ee8e9aa3685c6127a829125c47e02181421ee9bf24269ce61249c69021c1420579cf20218c8273d40870509cf6050815e01185c20089cf235083e20dd8086a068af202084969864aff73d8c8273c465732390363f640876df8c8202145c3147847f0509cf611f8142170838f69b838e73e45c311f8142011815e19583e21708cbe2aac1866b54a5772d869a73945c3011815e050847e19583e21448c560dd808a2958f122cf8af20a08d7a2dc8fba3a6a8da0b5c5be17082d60d08dd5295dbf2375830a0c1a44e080a3ca378408b6df9aea6da9b822bc808a35e84b298646570088c5612bc3765799cc66e5808a2bf8b3e35ea61a2dc84ae3918fba739a7b63a6869a97d85c272d447f0509cf611f814201180220579cf22cf8d420f88c560dd8af2a068b723ee8e9a6b5a8da73185c6a0a909a9a4447f0509cf6011814235083e20579cf231583762bc8086020a81a98684a632f8185021db7e6d19aea0219b69057c15e11ac142713415f050815e73d42230888309061dcee0619b95057c04605783e60508d4211a8c5e3799cf911ac3e6350815e3799cfa37c9ce63c18e463c287b9057c3763158cce32e814273b9cfa2f2815e6e5838f37c8f06739438311a9b89011c3820118dd641b8b09021caf202140470e0838e2aa804611f81822c8447f190818335b847e85e40472c68aaa0e08182011427f7cd9d82425a169060cce23b4818242d801635241833758d26338896e045813aa4780163ac8c3e2d68655011caaa0e383823db80466cca08a0609efe75ca786b128789011cc2a0e0838e2aa80463db87961e2827e27e82279e1ac49011c25a3758f6e315a17a6d4a1762bc8a56aa59e462cf80821e5a14e35e82265988b7298692de2a18fc60be8e3253a8d060114b1b2aa838e0e08cd63f68bee0e386412aac38e0e08aaa2c68bee2d28e5e3758d163488ed22fc90ce3ac4bef27f825a2e6cdd63408d265978a865924b233758d263408ff65954b1b0e0838e2aa8b1a2fb91e62fc8b2232d8e5e1e5878a29287420bf8ea64a24b23096800243b8b212c6cc2a2aa838e0e08b9a0e08cda2ea8c56375a90e2c6892d2e6ccea2e64d0709e964133ac25a3758d26aa580c60729e452e6cfea3754aab0e383822aa864227f8b4aa0149ff27f8b9a85e4aab2aa8cea32d90d20634ceb4328aaa315838e0e090d23db878a1e58d0633a50d3a448c29432cc2aa449ad52aac3822aa4c2b0e08a55027cd7e360809d0dec37a7fb409f96a809d2e6cc5e85f43a38228c2a6cc438f0e8838e2e69b320e0a08a82983be6a8a0b52e6c3820e38c2a822438f0e88382432838b2e6838e0e24b9b6d4839685343a30e08b9a8229fba0e8a0a52e6c3820de8b9a7fb437b0df837a853448f2d1848e7fb50cf29e90fd432c05642de9f23754fd36ce9aa22cb8d890e0c3821464d6b7b49efe0df9f6912bc4ae12a9cfa69b9b950e0cfd20508f2235080227138c560e09ce637c9cfa32e9a6e5799b962bf808a12a8d690e0c1423c283813f4cf220e0814242d8cbe3f450b70508d420e090ca21d9b1a42da7069ed800a8449451432c3820509c4e35090b669b9b963c29ce612a977e37f977542dc38241fc1423f4dcfa3bacf0a37c9ce536bceea1ee8002381975d326cc9a52a43830e08521326c00261f43833c8907e0e08cba0e14383050838236b800242d8cd22ea8c9a3f49402246987936bcc9a36b947d0e0c1420e090b733383850e0cefe0008cd241c8876a179c4e6b58382709508f08082f541fcdd63db8feb3498fe941cd87a37f988141bc056a7c504324b8cd13fed8a200094c53fdd3ea59781ca2a389ea0a9c2a68bb8969387ce1e000962e38196293face1e000962658a80be5884fe33948de13f7cb8603fcd9628780fd326c3863268886a1788753f6cfda89c8c5e89d4fdb31a8c8289e4aef2bb97793f4de768854e834988e0e481491f24790b5326cc9a774a0a5326cc9a0e0a2268084c9b6c8837e6da4c8f323a26a320a265323cc8e326a27135acd6a98683873a08386886837e81340cb58d80ca4b4408735e8085125c496127c77e9a4449712784952bfcaf22bfa051127c49e75c849275f449f12a849e8204fcf15985967984497768a0ae125a1093e4e45a4a280fd0e1c3863a0439b0e6a04e6c883c6808439b0e683ae0ec9b7d3e2d5ea38395f13dfd176383915d0e6e21a0ed9b690e1c39a0e1a0213dbd6d258c4f3b3919c4d3cde3828a48aae0cf4f3373e9c4e1269c69394c4a619cce52426867121dc87673d4f1389d84b276b4f0f91794d2233892d3c2c77e6fc4367)) (q (ReplayFast.packedGroup 6 0x14a83c219c82590f0cc6a31da84e24e8bb673c425b2bb977a5e6825a5e4411f73e8046129a9460248022047a84e31d8aed0edc672a51437f351811e2938a6a8f4413f3458411047cc162f88d4502cc11e19c804601885120508cca047813e55780b104fc672378411f0188046332814255785121298de2129806201180b33df8c0e304a4ba11c406301880f9024cb1eafe406314680220118cca0188e5257c8142a13890e57b4063024837e47c8222089806201187961e280b204f876e31eaa460e088922bb811d0dfc09235a877e0df8df202c43a7394a9450dfe20e82b837e810437b37f9395018c04601880fb05091f1024c0fa387851647c80fa088837a02483930e08dad0dec226088887a047813e1328ca62438c9904fc37a82240fb14580fa3e28f560a040fb01185160898cc20888c0e04f80220e0a4b6013955e3df8de22ea9a824a280f90a0e08a834849a85f425b2a089ea447411f85c811e82c42270e4a08aa0da175088c48e2d1a08904fc02292d810e935848e4fe9fb9041e41e97f40b382fa0560dfa221018ccc60e1404702c814225b950a018825a011ab3627f810608980b209680620118142542ab3627f82222e6896e42d80060159a3204f422302c825a0188046050950aacd89fe041896e08882270f3846a1e58b421e2422301880b20118142542ab3627f8c3619084da724418f11d8ed5060cb562d88b869df8709041c0026288106641415f02982daa88413f0f0a17685383c66d4413b0e99fee6d483b685d41071258dd5018c04601880b204e81061e281420f3813e1e5822611a413f04e80460888b5e01880b20f48d5e02c950a04f813b011822201880b225b8a4a2d7878a1cf8181018c0b20578ce2011822201888c2041813a0f3a9aa11a413b041815e02c8b0a100406301180b20578ce2088950a40e810647980620f38b5e09680020c78dd643c8b2e04ea55e0639a8237783722a595f60a096de550ac250a0d1e6378a7566d39da64528c522f084de34a8926462427f92ea891041c046088a89e02c8b5e0419aae11a41070118106088415f0888cb609f8bae2e880b201183d24798a4a2fc83de2d7831ea2d8a224128aea293a88a0dc867a02c80460c18a2e057427f08880b2011a89e09f895611a427f0888cb60118b5e0c7827ea2d9a32a228026293904909fc0b2a4491e5088c0b2335814201180b225b83d242d800668c413f01880460f4813e68c40b3011827e02cab3641f80b2147418749f96d502cc186011827e14480b28c78faa69ba7b6941828102cc04609fa34602ca052887a27a159a1d61788df289540b3011827e06180b216f83da008851231583768d1814273e95e67318af22ce8d7a2dc8fc23b88222978834d088cefe000864e0889bf10a0c3066fc40b3061827e011881a3d6802231583d60f683768d1849e0dc800600680b26a0842a8c188ce73e95e67318ab22f18af22ce8d7a2dc8fbe3f08f4a3e08282334818e393449f09f80460618f5a008851231583da0dda3462b08b362d98b629b888ce73e95e67318bca2bc8d7a2dc8fbe3f08f4a3e0828211ce6660d3c30a6fc4283061802201183da09fa3465799cc635e851231584c63788efe0008c0a62484ba3864187146804609f81862d7abae9c1418706182810b5caae2ac84720da4283011827e1458cd20d98f5a3d18dd60a0836a006842210a82d63c3a7550a0cdd63348f5a2ab8ac22b184260b58f0e34c418709f80463d18cce68c82826a081850a0c0464609a826b5427f050804635083ca09f836a001833509fcd422ab8339060da820dc41072d79a820da40879788b860dc40470609c4e060a0ba021a08a324825a00080460dd828209f83f6a6aa87a04142830a0827d041e08a820843e75c8382143810509fc0460609b3202183f2018a5fa0608086265418f8448ddd060c086050950a0638c5627f8de6060418f0218142542827e0d3850a06342d72a59451063c18e0b5434f063808605080460dd834d063c086050896e09f80460fa87961e2849e11aac4a2239c92063a73e22b449f0218142127827e25b80461e5878ab12888e0fa9c920638cb622b449f0118086050896e0fa846b27e9c910a0c08611a804509fc086096804609f814225b99060a083ea0608dd63fe8002125d87e349847f02f98990a0c27e0509906021950a397804611f89fe0608bf22d28ba60a0447f09f8142641808601183fe096800261f896e5428e5e2e58bb68d588766b5892a223825a000920a3758d263ac96de6268bc61b1a16e173a26111ac3ea264428329e8ade5b7427f0218142011827e0a0837611a434f0d39c9111accd65428ce25028c5611a434f73c9cf66e5a81a2bc834d11ac96e20b9c9273a9cf26e5a81a2be4283021828209fc08605080462ec896e0fa838e32d8c560dd892e22388ae85e9b5285f8bca28e8df212c827d0e3c18e72442d702182830ff8045057cc1e7cd408b8f289dea24408711a815e01180861258afe) (ReplayFast.packedGroup 6 0xa35804e45c80fd01cc06200f83de01183f201c80960f380aa30b8d8a349809202980860c791f22f9a4ba0b940ab1e2850a1e5815e47c403f025837e8e3954235680620d68402011818202480a60c7803e1748dae05c91f26caa76624e811e557852a957806602a8e8e309866e61a40ab02482d202a8dc2912830902aca9a02a81062f888bd00fc0960dfa38e55080620d684020118182024831e174817247c815e24ea5da3a3811eabe986a00f93610dfc06202580a60f480860118182063e76a0d34183029878a1e58b4205782da47c83d202182fd05ccbe610c81720f0897903fcdb6370a3a1026daae2d8809a68c808603f4097018837e02580b30f5841a0509cfa3ba8515025c0620df804602c80966ab8b5e008818e6ab8aae645a3ee05091f211d8789025c0b201180220258182063cde2063a9329cd4183018837e0f781820258cde0118c0e1e2879605083ce02691f23ec80de3d68742a9387720bf4097011818232b8142025418302c99060df87961e2847202c8046a51818ea4c8096351893a8ca80ea34d40b3018837e026804602c9aae8fb9a322b2838d02cc0620df809a0c780460f783ce02183f21408182303ab02094848202c8391060c0620df809a0f780860f3846a060870a550837111ac37e01880460fc850202483ce0c791f20258be624ea4ba9df43f302683de0218d8a0f3831e2f68b5e343a41e550801603c439308f91f10dfc142011837e11a8cca2aa437f05080620118aaa40483920df425302482510e3c31e024838e92e8fdd062c3f27f6880a0624483999a45a1c243f30fc9b510b9cd9628782e511dc0de0d944730118062104cb5e2f68c450fdc0023be43f36d184366c8418b811818a85b43ab37f986d0e4c31e2f68b5e43e96962ba438f9078d89092c24a420438763098ca63a88d663c438300094c906cc1b215342e73fe8e0e49089a1041ce8230b81050b1e41e3e341730eaa08d018c172011806209fcbda09f428362b87b509fd4063114173011827e48d817109fc0460188cb2008814292d804632b9a6e32c809505cc0620118cb232b8171096d61e383963d092c00247f418b10da10d039c7a61ea82e5025c0966e540a32f98985025dc920629ced018c062011a88614080962f9832203980460188be69b8a8860288f3aa5140e702480e5089d0723808e0e63b40a3011806202882232c9a36608f40b3006a725028c09602883f602580a20118c120188be60c8822202c842a00c827ea1040b302c8045088c0a202581420899c92120997d028c04630480960188be60c88cca55780a2039cb6a36240a3a218be602885129b88f3a37840a3a218be69b883863ce997d025c04601880960b1a85aa6a9aa2127409701180620e48046330955e331825a02880622f983220258b8e2ec850a10a801a002802a15187fe0118be6331842a002801a008a932a4183222c38aea253879603c824a33b8cf61cb40df1cfa5dd025c046330955e09680a201882820118cc60088be60889952a41a85e0c8838220a883e2e280e6037941a02589e233b80c60e8a6ae6fc438387784290a0cbe6a108429096c25a0118b0e8d28061096c25a02880620118be60c88b0e330955e92e8bae0118be60c88f91096c0a201180626418cc2a17825a2e38bb264183220118a221bf941a0888efe0009cee73a90722438505096c0466418cc60288f6e0188412088c11693540a30b183f20e0825a0b182220a08046018a932028838d0e4cb0e8d240a3011a9322c38be60c8846a24e8932b008b922098a9a253839227880a21e243c32b783a90e0c2c609682220fc8e1d096c2c609680450a0c2820b182220fcabe50b1c0460188be68f842830118cc6096ccc205cc1420e340b32f9a93210a812211a40730a08381018c06201192360b1825a01180622c9831a0f084729da8d8a534a35e3458006002801601c80b25ed8be224e88be05c8aa911cc3c20968bb601883e60b18142123439335490ce92e42c701180620b1825aa65a79d0e2cbae2ea80f50b1c25a018838a0e480560b1439311c80620e283fe0ed438b096847201884760e4838a0fa8bb6125438b0189aa211d8389125c626123c93a0e3438b11c838a3874477096847201180622eb8cc2a49847511cc25a01883c20f98d8a0118b260c695fa0058ffe2da425b018848e096438385f8c6a85d428331e8c9e89d425b11c8382018825a189838e0a09cfa31e893222384950a0c38211c8282a5143a36f09cea2579cfd0e2c38a0e844730188472123c05657e447312384720e083fd127ccc20e34473123804601884722c9833e3cc805696d997d125dcfa7139c6a6b58bd2173448f0118cc2018838211c84776a8838d11cc0469da8061104c02213b9c910e9e7324e443830e983820f0c0620ede79e01143831448fe1096c382a51411f0478c76329a17d047e17231ea26d018c06203e40b3535a08e2da4063011806202c81420089cfa04783b6024814e131aa1a3058ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x89890e9918e6a9048ee63e78aa22608d9e96196ca13783dea9b81990a4c6ce0a192223e7a4129918225081ca96349a86a57087a24a241eb03e814a0578a8600099069538d2606e91da192a9b9052c15e052937202f8225052c15e0a180fa0008a2607a82068e586ce0a497c2016814a99142931b38baa0a18a8627aa812072ac523408e72904a5be90f8f9e27589729ae87ae2348841081c15e0a18a8600082e61b38206000ac529048f9e10642070b487e601641eb05780fa000922e07a8d0247694faa6e41eb21c922d065c6521baaa3200f41932198a962518baa9538d2607a817e5708e91033c4da033417f00e87a2428415f064815e06580fa56f82fa0808022121817e37f97ba081821f144980d081c7062ca961905fd5be0be817ea639001064c0fa065815e0be80221b4803e05f82022a18dfe0649732446821e12c417f56f82fa080848628981e211b8b3213e903e001877605f419319294fa06ea4f2031417f0be81e2909805208082ea08382f229c81e60a49126081415f03e95be0be820205f815e1dd8486008803e1b483620788fd213ea801057c17e20d80fa0be8202057837e008415f05f883603e82fa080826e0978a1a57d839a057802105fc0fa08082fa2a182ea0bc8276053834e131817e02d819238fa4125a8802105fc0fa0be820e06595be080a2ce3d78362a51852e1c5817d0d3ebd203e42ab316a19507acd56974419703e82fa08087460bc820e56f8f1a08b8196b0b8791065c74603e95be0be82028fe82f20658362a518022982839a0aa418b0be874656f820e08b8a1a99eab4e22d40fb00080fa06284be28081be0d384de07a8e56151e4129f08f6912fc18a00080fa133418b03e834e189818a12f81be0c28b79062c546243894206246270d3800203e8a86409932a041864a4d084064d680be4d5434f03e830a914853d03ec0fa06f834e28080221b8a7c200f8e7290480d292f8f9e07aa48a2de894237f97e90d3c34e1d180221b8803e034a7c600886e200f80d21d188b50d3c5c203e86260d3803e18fc6ce0d8ce060d8434f06f821a1d18a022a186be03490ba008a46a39d82763aaa2ea24883621e4834e118e9461318461189c28e03484c9178e6be14485b5173ca1e4f140072078bae144ab9e2cba35e11b80060dca99503ec0fa170c6e6132c03e096c6e200840fb03e89f203e825a2a18d9e37f802225084ca4cf911a08795d9096c0fa2a18dfe170825a008911a39a8ee612c9321096c21a1d18a9e2858d5a366825a18145c3ad0837903ec0c603e80be4d140fb1b380fa00f454728080026cd904e3e890be5e9453f0008f6a1ba850f1b8803d142cd4e1cc972d141ce425a444df37f97cd133cdfe4d944cb1c7933d12ccd9e191411f000811d0e1c6322e740a7ae280a50a0c2820e144af1628fcd105ca5a10544a73548d19127cda214f4257014825509ccdb209c449727394ed123c59a49144834569139081ca960814407157840511de4ae710447392d888aae4436337f9855085d91a0d88216984446b1b4803d10cceaa39d441b0b9a64a0fcd22261643df37f98910f3d08600092010f0d7c600094590edd03e222889d0e6c20213ea29609743930bba0f90e3d56e00093b90dfc4fa057434f0bca60a01042e727aa8f10b4ea8e016425b2518a1643041f31de87763b7418f2a0911d062c34a00093565ef805a60489f607aa492940418309eac52901819d049ca9204941730509ba9057c4ce6f9413b90196cd049cc06220411f18b860a4a3410706ea54e49040ff28381be18f8b0503ec0c606980d205081ca6ea40cb356820a18040b355880024eb40ab1ca9bf5029cb9e8ab409718f9575011c046720407301c92c1021c1f209e8a8e070a49694f40731ca9351018c0426c3404770f844674e403f018803e02c8045019c1761f1812622f4047011807200f8cb20198096a218086378814273e9bf271a909a1289ce5021c07200f80620118cb2332955e303831e019928a050834d01cc03e14780670198096011803ea2180628f08072332851264680220509ad673ca84e203808673c839a7318d7a598890e5934087917a5e20e6963e24380c901cc04600f8062104907d019c06200f80460f2a79d00fc062025803e01980860299a32a2780723378f463bb91f101cc06200f8096011806601ca3822b2a3ee0299a320e39905021e3822ab991501cd24a02a4067018803e02580a668c8072a27831e0118086a49a93204e8f6e38791023378022019818a9d9892609640870258046021a88647c408700f83b501cc03e02580623d1991a05091f25ce8f3500fc096011803ea2180f900fc03e189809500fc03e025802201ca73637840731e5878a0b6a29257e403f0118062025803e01c881e02980860f38db6370a8868c3a4d647c40873668f0101cc03e2eb84020188096029808601c818e011407300f8bae01880960298796021804f1e282da0bf403f018809600f83de362831e0118072) (ReplayFast.packedGroup 6 0xa4d8dd6444803e2bd820a0df8daa02b930e059a75634c839a10aa3a64bd9b1a0b5801a00295f6a7a826a03d87d60de437f01c8022034ab921df851228c803e0188af6082941e108a60a9eda5de2a5801a2b081660da839a18189d68b7837b05583336e3845a6e8407301880227cb807200f879614483323eca91aa4883636f6845a70143331e585120509be211087066f640730189f2e082802201c81de0ac83320f196ae40541df37181426f69bee1669c0d01cc0221c188da087406307780220de86be03480720188362ad0816603181a64e981c61c3a91a6ea406301c837a03481de00880620df874608682ee08383c74058ede6a085121b0437f0ac83320108ede7b99f9214485090ccc2b2a46889e14492850acc77628481f1018c0d223682b20188776603406323680427e4910a178a9de8d38eb601883c67e942b31d1a46a9198a72178a9c101cc072451837a3738dc622980c69e783328d6aa268d080d21d5407305081de3ec837a3718c0203480220df84de0ac8fb260387761448cc68b89bf66fb807218d8eb5137cd8a331980d0dfc1de0de80d21af8362ad0816603181a64e981c65b680cf0339ddd0d8c18e06480c22a181be0d8a40a03e437b0de803e0df81de05084de3c888da1449509137c03e050837a0778d42108a5de00a8d862b4a3b211f437b0778fb2137814247c803e0df81de3ec84de1448cc63328cb21328022050837a1df90010dfc1de008837ead081663818549137c03e0778f2257e800e13785120f983ca0df813e962a3b2a8244df5ce82fe1e543b36ec895e71c437b00fa84e22a837a7059c660ec9c790dec44270f8df270a41dfb0d84de36a86e61cfac360a586b2941821a1708d5aad0885e18180c6077837a3d193a634095420b9ab25152c6ca51c45471e483d612c44c308284c212c450b0cb8eb5077c73e1b9a6be7cb82fe07784dd05cc20a1cf86e69af8d5aad78a262cc8172181927e0da44df36a86e61cf8a9e0a5a50619e86b28e9a8863d68ab226241d328681d1136eb9220c953512fe8026fc44bb6768601074c1d2a9944b3082901a17d42139dca77608485fd12bd34eae09555127c27a574a71511fe88212b858e1589dfd0fcca7a0599265081caba2b28ae62b58f2907fc20675b81ba168858e09a9aa207fa02d056cb4e055815a4ec4363a5182c244f87220d843df081a6b90eacf5e60243a727a861a52b439b21b93b90dfc18e18f86ce0a4437b36285ee43792f6173409b3568a2608291da5968606345aa1e026434f286a332176a9f215042f34a380c24cd42eb7cb8e610b9c80624798ca24198e90b4cb96ac742c303eabf10a4d84e37e9851081c90e24894a9064c37a0e9418f06387ce532418f37f8dfa53140af15280ad007e37a8cd801e09a41837b2856a7b3416717080220a4818e09e81660318a8606481520b08182081429307a80c5060c7221b28181081c90e60f418f05980c637f818d07ac6e2aef419302f977d063c0c24014167170816505cca261cf8d5a0828d9a181809b0268269059c4ca059818e2898b3203181ca0348e62577849e05c802257d92ea3f584228a586fe405401f0079229059c5c203180c2059818e289819234091da9458d8a1d680221b8803e034826ea528791064c27a07289ea2a1a81225a9d6e3d889226d7ac8a5d2416703180c20648d020638a26476a5161d680c60308a8600881ea1b8a41200f8f9e03495c609b879205980ea146419307289ea030a81275b8922556418f03181ca03082fe2de41673819585057cf9e904827a399414b164a74d03ecdfe38195b9035ec5a2e08a89033c59a77240c3030815e03e8a9e0008dfe0338a96286814a059981e6238daa9eb8f6a3b08226243818e24980d670c832e3db418f057816600082260f78de23d584b9059c0fa0338a96052aaa6000815e0308e0628689460808a9e34981660a58daa1018a760c7802e0c68ada48191ea21a8baa207890e24990ea1458899059c00246f8192606414b00080fa05780c237f8e060338a1a2518a962a78a86052981e0ea829636a95c629d8f6a3e788569048f2e9f081ba25d87ae8a99881052c16646f820660640cf05280ce0638292050890e05780fa000975a3d584ba62189260358516727429302f8149063c14a381815e0ba414b37f815e000988201680ce05780fa00082928e597be5d4814a4499871033cdfe05780020b480ce02f989d033c15e0b4800202f975a05780020b482e699280fa38182ea02f91fa61891f63eb8e4a3e68f5224385e60339886589928a2eb8c3a21894d22338f56053818d0bac00211f42d3016815e00083f207285463e74293381815e32641eb072a7c1066ec4e259881d052c8f60568c329ae8f9a3d48ff22288a3614240c3057800205280c237f920d030c0fa000814a057a7921b382862a1a5863bd8e7a06680c2953419b0008a8691091f5052c0fa0528a1a251815e0a182022a78a8600081ea081a95a1b382920ea8866)) (q (ReplayFast.packedGroup 6 0xb905e03081664298a9607e896207c83b606e976d00ec6e6008877600e804e439851238191dd013c71e1dd80d20c683262ee403b0c6831e0c9832e183a0262049fb500cc02200f9b2e0c8831a0c9a8520c6856215c9c21009c2fa3818dfe00694ce00195be080908a581848651c80225d381e290980ba14ba3be83a877611b84fa41840170c19015001c006005927648e909205e801a03091ba0d590d5005cad62b78ae62b28aba29e81da04d815e2a5801600c8aba008a82e00980ee0138cae3a9907600ea35e11c404f0578502013855e05a404f140955e03ba82e008815e00e820640c804e1e5403b0578a9605b8a9a1e880161ea894a371a5d6150ab7625f4027a0b80220578a96005803a00c8aca2ae8026514a92a07f851235d80e60da833e0aa950e08b912218e94d905ec006282415f001815e05e9091057c1360318166057417f1d096a9057c00649d81ea00841370018a21039c16e1ea87a6039400700183ce383813600190b2030906904dc13628080061e88e0ea1a91fa47ba64a057906904dc00605f902a000900d001c7a2a1a81ce005803204d816e1ea8ad61e9842a00180e73a9816a0a688cd001cad600c842a00581360088aba039800607f85120cf81d203cc782405400700180ef3328cb255740072b5803210a817e0058aca2aea35e03b8bae00195424bb40ef35d817e05b80162b2802603b836a11e822a2498cc203c422b0098aca0da801605f80ee557a72e17480f33e58239039cad600c842a0058136008817e2b28aba00987460dc822a0a680e69cb82da03ca9960cf82aa32c903d0aac1fe1dd81d10a6ccae32f81fd08ac742005803204d802205f816e2a687aa2528aba009955e14096ba0b780f2a65833e08187769758489081c03211c8cca07441ff00880162aea35e122417f08187a2a1a81fe005802605f96c2097a8920e281cf0738ad62b78ae62b28aba0fc42071e8a86a289816e2a6a9722b58ade2b98aca2ae83ce0818bea00090b246496ce29e9b5e4828f9a08a841907fc1fe0be82070f380c22ff41ff0c1816e2a6a9720058ade00e8aba03485568d7817e07dc47e00f41d32b5803210a8d41073cade081418b07da6fd05dc7a26c6852903ec4c603e815504ccffa301810361e800252940b707f81322518a1a082818aa9b8a622978a9e1fb81d21758d622b08aae026a35e006873e1b986761ac86069b8a89a2d78b561468102a4d996a332884e02d829a5a0990a12d8b4e5e095221d8977504cc18a0aa801a2518a1a082aa6e2988a5a2a781d21758ac2026a5de05d913e0508132073a4f61df995d073cd622b38aca2b1820a073aa1ea3942ab0628946286820aa9b85d62a7875205d9516661865e1e7418b06281ff07f8516074418b07f81d23588ac6026820a286818a1df82aa99e84ba9a1418b006818a2a581fe0d38a1a251820a358809a181a3f62d98b56a76990e5a081420a642ab1dfabaa9a141ff0748d622b1820a0d6867618081fe1dfabaa93d41ff07f8d62082835a1809f0e19d41ff074851e2b28ace99b8071040c1026aa9909077e8aa53841d307f8d620828a1a2a58946074a3f62d7835a2d58a5e0d3a8960aa8d923748f6e03481dd0aacd263718cd6af941d307f820a3588ac6181860219faa1e93d877aa3b81fe358820a1818ac6180867ea8781d107fcd622b18ac2026820a286894640c81fe18186020aaaa6e2d489e246787fa0b5869a4a042d72b38aca2868a96251a4b654d87f2150897636d81ce4b142ab358820a2518a1a07f86021818022a419a12680869a8f741ff358a3f60d686fa68e8101074c946286aa6e0268a96aab419f067a18e8678c62868419f0678c8631ba1a9067c2aa86441578a08c7e325a28d03ecc72328a28903dcd26641409b0828a9607440731328efd018e90a64d401b008806200680721af86e603482ea06381660309032286a4f603ea67a06e81ce3898e6a6d7809a05080ae1dd83d613040af0ed91663ec903d026ca1a40c8a9603482ea1b9802212c86ee1dd82b2067a946aa4814e8a79f0901cc01a018820a00f807205980c60638a2697891da34081fd01cc01aad08067132818d006c0620828af601c80d20068c1205080f6026873e36a885e34eaa9a17881723328cb23a986fe35885fe1818b660d7806623280ae3d6823e3c586a205582d64c38df265a42d70348d3257d8fb5055c29a05980c634c95f61f6839a0559dbe76d895e752429b286995902bea9a36a86b2294829a074aae1026c0f6006814201c80d20188af60828fb247c85121df8cca32cac5e0268ea602b89465068a1a1bf8d621818b66430996a37c995903dc07203480622bd903203da6be1cfa56a02bc16602b40f701c80d23c840af0e68dfe031816651d83a6510401b01c80d20188022375801a0508f22913a6be144873e290a3229ed8cd66a883d2a82a599006c14201c80d20188022ae485121df801a05c8099006c07200880d2ae4877e144806228c8f5a) (ReplayFast.packedGroup 6 0x36ea32a03980fe008803603ba60a9eda91a04d87820138422977812a3728a7626fabfe3518032675413727489ce17f951227240ff8caa60a9eda91aa758d4600c9c31039c04e00d80221dd8dca36e80ee03fa91a70780e66eb40ff008877603ba32a5e1885264c972103bc0ee5e18a2a1b69c8d03bc5ea5af40e715a9c21036c452722404f00d804e2a5949e374409353f91164539ce21609c21013d02e57d842100dc6e636f8dce37180362f9a85a1aaa32a2228c1645b929e6d58ec900dc04e00d80d237186e6300809203691da03980ee03f902e063815e0a440ff03b8776034809203680e63718022476a6fa1b9a3b2a8796ae8b0825e031818e15181caaf9832e6eb40ef034809203680e63718022476a6fa1b9804e03fa3b2a8796ae205802e0a4a946167859a1029df5036c6e69be8552024804e0348dc63738dbe039902e03f877604d80ee036816503bc00637180921b9a6fa15480d203980fe1dd902e06e804e00d8c02004960606380ee0a441675399cba732856670a41372a794e6050995d03fc0220508139039ea26b219145036d17a9f9409303f80e6036804e00d8dc61b99406024913e04d40933628092b1c90dd04dc6be05940ff039a79e036804e0088dc61b9a6fa15494e640b8136069a4aa1dd894208cabe5039c0da01380363718dce1b9a6fa00486be03989528ec855206d913e03f816706382c2256819103fc00653590de26b8bdd039c04e0088dc61b980fe51b943a10282caa8980e606340ff1b980da013913e00d8dc63738c021af8a9203f84ae039902e04d815f06e80ef008828603b8432ab740db01380d20088dc61b9a6fa50180da057946e4a9818e0a38d8a154945a2ed80e614b86120b896f284b415f1b9804e034802205787460a3820e0a4822ea51841210281427208df271b415f3718dce1b9a6fa154815e03fe76aa8980fe03181ca196415f1b9a6fa1548036008804e3718c0203981920a481be0a1aade39d8eaa03b8137008902e92a813903bc6be1188021039d10e40b40db9be86e601380369e780da2a480e603486be91a828eaf9827638d8191039c0229be86e6013a79e0368c021af80e6613934e58481be0cb84f211996863ab40e700d80229be86e6013a79e0368c020a180e61af80ba0bc960206f832e13caade10c8465039c6be9618e2e3ae8ef24e392da3aa8c7a0cb8465036c0d200894c651b818e4f9828e0cb84f2154945a14b871e7f98776804404f00180d237186e69be8012006855201380e603180ee9daaa269e79146002800e03693a6071865903bc0e601386e69be801a1548dc63739666009902e57dabee06380929128c1627089ce2f740e70508dce3718dbe00881363b687c22f9a2c206e80ee03f894601386e69be801a1548e0651c80ba14b871a4188776039413b5a2906104dc04e1b9a6fa0068552034813638489421ec92ae537947504dc01a51c80ba53792a903bc04e38193be0098942063404f00680360088dc637386e630086be05980c201380ba24280ee54b828641392b68b0854206e87ae187aadd03bca8209ea64639da4123d08f9e21f8aa21eb89e6402404f1b98dc600da6fa0068552373816603f8e0601340e772e9a969f99e65013c0c203486be01386ee40b81ba039899a55640e703080220a1852eab78e6a6d78ee694386661029525013c0c236984e900dc0d21b9a6fa01380361dd80e616f855203b98ea60e80c214ba3ae56440ef1dd80d23718e0603b40ffa89aac903bd83614b8eba38b8dfa1c7937631d8c6a63ba1e687aa44a221a641039c0361dd8dc650180e638197e237e98ee4378092362a51617b89aa26b89b20f6a3cd00dc04e0348dc61b986be00d80e638197e237e98ee476828ead0913e4dd958e0d2ab81039d8ea00680b900dc04e37186e69be86be16f855200d98ea60e816603089a656480e64de403700d852e03b403700d80ef381983500dce060088fb200d9775039c1fa1c68c428b0404f52a8e06529403713480e500cc03600c88e223d98e900dc8fa2448922635403363c890e636402f11d9cad004c0ee00b815e463803200491f641981ca03091b642b4013004802e03b906600c80c242b815e4638136483831a0c98d2604e80fd004c02e03b906600c80c242b815e46381364838036004831e0c981d604183020139dda1729dcd057c02e03b813648380320c6803600483269969026280906607581060308a8642b83029b69dda77286be159912904dcdfe00c40ff8b081ba38986be1cb40ef3838031039c40a832404f00b9026419804e03f920d013c02e419803600481d6409902295391f500eca9e29d4033092802f00e803203486e600891d601380060088ae22b6832200d801200b8abe0c987763cf91a214ba65245d403b00c80d21b980220c68326006803a4619056030909e01387761ca8bb9013c31a00b9b2e0ed403b00c80d200883220c6832600e8792013852e6cb9061013c6ee03486e61af80220c8831a))) (q (q (ReplayFast.packedGroup 6 0x84c91623c9579067d59a047988905ddc7a1119c35047ce0e067811e19481760af875e0f08d5a1d48212082965a1818272382811109ccd5a476a5e2999ac2268c421304786520af875e1d486f600092a60c0862e7db419f3808381047c3f6047819e0848e0e356820a09b84e628991da97880021d78e0a02680223718d9a5c193e618a8142448426fac48601084c1761d78e0e0f0419f067811f383811d067ce0e067801238283f60818111067ce0e0af80021d783024a994ba069862e0719ddd05dc60a1c085be0af875e0c1874d055caf22cf839e2dd414b605811f000946d042c11e4a5861251240fb09c829d03dc19e03e8c8a05540bb1af810227a80ba3838b0251f40bb3839565013ce0e14e402703d811200680ba052804e031817600993be07e8736660810a00f86e602b9472084828a38e410b00993be00680ba1cd81fa35380221af810a08493ea075860e13b832e0749fea1dfa025084cbb6b138a06362410bacc94b629f89ea24f949a571891a3e6810a6d78ff23de8a3e0b38df61f7814e306893a232417703d8112052804e03192aa00680ba27a818a92f8fa20f7404f03d8112006814a42299821298a16953a86aad78ec28a6804e05d414b00886e200f803603dc162522809a6068d9e1b382860448a86030957248f8e6e64180ba4d891da0688d02b1e9899026c1625228daa02680ba3538112030957209e81fa95c873637f8e863a298aa904a4c603d989a27a8fe6052ac5103dca969538d2606e8dda1af8999026c16209b8162522809a4d8811203080f655c86ee408894262640f73568162522809a030957203d8a963498a1608440f74d8948a62690221ce9761026c162522809a03d9906349907a04480c20c1409b02680f704491da0588dfe62a409b058809a340874a55c976203d8162522827a62681125be8f626d7ac89026c20a52281ba072989a2868a96953809a02d8d2e25d826a09d962e0cfa3e66ab8522212427703aa48109bd8aa37f8111058ce0e044d79a3fe81121bb94c663a802209b80ba1cf984e367816109bc26e56c94c609e857663a426f04494c63fe8036008874211a984d044cffa00894c61b8803e1b980d216d984e36794c60a180221b884c65e68726102a9ce3bc8ef63aaa41a117a6a656c82ee0e49c6e16581124a642638d78556015a599094d17e094843a10d99fd094da6a11099e508cc3aa3d792f908bdc8a10e9c61075c0ae3c8417f0e890521159d1e74f895e6f340e736a817d02bc6e603480aa02b80229e7a386a4897d902bc0d200886e605080ad02ac0e603486e61dd81d602a822e006913e2ee422f02a81d6050877603486e62ee8022578832e6f640ab07580d21b9823233c80aa8ef80cd02ac23233c8ad22b181421dd80e603486e6006822e12c921e109939e7d0a2e261480aa56d422f08c8cf2075877603486e603381a62a5822d08cc1d605080d21b980228ecaa1e00a80ce371842240541d705086e60ce8336ab181d508be3be06992e606ba77626e86c1083cfb2ae18dd1039c14203486e603987760bb80e603486e61dd820e075822e371823205a9c1d08cc0e603486e61dd820e075822e371823208ec16a051423303980d21b9877608381d608b8dc6159856e7ba422f034939d075c0d28cca37e8d3aaaa1c1882236280c619681ca07193da4a940e71b98022075a3329e7833a0cdaaaa8dfa9222088ab600380c68ec80e658280f1075c6e603481d60088fb222741d703492f1044d6ae017a29697e81d6044a941083c20e22d854d036c57e0369cbd001c006094422b00182c5081c00609841ff001928907cc00658141ef001849507ac0061bf41e3001a41d076c0062ba41d315e85a634f968d073c1ce1169ade0eb9cd9073daca704839670841bf26a89c609b41b773b9d261169c31064c45a708418f617986662288ea62841838b1a506a1f40cf0338182165931d060df7e16b9ecd05ec17a16c818105eddda777856677240cf0339df105bc81600b813a167859a8a69bad05ac16a738858272c416b159a201051c14270841371228816371802e123944d03bc3626fc40e703983b272140e710f9051010c042718856a1209e25010ccaa10f856a722403703480e600d86e600888da01040371b980d203980ee913a37e8d880368c881361dd83ca17d88da07b413700888da03f40ef03480e600d813603b87929eeac56097a9fe362819103bc6e604d80e68d0803600880ee8c5832a208801a03181460a4a946063840a0729e35051c6e6039813600d80ee8c580d2006832a1dd802211b82eaa7f931a4d3938ea59937504dc6e600d80e601a81660518cfe8a8802204d842a057416757d9032361415f198a97904dc0360398cfeaaa87760f285f623681421da9cda15b9cbd03fe97a72f856a03c40ef03b80fe871858689340ff03b859e15aa20903cccaa78d40ef7ad9e6a15b9e85039c6e6050804e97b80360398021013c036008804e05080e703c8489013c04e) (ReplayFast.packedGroup 6 0x7399c6e1109c2902ec142037803203491f1028cb0e2c98032037814200880d230480ba0098c6a09f821901ec16a08e403301e821e03780d21e280de034812a4ce823601e821e0be8a9e050a8860bd89c600c812e2a580a100ce886501a3f200c8d4665e412f14481d608fa83a3ed412b01e821e2a78dc2a218fb239680a101ec0de0348222063812a2f980de144a8863318cb21df8cca3d688c60bf832207f814201e812e2009c2235e9c3504bc0221438a4501ec07a6e98df26e6412b0508022a41803e08f812e04a819236d8dc229d820f650844e64c4193008814200f81921649615063cbe60098c162c39406050a886063a3f2351803274a8c6a74841937239cc61139c21037c1922f9820e3058036a16a6fa1e38b1e2f980de08f802a1558fb23d98a9657da059087c7423ec420f064821e3718dce1b9820d087c192a63878e3ec869a15e419308a8022087828a0508192008428b08a828a02ac51202a428b0a281424bc428b008822a087a79d086c21a73e42637208c6a71e422b00d8796009822a2c9a29e07581420f99c0a31a9c0108ac036008814212f421b720844270f403323480328b582e5064c1d612f40f303c9cc502ec0ba73c418f2f8933a2c78c15058c14235041337199c8e10e9cc503fc51207540f30649cd902edc361109c79029c3326e5409b37080a101dcfee96c8f25016cbb20f8a342211405703093d5010c0428d8a44e37180760158f5a03f405701d8a6e2968a6602686e60168d163498dca37180428f18056003800a8d8a37e9138b2e0c68342b1180ba55080f20f4835a02281da490855a21882ea058892a03d4077026805a3728dba37180420b8a3628dfa44e01d834223b80ba356916e0f48d9501dc0fe01d869229d9a9e15a99bd026cdc601680428f1800a8d8a37e913a3221ba80fe0c7803501dda9a15a99b9016c0420b8a3c6002a3621afa44e3408dc601680fe098818e01dab6a16d40770c980a662982de523957640c827ab1e989d016cdca36e8dc68f1800a8dfa3220d088ee19f9b4e1b98ec2a7a916e0f482ea64140430b8a3c6003a3628dfa44e2cb831a300805a010813233ca3220d088ee5f983d20d681da086822a3729b4e2518ec201d809908ac21a2cb8c020b8a44e8d8805a0108cf20c681328df83420d681da0f4a3c600397e617c88ee8c880568d08dca5ed8d9626a809b26b916e1568862335892a03d8099086c05a04c8b2e30082e2913a362010a39216d405b0a3a3c60028ece300a37e913831e01683d29c1828a009405b08685b60a3a3c6002a37e300831e01680560ff8d820bc84221a480261349a2a68982290a3e3c6002ab6a0b88262300818e8f1800a3b3805a91385b602990320bb832652397065f3989e0b781ca55d873678842638f1800a3b3821aa81842a3b0a755086e3c6002ab69063e3c60028ece8dfa44e06383d20bb405b0d18132016818f8f1800a3b382e2ada863218586be17d85b60e182c6512903254c85fa5f0413330082e28d8a44e2cb80428c8834219fa9ea02e8ec26d340bb9138cf22cba3c6003a32219f8342a7a82628df80560ffa36235f8bae2ed826e27189da08686e63b0818e0a3405b0d18c020b8a3c6002a37e2cb8d023b3829e37282a210a84223d6ab6a2b486921b9916e17d8ec234c831e02681321348c06503805a38582c602e42a38f1800a3b382e20d18c021af82f20a8842e1b9868217d80a640c832652398a65f3989e0b781ca171899a55d4327000860a51842df52380c262942a3372a3c6002829e003a3622fea75640c8ec245b86920b782a220d85b50bce3c60028c028df831e00d80263019752000942d0b8e362371a3c6002a97a0a7994e65282e20bc431f2eba70633542f33728f5a29d422b2cb831a6418dba37282d229d8bfa08a42ef9c1828a33580250bacce21058cd50b8cdc68f1800a0b8869210842e38d8a9790b7c2961ba83021a497d90b6c1caa5542970a586e90b5c2d6706848a72385661659c8a8c99bb50b5e44e6ed82d633c9c8a15a9c8d0b5dca6372a3c60159ace9139bb6003a37e0dd8b2e8d09c9a72395ae15a9c8a8c883421b9867e16f9c961d982d67289706a7a883a09892410b5cd7a2028c82193aaf22a942cf0828d5a28985dd0b2c63218582c75f180c251242c3000863218b92ad03ec69203e42ab05081690a7c6962fd42873748a96575416b05a82850a6ea9641b82690a4d9c66738566672428f0a392426ea428f000811e4ee8e164ef418f0c0820a2788a9a009818e24a9a7a3249ab50a2c28a0a3a15e850856a794428f0a3829215a9e563169e4d0a4e15a316a1610a3e146316a13d0a2c28a3198c8a7aaa1fe15aa2450a2e2420a2856a7a98c727ac428b87e8c7288142875839c1d09dd39a04793d5062e3fe930818909ce1be80b858288f414b0f0814a09c80023ae935d09cce0a5214213243a961044c90e2448111067c11e521418f063811e067811256188e6567419f084819e23a9581)) (q (ReplayFast.packedGroup 6 0x8803a289804237180d21b981b205081bd037c03a5b180d2040819a99989c2273803a5b183062eb80120a58dca0788dc636e8a768bf8862410403b037803a2078d8a94580260fba2ce1e0806d037c0de34981aa49f81e601a805203aa66603840eb0408d5a35f83720fe40df0378bae038c02600d806d037d1063728d262898dba5758d22371810200481e236589c227381ee29d8bfa218904224a82820088e2a048403b040803a03880ea35f840201a8a0603740eb3628bb600e8d522078d5a8a6802624e82e653c84fe00840e300e8d52356a29a04080ea03880de2078d8a0fa82aa07640df27389c20048d7e3498dca0788dc607981aa8bf8cd624e80f500eec4e2898d8e19aa86a57da2962898d8e36e8dc604080120788dcab13866aa1aa66608280e2037893aaf381e63a580360b981aa06b8bfa00e81c9082ec4e2898d8e19aa86a49f820a09080d20088dc601086ea3a584e637a420b49fa5da008804237a417701081960828175067c19e0e3411f01a8e9502cc0b20479479082c6860ca414728982020a6401b2c5946e471801a207820a00685122eb8032335a7b622c401b4f4946e006944607580220cb860e051420b144802203485b60108dc60ac42074a580c24d741fb133935d063c18e71041b3099820a06c41a322791668a54177010a97a05d81a106fc1be5af41970658659076c93a0b98271072c30659f41c3372807506fca2a7089c1e15aa9bd068dcae1678caa789415fa5e815e541843e3449c61065c196730856a7384197167858672c4177010819632a843e05d9d3d065c0423394177167a979012d50e3a583da01287663a58d421e0830a97882de35e817674c418f721844674f412370c9d261119c75043c1220438e9503dc0f600940b734b8d1e02d81d9061c02601bce0a381806d052df9e009412745f994210d9931044d62a00093e503ee91a52780771a0868603e406f521818e0008e0601d8d0234998962a381ca00886e2044806e550986627b82a501bc1123158076381800206380221438dc6349989634083c25d784d230881264d7806e14780428e3a87a0b541271cc8d4e1b881ca2a387863d88f763fc8e7e37d8a3e0ad406f008800238183c25d784d2044806e0e38c560638076143829636e8dca371853e34998960728a9e0408186423851e0dc868219f80420b586de9f98895044c06e381838e0088002315818e01d850e0a58dba372853e1b88d2662581ca2a38d02387a37e13c832e04483c218385ba3af8ec692c8f7225a898e3f2975d044ca9e941975e3158c22149a00267988ba312410328982d101dc02214380023818c56092806e0e3818e065981610198960408c0604486be072807661981263ab86f26c98e1d049ca9239e8f4e9a582b9044cc56044810101bce0606f827a000818e625a54e06e806e6228022049810101bc18e00081be625a86a953806e06881c21f48a962858b126d58d5a36a8149070c002068935e2a6818e31581be625a86a953806e2a58d26251886604081c2a958daa374ab762f78c15070ca9295381ba12741a3063800206f989695381ba06887ca0f081fa455810106fc00206381c20408e064d78206072820e62281be61989023fb8f626d782125b383c1084c1ca000986627b8d029788b6e5cd899e5d7873a3f941bf2a681ca0af87ea084820a35682ae96e82560c181bd084c7ca43183c1083c1ca040827a0088127237885a1b88125081c18e0408e0600081c24d791da0f081fa1f29675070c1c2040ce0604041c327d81c209e82063a18e8a9048b7e92f86b61e1859295e420709e91aa9c589f62a380023e7ac1e1ce975d064c002041418f315990505ac9de26da4d68a58269055c90e51f413324389060848e02633412f7439ce61169c2903bc30a03b412b24398a503fc6861ba40570159629020c01208186e9012d122735a97a012a7ba6b4404ba5e91220129c4a0f2833a0cd8aaea4e404b736812e012879a2bc91220c38b3e020831204a835216f9c661128bce124840e7319cca8c680fe72c412f448a342733412b3a88f863a78f1e2029eee301815503fc53214d8e21037daa236540bb0839951028d93e64d8436651403303780d200f803200680a21e2873e5044033008814200c80a200f80ba04c80220638342158822d028c0a203f80b9028c0ba0508036075812a8d080a21fd83e65edaa2624e82e66f29cd2163803d028c02202e80a28a7802600d8c1600c81421e2812e05a9c9104ac0ba02880228a78c1600d8032037814204a877e00f802605ac13205a818f164932d05ac12e65090aa04c8dc291391622f7869e8c8412f31e9c8231e843a73e412b008802602880ba075a29e00d8032050812a05a812e0f282620639d127168492a51418f0639d0a128a945063cc6a009416b05a843a73c8c7273e416b7208c7271e412f050812a00980a28a79ca231a9ca904ad40602e8bbe00d878902ec0a200c80de050802202e87821df87be0868df2) (ReplayFast.packedGroup 6 0x680b20138092022ac36155401700580ed031c0160c540a700580a5030c01604b40bf00580f102ec01605840b700595f902cc0160394073005807102bc01614140ab00581b5028c016b0c409f00584d9026c0169d84097005850d024c01604f408f00595e5021c01641140830058f2101fc01625b407b00581f5019c016a4d40630058d41016c016553405700586a500fc0320059112006885e005801a36a80228d0803e1ab83423138a96031aaba05f403f005802253d950a97c95fa01a803e16385626ee401b005803e015825a0064057005803e1b28021014dc121169c55013c016019404b00581d1011c0161e24043005a44e01091f202ea90602640433708db69138042005a2960458119010c016a4c825100dd962116993100bc0161cb402b005803d007cdd6005c0e200b8032013801e00b80228d0aa26005804220880321f8a76a414802e0088032089801e8d0aa260058042208a76a13da9563bf802a02f9bd634298a500bc022005801e00b803605080160078042015815e1b98cfd00dc0160078042015803638a80460578cfe06b868e9e58079011c01600780421ba8daa0a14037005801e00bc14205d401700d801e14583ca147801632c8cca016804e007a76a0158de208981327149d2a1269c75005c1420078022145ac56015802e81883f640782de005402f00780229138056011801e0138efe0fda7ba1af9032097a956014830500ac04e020401f008814200a801e1ba80d2015903d007c02a01586be012801e1b98daa0508e96205812602881363718dce06e813a00b867e1a28d72166893629d83f63bf822662982de55d992e2158a9237b8e2609ea721012c142015802a2058e961b9813637181a60aa802e250867e35c82c207e89360b780961ce8de100ac05601f8036050802a011c30a405402b00d86ea00780360218296015807e050912201880121af8daa3bf83f60b7802a0b28d72914874a012818e54386baa908dcaaef8df2270a956011855a02d4087015807e0508036005407f00c8dc60618cc6332a6ca08981420fd901e04a84d501ec0569e6811e07940770c29ba9015c056008406f356a33d015c06e0158f5a01e806e1a58692372804e45b8076045a6e29eaa75501dc06e01e804e3728f5a1a5869201f930e01da75610a95f664780833bf83f60b6407f2a7830664a407b1b9806f01b86ea00dc0aa00d406f33e86ea01f804201b8dc601e996264c8452650407b01f8dc601ea326010806e214809101ec07e3718082021807e010806e023993201e80931a581c201f408f036a9bd021ccfa03f408301f804201b99366518452371996501fccfa01f406f33e806e01fc0561ba407b33e86e901bc06e33e804e9d5a6e101bc94637288329db89ae03e4057015806e8a8816610a406f0158686a6a8195015c68640b978601e4053aef82dd013c06e020805201380c200786be01f92420698621013c186015804e02094860078052081808651e891a0dbab25021d48629f89f6550944a0558189015c08200792420148206069805618d8621020c01e020862e000804e07181a60078621020c00238392a5013c04e52e4053021806e020801e0698302008832e014819e3839242772a3866ea405300781a61af80520649ddd021c06e020801e06986be04481de09d8e0e014962602192cd020c082067801e023954202c8092490853a23f947d024ce0e067408f067801e06983020428e0e0419ddd020c01e0c08082061406f0078941014c06e0144083007800220780221ba80820418dc63728dba069999666680761c3407f000935e061863618481125f1954236698662859896000808e61e405300080520c0807e033802a0418dc61c48021014c002014407f0c0968d01bc06e000803e8e1802a041807e01583026ea407f0008636081830277583be0ee9dea6a89aed01bc01e00f40530818636015403b31a8c8274e402b02b8515007c03a00a806e007805234980ae1ba867e0c1907901bc05200a803aa1f800ea7c806d007c03a02b818600e80ae00a8dc634980520518202289806e356a5e28e5801e09b874a008818201f8686145810e3e9a4d604d407f49f9a3101bc0ae371abcaa1f868614596ae3a5405300e80ae00a803a28980523e98d26371802257d8516359a2960b5405300e805202b86e9014c02a00e906e289807e2cc806e6ab80ca024824e03795be1dd80524708bb9014c02a00e906e01b8a2601f8b326ab80920938bd601b802a00e906e0248052af3824e091829202740df00e851601b409300e85161e0817901bc02a00e906e02b8022359806d01fc03a02b818501bd6be09396be37181a100ac022362803a28991da912a516354802a485a29a35580ae004806e009808207a95d6145809100ac0ae09a9aa240b85521a18556008802a05a851605b403b289803a01f91da9128d8a9458d5209a83ee0fa902e1548686155802a008816a04d407f01f80de061407f00e80ea1e0aa5201f40eb))))) (q (q (ReplayFast.packedGroup 4 0x2c00a00c80ba003801a00c800a008801e5148a96050802e009803a02940270028032050800e006814e94180221d080c2009a9461cc8231009c01a053a5060088742030802a01f8512085802612a805100bc00a0088032050800e00f80a600d802d00fc032003801a5148a96007803b9d5a3a500dc00e054802500bc02a00886e20e6402700a825a44b400f003800a0088032050807e0188512009802e0b4a3f200e808e2ed82e624e80a900bca1eb0082e602a400f003851a002814200c807d003c01a0028022003804600b869a00c805900bc07a00b804201f805e027400f00c801a002802200f84e205080be00a858a163800e1d081f20699bad003c022002801a050809602e803e003804e01281fe2fc841ea8f80a600d8159012c2fe012404f0069f2e05c82fd00fc3226cb806100dd05aaff80c6534400f00a801a0088036019800e1cf82ce028400f01880220d981ce47083621df80c1002c142002803e00681d6ad78512013400b00fa7ba00aac5600681d602d85120f2806a003800a015877e6fb858e6ea400b07580b60068daa026a29200285120888f5a9c18086351877e052400f02d806a003800a006808a08886a21a6801e02b806e6d3408b) (ReplayFast.packedGroup 2 0x138802600a86e2002853a00580060038001009c02a1b58021002c00a5214017002947d001c00a050800602080b6066806a0418075001c00a001801601f819a145401f0028071000c002002947a0258021000ce0e002800261940073038005000c002525401b0028185003c0d616a88fd)) (ReplayFast.packedGroup 1 0x8801a0078012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32053 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 62 3 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(zp true [26,41,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2734,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u6 6) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z193 u72 72),(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z193 u72 72)⟩,⟨(R u8 Z1218 8),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2061,(zp true [41,55,59] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2946,(R (zp false [5,30,33] [] 0 0 (by decide)) u6 6),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(zp false [24,51,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨(R Z1410 u92 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,29] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u86 86) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1578,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u86 86) u112 112),Z1578,Z1578⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3615,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(zp false [17,29,30] [] 0 0 (by decide)),Z35⟩,⟨Z1100,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1100,Z1100⟩,⟨Z1884,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1884,Z1884⟩,⟨(R Z2834 u127 127),(R (zp false [5,17,57] [] 0 0 (by decide)) u6 6),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),(zp false [23,24,53] [] 0 0 (by decide)),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1270,(zp true [14,26,55] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,23] [40] 1 0 (by decide)) u6 6),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u63 bk43.2.2.2.1.1 63),(R (zp false [5,54,57] [] 0 0 (by decide)) u6 6),(R u63 bk43.2.2.2.1.1 63),(R u63 bk43.2.2.2.1.1 63)⟩⟩,⟨⟨Z592,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z592⟩,⟨Z1430,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1430,Z1430⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3394,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(zp true [11,28,31] [] 0 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1601,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1601,Z1601⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,20,24] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3672,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(zp false [18,20,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1155,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R Z1967 u6 6),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u64 Z2851 64),(R (zp false [5,20,54] [] 0 0 (by decide)) u6 6),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(zp false [23,30,51] [] 0 0 (by decide)),(R u8 Z359 8)⟩,⟨(R u26 Z1316 26),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3092,(zp false [6,23,29] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(zp false [39,51,53] [] 0 0 (by decide)),bk45.1.1.1.1.2.2⟩,⟨Z1494,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),Z1494,Z1494⟩,⟨bk45.2.2.1.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3460,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z992,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1665,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1665,Z1665⟩,⟨Z2654,(zp false [3,29,54] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3724,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zp true [14,41] [16] 1 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u8 Z154 8)⟩,⟨Z1173,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z2044,(zp true [35,38,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2878,(R (zp false [5,24,57] [] 0 0 (by decide)) u6 6),Z2878,Z2878⟩⟩,⟨⟨Z472,(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z472⟩,⟨Z1362,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 Z3201 126),(zp false [6,33,39] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u26 Z1520 26),(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,5,9] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3566,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3566,Z3566⟩⟩,⟨⟨Z1008,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1771,(zp true [26,31,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2677,(R (zp false [5,9,29] [] 0 0 (by decide)) u6 6),Z2677,Z2677⟩,⟨Z3797,(zp false [17,18,51] [] 0 0 (by decide)),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,19] [32] 0 1 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1056,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86) u112 112),Z1056,Z1056⟩,⟨Z1858,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨(R u126 Z2771 126),(R (zp false [5,17,18] [] 0 0 (by decide)) u6 6),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1245,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1245,Z1245⟩,⟨(R u8 Z2065 8),(zp false [3,23] [46] 0 1 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2967 u62 62),(R (zp false [5,30,54] [] 0 0 (by decide)) u6 6),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,59] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1416 26),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3281 64),(zp false [9,17,54] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u63 Z1582 63),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u112 112),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3619,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1108,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1108,Z1108⟩,⟨Z1889,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1889,Z1889⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [5,18,39] [] 0 0 (by decide)) u6 6),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u8 Z308 8)⟩,⟨(R Z1302 u90 90),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,29] [40] 1 0 (by decide)) u6 6),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z604,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z604⟩,⟨Z1466,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1466,Z1466⟩,⟨bk109.2.1.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3432,(zp false [9,23,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z960,(zp true [11,28,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3680,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1159,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2006,(zp true [31,38,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u64 Z2855 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u6 6),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(zp true [26,31] [32] 0 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1320 26),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3102 u92 92),(zp false [6,24,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(zp false [51,53,57] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1500,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1500,Z1500⟩,⟨bk45.2.1.2.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3465,(zp false [9,29,30] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z996,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z996,Z996⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2662,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u6 6) u92 92),Z2662,Z2662⟩,⟨Z3739,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z161,(zp true [14,55] [32] 0 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z161⟩,⟨Z1205,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1205,Z1205⟩,⟨Z2049,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z2049,Z2049⟩,⟨(R Z2887 u128 128),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u6 6) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z500,(zp true [28,41] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z500⟩,⟨Z1382,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1382,Z1382⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z752,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z752,Z752⟩,⟨Z1527,(R (zp true [21,31,55] [] 0 0 (by decide)) u86 86),Z1527,Z1527⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u6 6) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3574,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3574,Z3574⟩⟩,⟨⟨Z1019,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨(R Z1780 u102 102),(zp true [26,35,41] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,9,54] [] 0 0 (by decide)) u6 6),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3823,(zp false [17,20,29] [] 0 0 (by decide)),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1866,(zp true [28,35,41] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u63 Z2796 63),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u6 6) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),(zp false [20,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R (zp false [5,9] [46] 0 1 (by decide)) u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u126 Z2983 126),(R (zp false [5,39,51] [] 0 0 (by decide)) u6 6),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z565,(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z565⟩,⟨Z1421,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3325,(zp false [9,18,30] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1586,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u87 87) u102 102),Z1586,Z1586⟩,⟨bk113.1.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3639,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [17,30,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R Z1119 u6 6),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2843,(R (zp false [5,20,24] [] 0 0 (by decide)) u6 6),Z2843,Z2843⟩⟩,⟨⟨Z341,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z341⟩,⟨(R u26 Z1308 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,(R (zp false [5,53] [40] 1 0 (by decide)) u6 6),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z613,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),(zp false [29,33,54] [] 0 0 (by decide)),Z613⟩,⟨Z1477,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3437,(zp false [9,24,29] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,31,55] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1626,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1626,Z1626⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3707,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1163,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1163,Z1163⟩,⟨(R Z2020 u47 47),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2859,(R (zp false [5,23,51] [] 0 0 (by decide)) u6 6),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(zp false [23,51,54] [] 0 0 (by decide)),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1324 26),(zp true [14,38,59] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,17] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [6,29,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1509,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1509,Z1509⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3506,(zp false [9,39,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1000,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2667,(R (zp false [5,6,53] [] 0 0 (by decide)) u6 6),Z2667,Z2667⟩,⟨Z3760,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z181,(zp true [19,26] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z181⟩,⟨Z1210,(zp true [14,19,31] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨(R u8 Z2053 8),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2892 u128 128),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u6 6) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [28,59] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1397,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2241 107),(zp false [17,20] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z767,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z767,Z767⟩,⟨(R u26 Z1536 26),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u86 86) u112 112),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u6 6),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3585,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩,⟨⟨Z1027,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3861,(zp false [17,20,57] [] 0 0 (by decide)),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1877,Z1877⟩,⟨(R u63 Z2807 63),(R (zp false [5,17,39] [] 0 0 (by decide)) u6 6),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z244,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(zp false [23,24,29] [] 0 0 (by decide)),Z244⟩,⟨(R u26 Z1257 26),(zp true [14,26,31] [] 0 0 (by decide)),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R (zp false [5,17] [40] 1 0 (by decide)) u6 6),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R Z2996 u90 90),(R (zp false [5,51,53] [] 0 0 (by decide)) u6 6),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z588 u16 16)⟩,⟨(R u26 Z1426 26),(zp true [19,31,59] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3357,(zp false [9,20,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z925,(zp true [11,26,41] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u63 Z1590 63),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3653,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(zp false [17,51,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1151,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1949,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1949,Z1949⟩,⟨Z2847,(R (zp false [5,20,33] [] 0 0 (by decide)) u6 6),Z2847,Z2847⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(zp false [23,29,39] [] 0 0 (by decide)),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),(zp true [14,31,55] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2202,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2202,Z2202⟩,⟨(R u64 Z3065 64),(zp false [6,18,29] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(zp false [29,51,53] [] 0 0 (by decide)),(R Z617 u92 92)⟩,⟨Z1490,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u87 87),Z1490,Z1490⟩,⟨bk109.2.1.2.1.1,(zp false [23,30] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3454,(zp false [9,24,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1646 u16 16),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2650,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2650,Z2650⟩,⟨Z3713,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1167,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2032,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2032,Z2032⟩,⟨Z2870,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u6 6) u92 92),Z2870,Z2870⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,55] [32] 0 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1330 26),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1516,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1516,Z1516⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3536,(zp false [9,53,54] [] 0 0 (by decide)),Z3536,Z3536⟩⟩,⟨⟨Z1004,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1742,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨Z2673,(R (zp false [5,9,20] [] 0 0 (by decide)) u6 6),Z2673,Z2673⟩,⟨Z3765,(zp false [17,18,23] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [19,35] [32] 0 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1214,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1214,Z1214⟩,⟨Z2057,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z2057,Z2057⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u6 6),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [31,38] [32] 0 1 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1401,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1401,Z1401⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,24] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z775,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z775,Z775⟩,⟨Z1573,(R (R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102) u112 112),Z1573,Z1573⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3594,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3594,Z3594⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3880,(zp false [17,23,30] [] 0 0 (by decide)),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 62 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1042,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86) u102 102),Z1042,Z1042⟩,⟨Z1850,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨Z2750,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u6 6) u16 16),Z2750,Z2750⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨(R u8 Z1220 8),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u86 86) u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2062 8),(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u26 Z2956 26),(R (zp false [5,30,39] [] 0 0 (by decide)) u6 6),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,55] [16] 1 0 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨(R Z1411 u92 92),(zp true [19,26,55] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [9,17,29] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R u63 Z1579 63),(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3616,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),(zp false [17,29,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1102,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1886,(zp true [28,41,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2835 u87 87) u127 127),(R (zp false [5,18,23] [] 0 0 (by decide)) u6 6),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (zp true [21,59] [32] 0 0 (by decide)) u86 86),(zp false [23,24,54] [] 0 0 (by decide)),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1292,(zp true [14,26,59] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,23] [46] 0 1 (by decide)) u6 6),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.1.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z593,(zp true [38,55] [32] 0 1 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z593⟩,⟨Z1432,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1432,Z1432⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3395,(zp false [9,23,29] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z936,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨Z1604,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),Z1604,Z1604⟩,⟨bk49.2.1.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3674,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.1⟩,⟨Z1156,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),Z1156,Z1156⟩,⟨(R Z1968 u6 6),(zp true [31,38,41] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2852,(R (zp false [5,20,57] [] 0 0 (by decide)) u6 6),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z360 8),(zp true [26,28] [16] 1 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u8 Z360 8)⟩,⟨(R u26 Z1317 26),(zp true [14,35,55] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3099 u128 128),(zp false [6,23,30] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(zp false [39,51,54] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨Z1497,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1497,Z1497⟩,⟨bk45.2.1.2.2.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3462,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z993,(zp true [11,41,55] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R Z1672 u92 92),(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2659,(zp false [3,30,54] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3733,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [14,41] [32] 0 1 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨Z1201,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1201,Z1201⟩,⟨Z2046,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2879,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u6 6) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u26 Z475 26)⟩,⟨Z1365,(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),Z1365,Z1365⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 Z3202 126),(zp false [6,39,54] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1522,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),Z1522,Z1522⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u6 6) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3569,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3569,Z3569⟩⟩,⟨⟨Z1009,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),Z1009,Z1009⟩,⟨Z1772,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨Z2681,(R (zp false [5,9,30] [] 0 0 (by decide)) u6 6),Z2681,Z2681⟩,⟨Z3799,(zp false [17,20,23] [] 0 0 (by decide)),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1057,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u78 78) u86 86),Z1057,Z1057⟩,⟨Z1861,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Z1861,Z1861⟩,⟨(R (R Z2783 u86 86) u102 102),(R (zp false [5,17,20] [] 0 0 (by decide)) u6 6),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2066,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2066,Z2066⟩,⟨(R u126 Z2973 126),(R (zp false [5,30,57] [] 0 0 (by decide)) u6 6),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1417 26),(zp true [19,28,55] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3284 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1583,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),Z1583,Z1583⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3620,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1110,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z1890,(zp true [28,55,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2840,(R (zp false [5,18,53] [] 0 0 (by decide)) u6 6),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z309 8),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R u8 Z309 8)⟩,⟨(R Z1304 u90 90),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,(R (zp false [5,29] [46] 0 1 (by decide)) u6 6),Z2155,Z2155⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z606,(zp true [41,55] [16] 1 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z606⟩,⟨Z1470,(zp true [19,41,55] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk109.1.2.2.1.2,(zp false [20,57] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3433,(zp false [9,23,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z970,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z970,Z970⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.2.1.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3682,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1160,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1160,Z1160⟩,⟨Z2012,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2012,Z2012⟩,⟨Z2856,(R (zp false [5,23,30] [] 0 0 (by decide)) u6 6),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(zp true [26,35] [32] 0 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1321 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1501,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1501,Z1501⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [24,30] [46] 0 1 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3467,(zp false [9,29,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z997,(zp true [11,55,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2663,(R (zp false [5,6,29] [] 0 0 (by decide)) u6 6),Z2663,Z2663⟩,⟨Z3756,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z165,(zp true [14,59] [32] 0 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z165⟩,⟨Z1206,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1206,Z1206⟩,⟨Z2050,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u102 102) u112 112),Z2050,Z2050⟩,⟨(R Z2888 u128 128),(R (R (zp false [5,27,51] [] 0 0 (by decide)) u6 6) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(zp false [24,29,53] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90)⟩,⟨Z1383,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u86 86) u112 112),Z1383,Z1383⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z753,(zp true [11,19,41] [] 0 0 (by decide)),Z753,Z753⟩,⟨(R u26 Z1530 26),(R (zp true [21,31,59] [] 0 0 (by decide)) u86 86),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u6 6),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3575,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3575,Z3575⟩⟩,⟨⟨Z1021,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1781,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,9,57] [] 0 0 (by decide)) u6 6),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3825,(zp false [17,20,30] [] 0 0 (by decide)),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1869,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨(R u63 Z2801 63),(R (zp false [5,17,29] [] 0 0 (by decide)) u6 6),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(zp false [20,51,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R (R Z1253 u72 72) u86 86),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2081,(R (R (zp false [5,15] [40] 0 0 (by decide)) u6 6) u16 16),Z2081,Z2081⟩,⟨(R u126 Z2984 126),(R (zp false [5,39,53] [] 0 0 (by decide)) u6 6),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z579,(zp true [35,59] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z579⟩,⟨Z1423,(zp true [19,31,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.2.1.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3327,(zp false [9,20,23] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,26,28] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u63 Z1587 63),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3641,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R Z1121 u6 6),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2844,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u6 6) u92 92),Z2844,Z2844⟩⟩,⟨⟨Z344,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z344⟩,⟨(R u26 Z1309 26),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,(R (zp false [5,53] [46] 0 1 (by decide)) u6 6),Z2177,Z2177⟩,⟨(R Z3047 u127 127),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(zp false [29,39,51] [] 0 0 (by decide)),(R Z614 u92 92)⟩,⟨Z1487,(zp true [19,55,59] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3439,(zp false [9,24,30] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,31,59] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1632 64),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3708,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,28] [16] 1 0 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z1164,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),Z1164,Z1164⟩,⟨(R Z2021 u47 47),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 Z2860 64),(R (zp false [5,23,53] [] 0 0 (by decide)) u6 6),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z429,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(zp false [23,51,57] [] 0 0 (by decide)),Z429⟩,⟨(R u26 Z1325 26),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [9,20] [40] 1 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [6,29,33] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1513,(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),Z1513,Z1513⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3519,(zp false [9,51,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z1001,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2669,(R (zp false [5,6,54] [] 0 0 (by decide)) u6 6),Z2669,Z2669⟩,⟨Z3761,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z182,(zp true [19,28] [16] 1 0 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z182⟩,⟨(R u8 Z1211 8),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2054,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z2054,Z2054⟩,⟨Z2893,(R (zp false [5,29,30] [] 0 0 (by decide)) u6 6),Z2893,Z2893⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [31,35] [32] 0 1 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90)⟩,⟨Z1398,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨Z2242,(zp false [17,23] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z772,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z772,Z772⟩,⟨(R u126 Z1549 126),(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3589,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3589,Z3589⟩⟩,⟨⟨Z1028,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1028,Z1028⟩,⟨Z1807,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1807,Z1807⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3866,(zp false [17,23,24] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z1096,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1096,Z1096⟩,⟨Z1879,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1879,Z1879⟩,⟨Z2810,(R (zp false [5,17,51] [] 0 0 (by decide)) u6 6),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (zp true [21,47] [16] 1 0 (by decide)) u86 86) u112 112),(zp false [23,24,30] [] 0 0 (by decide)),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u26 Z1258 26),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2100 u72 72) u112 112),(R (zp false [5,17] [46] 0 1 (by decide)) u6 6),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2999,(R (zp false [5,51,57] [] 0 0 (by decide)) u6 6),Z2999,Z2999⟩⟩,⟨⟨Z589,(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z589⟩,⟨(R u26 Z1427 26),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3359,(zp false [9,20,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u63 Z1591 63),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2575,(zp false [3,18,30] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3654,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z87,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [17,53,57] [] 0 0 (by decide)),Z87⟩,⟨Z1152,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1955,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1955,Z1955⟩,⟨(R u64 Z2848 64),(R (zp false [5,20,39] [] 0 0 (by decide)) u6 6),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),(zp false [23,29,51] [] 0 0 (by decide)),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),(zp true [14,31,59] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2203,(zp false [6,17] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z3067,(zp false [6,18,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z618,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(zp false [29,51,54] [] 0 0 (by decide)),Z618⟩,⟨Z1491,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u86 86) u87 87),Z1491,Z1491⟩,⟨(R u109 Z2328 109),(zp false [23,30] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z989,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z989,Z989⟩,⟨Z1653,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102) u112 112),Z1653,Z1653⟩,⟨Z2651,(zp false [3,29,33] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3715,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(zp true [14,35] [32] 0 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z141⟩,⟨Z1168,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z2035,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z2035,Z2035⟩,⟨Z2872,(R (zp false [5,24,29] [] 0 0 (by decide)) u6 6),Z2872,Z2872⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1332 26),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk107.2.1.1.1.1,(zp false [9,29] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3189 126),(zp false [6,30,33] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z696 u6 6),(zp true [11,14,26] [] 0 0 (by decide)),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1517,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u112 112),Z1517,Z1517⟩,⟨bk113.1.1.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3540,(zp false [9,53,57] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z1005,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1749,(zp true [26,28,55] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨Z2674,(R (zp false [5,9,23] [] 0 0 (by decide)) u6 6),Z2674,Z2674⟩,⟨Z3773,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(zp false [20,24,57] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2058 8),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u6 6),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,41] [16] 1 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [9,17,20] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z776,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z776,Z776⟩,⟨Z1575,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1575,Z1575⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3595,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3595,Z3595⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3881,(zp false [17,23,39] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 63 3 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z1044,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z1044,Z1044⟩,⟨Z1853,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨(R Z2755 u62 62),(R (R (zp false [5,15,54] [] 0 0 (by decide)) u6 6) u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R u8 Z1221 8),(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2063,(zp false [3,6] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨(R u26 Z2962 26),(R (zp false [5,30,51] [] 0 0 (by decide)) u6 6),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,55] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1414 26),(zp true [19,28,35] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3273 63) 64),(zp false [9,17,30] [] 0 0 (by decide)),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨Z1580,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3617,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),(zp false [17,29,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1104,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1887,(zp true [28,41,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (zp false [5,18,27] [] 0 0 (by decide)) u6 6) u92 92),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),(zp false [23,24,57] [] 0 0 (by decide)),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1293,(zp true [14,28,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,27] [40] 1 0 (by decide)) u6 6) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u63 bk43.2.2.2.2.2.2 63),(zp false [6,9,30] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.2 63),(R u63 bk43.2.2.2.2.2.2 63)⟩⟩,⟨⟨Z596,(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z596⟩,⟨Z1433,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1433,Z1433⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3399,(zp false [9,23,30] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z941,(zp true [11,28,41] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1610,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3675,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(zp false [18,23,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1157,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R Z1969 u6 6),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2853,(R (zp false [5,23,24] [] 0 0 (by decide)) u6 6),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z363 8),(zp true [26,28] [32] 0 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),(R u8 Z363 8)⟩,⟨(R u26 Z1318 26),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk43.2.1.1.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [6,24,29] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(zp false [39,53,54] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1498,(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),Z1498,Z1498⟩,⟨bk45.2.1.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3463,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z994,(zp true [11,41,59] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2660,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u6 6) u16 16),Z2660,Z2660⟩,⟨Z3735,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(zp false [20,23,24] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨Z1203,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1203,Z1203⟩,⟨Z2047,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨Z2882,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u6 6) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z478 26),(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R u26 Z478 26)⟩,⟨Z1371,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 Z3203 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [11,19,28] [] 0 0 (by decide)),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u26 Z1524 26),(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3570,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3570,Z3570⟩⟩,⟨⟨Z1016,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1016,Z1016⟩,⟨(R Z1778 u102 102),(zp true [26,31,55] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,9,39] [] 0 0 (by decide)) u6 6),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3800,(zp false [17,20,24] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [17,24,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1065,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1065,Z1065⟩,⟨Z1862,(zp true [28,31,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2787,(R (zp false [5,17,23] [] 0 0 (by decide)) u6 6),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2067 8),(zp false [3,51] [46] 0 1 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2975,(R (zp false [5,33,39] [] 0 0 (by decide)) u6 6),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,38] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk107.1.1.1.2.2.1⟩,⟨Z1418,(zp true [19,28,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 (R Z3290 u62 62) 64),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1584,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3632,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1113,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1113,Z1113⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2841,(R (zp false [5,18,54] [] 0 0 (by decide)) u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z310 8),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u8 Z310 8)⟩,⟨(R Z1305 u90 90),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2170,(R (zp false [5,30] [40] 1 0 (by decide)) u6 6),Z2170,Z2170⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z609,(zp true [41,55] [32] 0 1 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z609⟩,⟨Z1472,(zp true [19,41,59] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk109.2.1.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3434,(zp false [9,23,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z971,(zp true [11,31,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk113.2.1.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3684,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [18,23,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1161,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R Z2017 u47 47),(zp true [31,41,55] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u64 Z2857 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u6 6),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(zp false [23,39,57] [] 0 0 (by decide)),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1322 26),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk43.1.2.2.1.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1503,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u86 86) u112 112),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [24,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3498,(zp false [9,30,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z998,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2665,(R (zp false [5,6,30] [] 0 0 (by decide)) u6 6),Z2665,Z2665⟩,⟨Z3758,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z175,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(zp false [20,23,51] [] 0 0 (by decide)),Z175⟩,⟨(R u8 Z1207 8),(zp true [14,19,26] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2051,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z2051,Z2051⟩,⟨(R Z2890 u128 128),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u6 6) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(zp false [24,29,54] [] 0 0 (by decide)),(R Z507 u78 78)⟩,⟨Z1384,(R (zp true [19,21,55] [] 0 0 (by decide)) u86 86),Z1384,Z1384⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z758,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨(R u26 Z1531 26),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u6 6),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3578,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3578,Z3578⟩⟩,⟨⟨Z1022,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨(R Z1782 u102 102),(zp true [26,35,55] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3830,(zp false [17,20,51] [] 0 0 (by decide)),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1873,(zp true [28,35,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u63 Z2802 63),(R (zp false [5,17,30] [] 0 0 (by decide)) u6 6),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(zp false [20,53,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1254,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨(R (R Z2096 u102 102) u112 112),(R (R (zp false [5,15] [46] 0 1 (by decide)) u6 6) u16 16),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨Z2986,(R (zp false [5,39,54] [] 0 0 (by decide)) u6 6),Z2986,Z2986⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R Z586 u16 16)⟩,⟨(R u26 Z1424 26),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk45.1.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3339,(zp false [9,20,24] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z883,(zp true [11,26,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u63 Z1588 63),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.2.1.1.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3649,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [17,33,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1149,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R Z1939 u102 102),(zp true [31,35,55] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u64 Z2845 64),(R (zp false [5,20,29] [] 0 0 (by decide)) u6 6),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),(zp false [23,29,30] [] 0 0 (by decide)),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1310 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,(R (zp false [5,54] [46] 0 1 (by decide)) u6 6),Z2178,Z2178⟩,⟨Z3052,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(zp false [29,39,53] [] 0 0 (by decide)),(R Z615 u92 92)⟩,⟨Z1488,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),Z1488,Z1488⟩,⟨bk109.1.2.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3451,(zp false [9,24,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,35,41] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1638 64),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2626,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,⟨Z3710,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1165,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),Z1165,Z1165⟩,⟨Z2025,(zp true [31,55,59] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2867,(R (zp false [5,23,54] [] 0 0 (by decide)) u6 6),Z2867,Z2867⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,55] [16] 0 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1326 26),(zp true [14,41,55] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [6,29,39] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1514,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2505 49),(zp false [29,53] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(zp false [9,51,54] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨Z1002,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2671,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u6 6) u16 16),Z2671,Z2671⟩,⟨Z3763,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z187,(zp true [19,31] [16] 1 0 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z187⟩,⟨Z1212,(zp true [14,19,59] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2055,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u102 102) u112 112),Z2055,Z2055⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u6 6),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(zp false [24,30,51] [] 0 0 (by decide)),(R (R Z511 u78 78) u90 90)⟩,⟨Z1399,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1399,Z1399⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 (R u63 Z3213 63) 64),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z773,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z773,Z773⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2521 113),(zp false [3,6,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩,⟨⟨Z1031,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3868,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z1097,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),Z1097,Z1097⟩,⟨Z1882,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1882,Z1882⟩,⟨Z2816,(R (zp false [5,17,53] [] 0 0 (by decide)) u6 6),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (zp true [21,47] [32] 0 1 (by decide)) u86 86) u112 112),(zp false [23,24,39] [] 0 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1260 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R (zp false [5,20] [40] 1 0 (by decide)) u6 6),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u6 6),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R Z590 u16 16)⟩,⟨(R u26 Z1428 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3392,(zp false [9,20,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [11,26,55] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u63 Z1592 63),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3656,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [17,54,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1153,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨(R Z1965 u6 6),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u64 Z2849 64),(R (zp false [5,20,51] [] 0 0 (by decide)) u6 6),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(zp false [23,29,53] [] 0 0 (by decide)),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1314 26),(zp true [14,35,38] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2204,(zp false [6,23] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u64 Z3070 64),(zp false [6,18,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [55,59] [32] 0 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨Z1492,(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u86 86) u87 87) u112 112),Z1492,Z1492⟩,⟨Z2329,(zp false [23,39] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3456,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z990,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z990,Z990⟩,⟨Z1654,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z1654,Z1654⟩,⟨Z2652,(zp false [3,29,39] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3716,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [18,29,53] [] 0 0 (by decide)),(R u8 Z146 8)⟩,⟨Z1171,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1171,Z1171⟩,⟨Z2038,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z2038,Z2038⟩,⟨Z2873,(R (zp false [5,24,30] [] 0 0 (by decide)) u6 6),Z2873,Z2873⟩⟩,⟨⟨Z459,(zp true [26,59] [32] 0 1 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z459⟩,⟨(R u26 Z1333 26),(zp true [14,55,59] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3191 126),(zp false [6,30,54] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1518,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1518,Z1518⟩,⟨bk113.1.1.1.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3546,(zp false [9,54,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z1006,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1006,Z1006⟩,⟨Z1754,(zp true [26,28,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2675,(R (zp false [5,9,24] [] 0 0 (by decide)) u6 6),Z2675,Z2675⟩,⟨Z3793,(zp false [17,18,29] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z191,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z191⟩,⟨Z1216,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1216,Z1216⟩,⟨(R u8 Z2059 8),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u6 6),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,41] [32] 0 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R u63 Z3269 63) 64),(zp false [9,17,23] [] 0 0 (by decide)),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z809,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z809,Z809⟩,⟨(R u63 Z1576 63),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3613,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z1039 u92 92),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3882,(zp false [17,23,51] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1045,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1045,Z1045⟩,⟨Z1856,(zp true [26,55,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u126 Z2762 126),(R (R (zp false [5,15,57] [] 0 0 (by decide)) u6 6) u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1223,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1223,Z1223⟩,⟨(R u8 Z2064 8),(zp false [3,17] [46] 0 1 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u26 Z2966 26),(R (zp false [5,30,53] [] 0 0 (by decide)) u6 6),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,59] [16] 1 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.1⟩,⟨(R u26 Z1415 26),(zp true [19,28,41] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.2.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 (R u63 Z3274 63) 64),(zp false [9,17,53] [] 0 0 (by decide)),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u63 Z1581 63),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u86 86) u112 112),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3618,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1106,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1888,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨(R (R Z2838 u87 87) u127 127),(R (zp false [5,18,29] [] 0 0 (by decide)) u6 6),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z300,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z300⟩,⟨(R Z1301 u90 90),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [5,27] [46] 0 1 (by decide)) u6 6) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z602,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z602⟩,⟨Z1438,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1438,Z1438⟩,⟨bk109.1.2.2.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3401,(zp false [9,23,51] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨Z959,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z959,Z959⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk113.2.1.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3677,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(zp false [18,23,30] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1158,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1996,(zp true [31,38,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 Z2854 64),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u6 6) u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [26,31] [16] 1 0 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u8 Z372 8)⟩,⟨(R u26 Z1319 26),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [6,24,54] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(zp false [51,53,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1499,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1499,Z1499⟩,⟨bk45.2.1.2.1.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3464,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z995,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z995,Z995⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2661,(R (zp false [5,6,17] [] 0 0 (by decide)) u6 6),Z2661,Z2661⟩,⟨Z3737,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u8 Z160 8)⟩,⟨(R u8 Z1204 8),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2048,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2885,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u6 6) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z489,(zp true [28,41] [16] 1 0 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z489⟩,⟨Z1381,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1381,Z1381⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 Z3204 126),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u26 Z1525 26),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u112 112),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u6 6),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3572,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z1018,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨(R Z1779 u102 102),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u6 6),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3811,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1088,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1088,Z1088⟩,⟨Z1863,(zp true [28,31,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u63 Z2795 63),(R (zp false [5,17,24] [] 0 0 (by decide)) u6 6),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2068 8),(R (zp false [5,9] [40] 1 0 (by decide)) u6 6),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u126 Z2978 126),(R (zp false [5,33,53] [] 0 0 (by decide)) u6 6),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk107.1.1.1.2.2.2⟩,⟨Z1419,(zp true [19,31,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3317,(zp false [9,18,29] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u63 Z1585 63),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3633,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z1116 u6 6),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1913,(zp true [31,35,38] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u64 Z2842 64),(R (zp false [5,20,23] [] 0 0 (by decide)) u6 6),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z320,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z320⟩,⟨Z1306,(zp true [14,28,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2175,(R (zp false [5,30] [46] 0 1 (by decide)) u6 6),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z612 u92 92),(zp true [41,59] [32] 0 1 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R Z612 u92 92)⟩,⟨Z1473,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3436,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z982,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z982,Z982⟩,⟨Z1625,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u112 112),Z1625,Z1625⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3688,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1162,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R Z2018 u47 47),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u64 Z2858 64),(R (zp false [5,23,39] [] 0 0 (by decide)) u6 6),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [26,38] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1323 26),(zp true [14,38,55] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1504,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z1504,Z1504⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [24,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3500,(zp false [9,30,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z999,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2666,(R (zp false [5,6,39] [] 0 0 (by decide)) u6 6),Z2666,Z2666⟩,⟨Z3759,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z176,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(zp false [20,23,53] [] 0 0 (by decide)),Z176⟩,⟨(R u8 Z1209 8),(zp true [14,19,28] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2052,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),Z2052,Z2052⟩,⟨(R Z2891 u128 128),(R (R (zp false [5,27,54] [] 0 0 (by decide)) u6 6) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [28,55] [16] 1 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90)⟩,⟨Z1385,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z764,(zp true [11,19,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1533,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1533,Z1533⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u6 6),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3582,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3582,Z3582⟩⟩,⟨⟨Z1025,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1025,Z1025⟩,⟨Z1784,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3843,(zp false [17,20,53] [] 0 0 (by decide)),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨(R Z1093 u86 86),(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1876,(zp true [28,35,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u63 Z2805 63),(R (zp false [5,17,33] [] 0 0 (by decide)) u6 6),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨(R u26 Z1255 26),(zp true [14,26,28] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (zp false [5,17] [40] 0 0 (by decide)) u6 6),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2989 126),(R (zp false [5,39,57] [] 0 0 (by decide)) u6 6),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R Z587 u16 16)⟩,⟨(R u26 Z1425 26),(zp true [19,31,55] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk45.2.1.1.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3352,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1589,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3651,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1150,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1150,Z1150⟩,⟨Z1944,(zp true [31,35,59] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2846,(R (zp false [5,20,30] [] 0 0 (by decide)) u6 6),Z2846,Z2846⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(zp false [23,29,33] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2201,(R (zp false [5,57] [40] 1 0 (by decide)) u6 6),Z2201,Z2201⟩,⟨(R u64 Z3063 64),(zp false [6,18,23] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(zp false [29,39,54] [] 0 0 (by decide)),(R Z616 u92 92)⟩,⟨Z1489,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87),Z1489,Z1489⟩,⟨bk109.1.2.1.1.2,(zp false [23,29] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3452,(zp false [9,24,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z986,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z986,Z986⟩,⟨(R u64 Z1643 64),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2628,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,⟨Z3712,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1166,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1166,Z1166⟩,⟨Z2026,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z2026,Z2026⟩,⟨Z2869,(R (zp false [5,23,57] [] 0 0 (by decide)) u6 6),Z2869,Z2869⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,55] [16] 1 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1327 26),(zp true [14,41,59] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1515,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1515,Z1515⟩,⟨bk113.1.1.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3533,(zp false [9,51,57] [] 0 0 (by decide)),Z3533,Z3533⟩⟩,⟨⟨Z1003,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1731,(zp true [26,28,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2672,(R (zp false [5,9,17] [] 0 0 (by decide)) u6 6),Z2672,Z2672⟩,⟨Z3764,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [19,31] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨(R u8 Z1213 8),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2056 8),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u6 6),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z512,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(zp false [24,30,53] [] 0 0 (by decide)),Z512⟩,⟨Z1400,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3215 63) 64),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨Z774,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z774,Z774⟩,⟨Z1572,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1572,Z1572⟩,⟨Z2522,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,⟨Z3593,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3593,Z3593⟩⟩,⟨⟨Z1034,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u6 6) u16 16) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3875,(zp false [17,23,29] [] 0 0 (by decide)),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z1099,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1099,Z1099⟩,⟨Z1883,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z1883,Z1883⟩,⟨Z2819,(R (zp false [5,17,54] [] 0 0 (by decide)) u6 6),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (zp true [21,59] [16] 0 0 (by decide)) u86 86),(zp false [23,24,51] [] 0 0 (by decide)),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1261 26),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,20] [46] 0 1 (by decide)) u6 6),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u6 6),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z591 u16 16)⟩,⟨(R u26 Z1429 26),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,24] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3393,(zp false [9,23,24] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R Z932 u86 86),(zp true [11,26,59] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1599,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),Z1599,Z1599⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3670,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [18,20,23] [] 0 0 (by decide)),bk1.2.1.1.2.2.2⟩,⟨Z1154,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1154,Z1154⟩,⟨(R Z1966 u6 6),(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2850,(R (zp false [5,20,53] [] 0 0 (by decide)) u6 6),Z2850,Z2850⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [23,29,54] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),(zp true [14,35,41] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2206,(zp false [6,23] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z3080,(zp false [6,20,29] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(zp false [30,53,57] [] 0 0 (by decide)),bk45.1.1.1.2.1⟩,⟨Z1493,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u86 86) u87 87),Z1493,Z1493⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3458,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z991,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z991,Z991⟩,⟨Z1659,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1659,Z1659⟩,⟨Z2653,(zp false [3,29,51] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3721,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [14,38] [32] 0 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),(R u8 Z152 8)⟩,⟨Z1172,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2043,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨Z2876,(R (zp false [5,24,53] [] 0 0 (by decide)) u6 6),Z2876,Z2876⟩⟩,⟨⟨(R u26 Z471 26),(zp true [28,31] [16] 1 0 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u26 Z471 26)⟩,⟨Z1360,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3193 126),(zp false [6,30,57] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z724,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨Z1519,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1519,Z1519⟩,⟨bk113.1.1.1.1.2.1,(zp false [54,57] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3563,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3563,Z3563⟩⟩,⟨⟨Z1007,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1755,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1755,Z1755⟩,⟨Z2676,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u6 6) u92 92),Z2676,Z2676⟩,⟨Z3794,(zp false [17,18,39] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(zp true [19,55] [32] 0 1 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z192 u72 72)⟩,⟨(R u8 Z1217 8),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2060,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2060,Z2060⟩,⟨Z2942,(R (zp false [5,29,57] [] 0 0 (by decide)) u6 6),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(zp false [24,51,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨(R Z1409 u92 92),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [9,17,24] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1577,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u86 86) u112 112),Z1577,Z1577⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3614,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3614,Z3614⟩⟩,⟨⟨(R Z1040 u92 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(zp true [26,41,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2731,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u6 6) u16 16),Z2731,Z2731⟩,⟨Z3883,(zp false [17,23,53] [] 0 0 (by decide)),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
