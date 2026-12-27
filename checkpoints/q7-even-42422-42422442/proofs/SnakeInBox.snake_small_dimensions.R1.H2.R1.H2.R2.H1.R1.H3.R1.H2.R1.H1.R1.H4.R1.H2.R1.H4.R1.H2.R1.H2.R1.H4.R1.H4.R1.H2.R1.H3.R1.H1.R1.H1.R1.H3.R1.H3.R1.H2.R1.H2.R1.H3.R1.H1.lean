import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23290 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262583201856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4094107685) (lf 1007643) (lf 1720444884832141422)) (node (node (lf 13624270987) (lf 90169080578056) (lf 13624270987) (lf 13624270987)) (lf 8389140541) (lf 15638257863) (lf 3391829)) (node (node (lf 1261056275651919880) (lf 9002749779680795328532) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 12101532535098123534404) (lf 9298240007368016167116) (lf 13423370312)) (node (node (lf 31338833158153) (lf 127555295051826) (lf 31338833158153) (lf 31338833158153)) (lf 13758963857) (lf 17114800375) (lf 86871082516496))) (node (node (node (lf 1089541) (lf 116561923440716) (lf 1089541) (lf 1089541)) (lf 101717107859607) (lf 15101305045) (lf 3457297)) (node (node (lf 43432789811215) (lf 104462731952136) (lf 43432789811215) (lf 43432789811215)) (lf 106115691372703) (lf 136904835915977) (lf 3539297)) (node (node (lf 1288063580369010710) (lf 97866467393556) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 15772262603) (lf 9372026984762366017742) (lf 16107724912)) (node (node (lf 11611234443) (lf 1556542) (lf 11611234443) (lf 11611234443)) (lf 12544200349672429617172) (lf 13872496542763149099064) (lf 92369580261406))) (node (node (node (lf 7231862348606289805445) (lf 139652204838996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8120705081) (lf 1892581) (lf 3227941)) (node (node (lf 149534722342924) (lf 91268860657676) (lf 149534722342924) (lf 149534722342924)) (lf 12953559225) (lf 16040960235) (lf 3449251)) (node (node (lf 123158188507280) (lf 104464611000356) (lf 123158188507280) (lf 123158188507280)) (lf 15906480269) (lf 1990771) (lf 954870333990141982)) (node (node (lf 130303739125925) (lf 8707718987882426777656) (lf 130303739125925) (lf 130303739125925)) (lf 974919) (lf 17114833147) (lf 109962437656616))) (node (node (node (lf 4899086345) (lf 7379562412976084877352) (lf 4899086345) (lf 4899086345)) (lf 12685041835) (lf 7047258149) (lf 3424585)) (node (node (lf 696341) (lf 8707709956493916209164) (lf 696341) (lf 696341)) (lf 125908377182341) (lf 68726792233005) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 130852890460196) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 113813078204559) (lf 139104664576213) (lf 138551552819324)) (node (lf 7449600039) (lf 6510288969) (lf 114852565098911132447113276) (lf 131952938975276)))) (node (node (node (node (lf 1335429) (lf 136352327729216) (lf 1335429) (lf 1335429)) (lf 7852204069) (lf 1810587) (lf 14093884496544902529086)) (node (node (lf 42334217707533) (lf 93467615510536) (lf 42334217707533) (lf 42334217707533)) (lf 16980123837) (lf 16577781927) (lf 3539285)) (node (node (lf 1261056277933621256) (lf 97866467393556) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 13490512069) (lf 9298226494919463764140) (lf 13691805772)) (node (node (lf 10920724715757726105608) (lf 1458226) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16175079625) (lf 16577880247) (lf 105562780467216))) (node (node (node (lf 2483134469) (lf 138552156323916) (lf 2483134469) (lf 2483134469)) (lf 9076653869361651925158) (lf 16980353237) (lf 3408153)) (node (node (lf 113810124972175) (lf 130851011411976) (lf 113810124972175) (lf 113810124972175)) (lf 17114325175) (lf 136904835899593) (lf 3342697)) (node (node (lf 12819095707) (lf 9002839851673342902292) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 1144046262788341966) (lf 16644595832)) (node (node (lf 33538124898341) (lf 1900648) (lf 33538124898341) (lf 33538124898341)) (lf 134704738771093) (lf 136905641238745) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 136901614297257) (lf 1876131) (lf 3350935)) (node (node (lf 9731956877) (lf 101164465455116) (lf 9731956877) (lf 9731956877)) (lf 1630403) (lf 16846282987) (lf 3187075)) (node (node (lf 1368227) (lf 134151425392676) (lf 1368227) (lf 1368227)) (lf 8707854107422429315212) (lf 16577880243) (lf 1144021518340046878)) (node (node (lf 103915460010125) (lf 129754720993336) (lf 103915460010125) (lf 103915460010125)) (lf 1777863) (lf 17114816755) (lf 123156577386536))) (node (node (node (lf 110510650499205) (lf 8265096202707324796972) (lf 110510650499205) (lf 110510650499205)) (lf 16845873323) (lf 15638241477) (lf 3375437)) (node (node (lf 14228299908) (lf 129751768203276) (lf 14228299908) (lf 14228299908)) (lf 8412670172895966150788) (lf 139104127639757) (lf 13087408144)) (node (node (lf 819747502366670982) (lf 1359910) (lf 819747502366670982) (lf 819747502366670982)) (lf 13893214409) (lf 139104664461525) (lf 918844288233209928)) (node (lf 12282388627) (lf 729161) (lf 139105067180221) (lf 12886392896)))) (node (node (node (node (lf 1335431) (lf 113263120072776) (lf 1335431) (lf 1335431)) (lf 7852236821) (lf 137453719077018) (lf 140204243271870)) (node (node (lf 112711552868493) (lf 104462731952136) (lf 112711552868493) (lf 112711552868493)) (lf 1564735) (lf 66528037642313) (lf 3391835)) (node (node (lf 10671579283) (lf 107762072190996) (lf 10671579283) (lf 10671579283)) (lf 15638012101) (lf 69826572574799) (lf 14228414548)) (node (node (lf 128105521160357) (lf 130854232637496) (lf 128105521160357) (lf 128105521160357)) (lf 1080987069697327304) (lf 2039929) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 131955220676686) (lf 11074084997) (lf 11074084997)) (lf 9076653868811560468630) (lf 193520556802136) (lf 3522841)) (node (node (lf 927820697673220230) (lf 6789068428839538032652) (lf 927820697673220230) (lf 927820697673220230)) (lf 1581121) (lf 136904835670185) (lf 3457393)) (node (node (lf 12953313425) (lf 104463537258516) (lf 12953313425) (lf 12953313425)) (lf 12249124504285601103884) (lf 1657386792662171752) (lf 16913031292)) (node (node (lf 59927477723179) (lf 1949806) (lf 59927477723179) (lf 59927477723179)) (lf 1098999269854716100) (lf 1121531563521933528) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 136352328261814) (lf 1892515) (lf 3473729)) (node (node (lf 1187981) (lf 129751768203276) (lf 1187981) (lf 1187981)) (lf 55530505183301) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 97867541135396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1504262753983479822) (lf 8389566579) (lf 1144021519011135528)) (node (node (lf 846771849111306380) (lf 129754989428796) (lf 846771849111306380) (lf 846771849111306380)) (lf 1630359) (lf 2056427) (lf 139649252048936))) (node (node (node (lf 900812294115631238) (lf 8855446073854818779212) (lf 900812294115631238) (lf 900812294115631238)) (lf 855787295240175770) (lf 15906676901) (lf 3539277)) (node (node (lf 12282159251) (lf 103363622961166) (lf 12282159251) (lf 12282159251)) (lf 13490512007) (lf 132507057823949) (lf 13087522846)) (node (node (lf 1035927981061849222) (lf 107763548586026) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101190345) (lf 1117027414004498644) (lf 1144026468625399884)) (node (lf 3825623077) (lf 16711885013) (lf 139104127525053) (lf 14228570196)))) (node (node (node (node (lf 1597579) (lf 136352864600136) (lf 1597579) (lf 1597579)) (lf 101717107957911) (lf 8389402717) (lf 3547567)) (node (node (lf 918828891447050372) (lf 97865662087176) (lf 918828891447050372) (lf 918828891447050372)) (lf 8523341855) (lf 108807751488355205487820840) (lf 3440993)) (node (node (lf 1269899) (lf 134150351650836) (lf 1269899) (lf 1269899)) (lf 8560262138234951729288) (lf 8523735119) (lf 15033983072)) (node (node (lf 1044928033423917192) (lf 129754989428796) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1080987069563076752) (lf 13872496543863466164280) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 8120705081) (lf 1843421) (lf 3473695)) (node (node (lf 1187857) (lf 6567779557548658819084) (lf 1187857) (lf 1187857)) (lf 175926223011896) (lf 9150666052579047833768) (lf 3252619)) (node (node (lf 12886196368) (lf 93469494558756) (lf 12886196368) (lf 12886196368)) (lf 130305886871693) (lf 16175194349) (lf 107214598815774)) (node (node (lf 59926403915789) (lf 103366038880306) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653250196) (lf 1121531562716496056) (lf 139648580960286))) (node (node (node (lf 2751537159) (lf 7527046288075924013086) (lf 2751537159) (lf 2751537159)) (lf 12819341491) (lf 1990851) (lf 3195205)) (node (node (lf 12013707411) (lf 9002812825677532119052) (lf 12013707411) (lf 12013707411)) (lf 125908377215173) (lf 68727060930637) (lf 3359103)) (node (node (lf 774711505958748292) (lf 9002857874867945439268) (lf 774711505958748292) (lf 774711505958748292)) (lf 16040714443) (lf 8389566565) (lf 131954483052656)) (node (node (lf 1062952877763625100) (lf 130857453863016) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288981) (lf 14020088513050675347548) (lf 112161729380396))) (node (node (node (lf 10403029131) (lf 76974940848136) (lf 10403029131) (lf 10403029131)) (lf 1126003272882405530) (lf 1892455) (lf 3457359)) (node (node (lf 819742003734659206) (lf 90169885884436) (lf 819742003734659206) (lf 819742003734659206)) (lf 57729259987013) (lf 132507057627309) (lf 1597622)) (node (node (lf 57727112241189) (lf 101166478721066) (lf 57727112241189) (lf 57727112241189)) (lf 15101190289) (lf 8523817079) (lf 1144037463741677664)) (node (lf 4094058517) (lf 1007709) (lf 1139548160517701820) (lf 16912924796))))) (node (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 4094107669) (lf 1558312547454107674) (lf 1720444884832141374)) (node (node (lf 13624500363) (lf 90169080578056) (lf 13624500363) (lf 13624500363)) (lf 68723839311917) (lf 15638257831) (lf 3424597)) (node (node (lf 1261056277933637652) (lf 90169885884436) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 12101460469257547055112) (lf 9298240007368016167084) (lf 13690830883)) (node (node (lf 57728185999397) (lf 129754318340146) (lf 57728185999397) (lf 57728185999397)) (lf 16175079629) (lf 16712130791) (lf 92368640737296))) (node (node (node (lf 1409359877) (lf 123158993305676) (lf 1409359877) (lf 1409359877)) (lf 135802102669479) (lf 15101305037) (lf 3490065)) (node (node (lf 5301739535) (lf 107761266884616) (lf 5301739535) (lf 5301739535)) (lf 140200686117047) (lf 136904835915945) (lf 3162467)) (node (node (lf 1288063580369010702) (lf 6936804515414115024916) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 13758980235) (lf 1144046262788374758) (lf 16643981347)) (node (node (lf 15772000427) (lf 129755526299716) (lf 15772000427) (lf 15772000427)) (lf 12544308438262711230484) (lf 136905775554793) (lf 94568603549726))) (node (node (node (lf 1006706695) (lf 131956428636256) (lf 1006706695) (lf 1006706695)) (lf 8120639529) (lf 1925349) (lf 3326245)) (node (node (lf 149534722342920) (lf 93467883945996) (lf 149534722342920) (lf 149534722342920)) (lf 106115624304824) (lf 16846266603) (lf 3473785)) (node (node (lf 15033958544) (lf 127554355527716) (lf 15033958544) (lf 15033958544)) (lf 130306960629957) (lf 16577896691) (lf 1080971123556745246)) (node (node (lf 103915460059277) (lf 8781505964177399201848) (lf 103915460059277) (lf 103915460059277)) (lf 581655) (lf 16980599027) (lf 112161460944936))) (node (node (node (lf 40134926016521) (lf 9150449844055423057960) (lf 40134926016521) (lf 40134926016521)) (lf 12685041819) (lf 6778560549) (lf 3457353)) (node (node (lf 10000416900) (lf 103363488743436) (lf 10000416900) (lf 10000416900)) (lf 8412670172896167502018) (lf 139104396091627) (lf 3506559)) (node (node (lf 100616656707719) (lf 134151425392676) (lf 100616656707719) (lf 100616656707719)) (lf 131405532717199) (lf 139104933028069) (lf 139651064447102)) (node (lf 7449600015) (lf 8120967257) (lf 14020088509751603462204) (lf 136350985551916)))) (node (node (node (node (lf 1597573) (lf 138551351017536) (lf 1597573) (lf 1597573)) (lf 7852204053) (lf 2056395) (lf 140204511772910)) (node (node (lf 9887652990688889487364) (lf 97865662087176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 16980091053) (lf 15503777959) (lf 3359063)) (node (node (lf 1269787) (lf 101165002326036) (lf 1269787) (lf 1269787)) (lf 128106595147973) (lf 9298240007367613317292) (lf 13825761358)) (node (node (lf 128104447402149) (lf 103366441533496) (lf 128104447402149) (lf 128104447402149)) (lf 15101141137) (lf 17114783975) (lf 109960827043856))) (node (node (node (lf 4630814725) (lf 139651667968076) (lf 4630814725) (lf 4630814725)) (lf 9076653869361651925142) (lf 16980353229) (lf 3424537)) (node (node (lf 113810124955783) (lf 134149546344456) (lf 113810124955783) (lf 113810124955783)) (lf 17114325151) (lf 136904835899561) (lf 3375473)) (node (node (lf 10671546511) (lf 101165002326036) (lf 10671546511) (lf 10671546511)) (lf 59928551661581) (lf 1144045712696983758) (lf 16912449571)) (node (node (lf 24741897609229) (lf 134156257230956) (lf 24741897609229) (lf 24741897609229)) (lf 134705007206597) (lf 136905641238713) (lf 112160789856286))) (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 136902151184553) (lf 1925351) (lf 3375425)) (node (node (lf 9731956873) (lf 103363488743436) (lf 9731956873) (lf 9731956873)) (lf 1663171) (lf 16040943819) (lf 3219847)) (node (node (lf 1400995) (lf 1343524) (lf 1400995) (lf 1400995)) (lf 1695823) (lf 16846315699) (lf 100066833752104)) (node (node (lf 130304812884133) (lf 134152767569976) (lf 130304812884133) (lf 130304812884133)) (lf 2023641) (lf 17114816747) (lf 131952670539816))) (node (node (node (lf 756683911430455428) (lf 8855446056262632734764) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819259563) (lf 15638241445) (lf 3391821)) (node (node (lf 1237015) (lf 130851279847436) (lf 1237015) (lf 1237015)) (lf 5302198343) (lf 139104127639725) (lf 878294295977984016)) (node (node (lf 1035927981128999074) (lf 97867943788586) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 15101190349) (lf 9298276040563618513108) (lf 1144024269602144328)) (node (lf 16308953267) (lf 991321) (lf 139104664527069) (lf 13423263816)))) (node (node (node (node (lf 1597575) (lf 116561655005256) (lf 1597575) (lf 1597575)) (lf 7852040213) (lf 1810525) (lf 1148555360443678910)) (node (node (lf 774698310208405636) (lf 127552476479496) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362592287) (lf 66528037642281) (lf 3318163)) (node (node (lf 10671579275) (lf 127553281785876) (lf 10671579275) (lf 10671579275)) (lf 13490495625) (lf 8523751535) (lf 14227767363)) (node (node (lf 128104447385737) (lf 134152767569976) (lf 128104447385737) (lf 128104447385737)) (lf 1008919579920498832) (lf 66528440295481) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 136353267253326) (lf 13221568645) (lf 13221568645)) (lf 1515577) (lf 193520556802136) (lf 3359007)) (node (node (lf 927828394321764490) (lf 9002677717688710758412) (lf 927828394321764490) (lf 927828394321764490)) (lf 1441187619047702584) (lf 9150666052579048063176) (lf 3482023)) (node (node (lf 15100797073) (lf 107762072190996) (lf 15100797073) (lf 15100797073)) (lf 13758980293) (lf 202317723713644) (lf 17046986878)) (node (node (lf 59926403964941) (lf 1998964) (lf 59926403964941) (lf 59926403964941)) (lf 990910679573102740) (lf 1121531563521933496) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 139654620758136) (lf 11208417415) (lf 11208417415)) (lf 136351858475176) (lf 1990891) (lf 3506497)) (node (node (lf 1187977) (lf 134149814779916) (lf 1187977) (lf 1187977)) (lf 97926681079912863791333380) (lf 1941613) (lf 3441021)) (node (node (lf 95119098552453) (lf 6936804524210208047140) (lf 95119098552453) (lf 95119098552453)) (lf 1504262753983447054) (lf 68727597867093) (lf 107215270101056)) (node (node (lf 1062952877763674276) (lf 130854501072956) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2023575) (lf 2072701) (lf 12215222316))) (node (node (node (lf 900812294115631236) (lf 9298167931624653324364) (lf 900812294115631236) (lf 900812294115631236)) (lf 1126004373065187498) (lf 16443547845) (lf 3359055)) (node (node (lf 10671546503) (lf 127552879132686) (lf 10671546503) (lf 10671546503)) (lf 15503843527) (lf 132507057823917) (lf 11275624488)) (node (node (lf 1384489) (lf 129753781469226) (lf 1384489) (lf 1384489)) (lf 16174932169) (lf 1135041812513980628) (lf 1117009268907638868)) (node (lf 3825623061) (lf 16711950553) (lf 1139548161054703836) (lf 15033876576)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 135802102669491) (lf 6241820749) (lf 3244301)) (node (node (lf 918828891648401540) (lf 8707691939896383438856) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953575607) (lf 108807751488355205487591464) (lf 3473761)) (node (node (lf 1302559) (lf 1212436) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 140203907735787) (lf 16107044899)) (node (node (lf 1044936279962468488) (lf 134153036005436) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1744981) (lf 13872496543863466033208) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (lf 466985) (lf 1843417) (lf 3490079)) (node (node (lf 9346855575561) (lf 6789140486433576091660) (lf 9346855575561) (lf 9346855575561)) (lf 106115691421881) (lf 9150666052578913616040) (lf 3375481)) (node (node (lf 15033680016) (lf 97867541135396) (lf 15033680016) (lf 15033680016)) (lf 15906480325) (lf 16175194345) (lf 878307491057238046)) (node (node (lf 59927477723149) (lf 134152364916786) (lf 59927477723149) (lf 59927477723149)) (lf 729159) (lf 1121530463204868280) (lf 94569274638376))) (node (node (node (lf 4899020807) (lf 7600833264370896437278) (lf 4899020807) (lf 4899020807)) (lf 12819341483) (lf 1990819) (lf 3342661)) (node (node (lf 12013723795) (lf 97865930522636) (lf 12013723795) (lf 12013723795)) (lf 117111478853765) (lf 68727060930605) (lf 3383707)) (node (node (lf 1026915284316102818) (lf 103365099356196) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13893197967) (lf 8389566549) (lf 136351656992888)) (node (node (lf 4228210727) (lf 134156257230956) (lf 4228210727) (lf 4228210727)) (lf 5973385289) (lf 14020088513050675347516) (lf 113261241024556))) (node (node (node (lf 11476770955) (lf 76974940848136) (lf 11476770955) (lf 11476770955)) (lf 1126004372394033306) (lf 7449944167) (lf 3490127)) (node (node (lf 3825393673) (lf 6567779561946705330196) (lf 3825393673) (lf 3825393673)) (lf 40136939708425) (lf 139104127590573) (lf 12886237248)) (node (node (lf 31338833174537) (lf 103365502009386) (lf 31338833174537) (lf 31338833174537)) (lf 16174932113) (lf 8523800691) (lf 1144046259834699888)) (node (lf 3422855189) (lf 761883) (lf 9335178535360133824700) (lf 17047142526))))) (node (node (node (node (node (lf 1138821) (lf 123158187999296) (lf 1138821) (lf 1138821)) (lf 7852236857) (lf 1810635) (lf 1720444884832075838)) (node (node (lf 7453250302387237781643) (lf 91268592222216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8389107757) (lf 16040911047) (lf 3473749)) (node (node (lf 10330573028832359645192) (lf 93468420816916) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 12101532535098123534344) (lf 8855504637150434525356) (lf 13691543628)) (node (node (lf 57727112224777) (lf 130853829984306) (lf 57727112224777) (lf 57727112224777)) (lf 15101173905) (lf 16712130743) (lf 94567664025616))) (node (node (node (lf 2483101701) (lf 131955086458956) (lf 2483101701) (lf 2483101701)) (lf 105015642841255) (lf 16980386013) (lf 3522833)) (node (node (lf 5301854223) (lf 127552476479496) (lf 5301854223) (lf 5301854223)) (lf 140200686117023) (lf 128108608430249) (lf 3309923)) (node (node (lf 1288063580368977934) (lf 8560117993903508357140) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 15772278987) (lf 1080995317913796814) (lf 16644333688)) (node (node (lf 1053936882281627786) (lf 1605700) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12544308436063486509076) (lf 136905775554745) (lf 12215107614))) (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 106115288719529) (lf 1990885) (lf 3424553)) (node (node (lf 149534722326536) (lf 93467883945996) (lf 149534722326536) (lf 149534722326536)) (lf 565315) (lf 15906726091) (lf 3506553)) (node (node (lf 303139) (lf 129753378816036) (lf 303139) (lf 303139)) (lf 130305886822541) (lf 16846332147) (lf 1134996726899245086)) (node (node (lf 130304812884139) (lf 107764488110136) (lf 130304812884139) (lf 130304812884139)) (lf 974871) (lf 16980599019) (lf 113260972589096))) (node (node (node (lf 4899282953) (lf 8265060173910305767468) (lf 4899282953) (lf 4899282953)) (lf 16845873331) (lf 15906709733) (lf 3490121)) (node (node (lf 14228299922) (lf 104463000387596) (lf 14228299922) (lf 14228299922)) (lf 7822338331541218279556) (lf 132507057873101) (lf 3539327)) (node (node (lf 127005875314855) (lf 101166210285606) (lf 127005875314855) (lf 127005875314855)) (lf 131405532684431) (lf 139104933028053) (lf 918841539252813888)) (node (lf 1360147564766511118) (lf 794713) (lf 139105067245805) (lf 138550008840236)))) (node (node (node (node (lf 1138823) (lf 139650862661696) (lf 1138823) (lf 1138823)) (lf 4093943829) (lf 1663131) (lf 140204511772862)) (node (node (lf 112709673787531) (lf 101164197019656) (lf 112709673787531) (lf 112709673787531)) (lf 139101174472877) (lf 9076870068535266164902) (lf 3424599)) (node (node (lf 2080595987) (lf 103364025614356) (lf 2080595987) (lf 2080595987)) (lf 13490512009) (lf 1957999) (lf 13826023502)) (node (node (lf 128104447402121) (lf 127555697705016) (lf 128104447402121) (lf 128104447402121)) (lf 16174882961) (lf 17114783927) (lf 112159850332176))) (node (node (node (lf 9463472261) (lf 116562057658446) (lf 9463472261) (lf 9463472261)) (lf 9076626847213796245654) (lf 1135030266232471756) (lf 3473689)) (node (node (lf 711647915559436422) (lf 81373255860236) (lf 711647915559436422) (lf 711647915559436422)) (lf 140200551833759) (lf 136905372803273) (lf 3408241)) (node (node (lf 12819095703) (lf 9002857866071852417044) (lf 12819095703) (lf 12819095703)) (lf 12249124504285601153092) (lf 1974385) (lf 16912769148)) (node (node (lf 59926403964965) (lf 1933420) (lf 59926403964965) (lf 59926403964965)) (lf 134705007206549) (lf 136905641107641) (lf 113260301500446))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 105565532897448) (lf 1990887) (lf 3408193)) (node (node (lf 1187983) (lf 107761535320076) (lf 1187983) (lf 1187983)) (lf 1613893) (lf 16040943787) (lf 3375485)) (node (node (lf 1466531) (lf 6789203550022498926628) (lf 1466531) (lf 1466531)) (lf 1504262753983479878) (lf 1126035163149394098) (lf 107214598897704)) (node (node (lf 130303739076749) (lf 104466221613116) (lf 130303739076749) (lf 130303739076749)) (lf 1777815) (lf 2089211) (lf 136350717116456))) (node (node (node (lf 900799099506311300) (lf 1116998272918945856) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819194011) (lf 16443613413) (lf 3457357)) (node (node (lf 253975) (lf 134149814779916) (lf 253975) (lf 253975)) (lf 13893181639) (lf 130307900154029) (lf 1144021517400522768)) (node (node (lf 1035920284480454790) (lf 101166478721066) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16174932173) (lf 1135043461982863588) (lf 1080976073842098252)) (node (lf 16308920467) (lf 15101272277) (lf 139104664527037) (lf 13691699276)))) (node (node (node (node (lf 1204363) (lf 123158724870216) (lf 1204363) (lf 1204363)) (lf 105015777091763) (lf 6510321749) (lf 3293443)) (node (node (lf 918813498284261508) (lf 129751499767816) (lf 918813498284261508) (lf 918813498284261508)) (lf 8523358271) (lf 62129453998121) (lf 3375457)) (node (node (lf 1302683) (lf 129752305074196) (lf 1302683) (lf 1302683)) (lf 128107668906181) (lf 7584211023) (lf 14228676692)) (node (node (lf 828755251310133384) (lf 1507384) (lf 828755251310133384) (lf 828755251310133384)) (lf 1080977173958426768) (lf 66528306077753) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 138552290541646) (lf 10000375941) (lf 10000375941)) (lf 4362543145) (lf 193520556802136) (lf 3408159)) (node (node (lf 927828394321764486) (lf 81373255860236) (lf 927828394321764486) (lf 927828394321764486)) (lf 175926223028284) (lf 9150666052579048063144) (lf 3506545)) (node (node (lf 15101075615) (lf 134150351650836) (lf 15101075615) (lf 15101075615)) (lf 15906480331) (lf 202317723713640) (lf 17047249022)) (node (node (lf 33538124849165) (lf 9002839868166017318962) (lf 33538124849165) (lf 33538124849165)) (lf 1098999269854716052) (lf 1121531563521802424) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (lf 1116998273120780456) (lf 1925315) (lf 3522881)) (node (node (lf 10134659219) (lf 1146892) (lf 10134659219) (lf 10134659219)) (lf 97926681115943859833552900) (lf 68726792478797) (lf 3473789)) (node (node (lf 125905692598437) (lf 9002839860469435924516) (lf 125905692598437) (lf 125905692598437)) (lf 12322920480632667160590) (lf 8389599349) (lf 112163273752652)) (node (node (lf 1062944631225090188) (lf 134153036005436) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135254427353238) (lf 68727329366077) (lf 105564659515436))) (node (node (node (lf 1006739467) (lf 9298240000213807661152) (lf 1006739467) (lf 1006739467)) (lf 1126004373065187482) (lf 16443547813) (lf 3408207)) (node (node (lf 12282224791) (lf 129751902421006) (lf 12282224791) (lf 12282224791)) (lf 8486430125394151096454) (lf 139104396091597) (lf 13087637548)) (node (node (lf 31338833174565) (lf 134151828045866) (lf 31338833174565) (lf 31338833174565)) (lf 13893181585) (lf 1135043461982748884) (lf 1135023667417153620)) (node (lf 7852204083) (lf 16711885001) (lf 1139548161054703804) (lf 16107618416)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 105015777091735) (lf 8389369941) (lf 3375377)) (node (node (lf 1171471) (lf 101164197019656) (lf 1171471) (lf 1171471)) (lf 12953575583) (lf 108807751488355205353373736) (lf 3490145)) (node (node (lf 34636696870935) (lf 6789203541226405904404) (lf 34636696870935) (lf 34636696870935)) (lf 5302231115) (lf 140203907735783) (lf 16107462768)) (node (node (lf 1044936279962452104) (lf 1540156) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 64327135043605) (lf 113643491687329514818043960) (lf 7084306408210998558736))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (lf 991289) (lf 843877) (lf 3522847)) (node (node (lf 1224988445433233416) (lf 9002749775282748817420) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12953575613) (lf 7449976939) (lf 3408249)) (node (node (lf 15033958558) (lf 101166076067876) (lf 15033958558) (lf 15033958558)) (lf 13758931085) (lf 16175177961) (lf 900827138461597726)) (node (node (lf 103915460059301) (lf 9002857885863061717048) (lf 103915460059301) (lf 103915460059301)) (lf 974937) (lf 2056315) (lf 12215189544))) (node (node (node (lf 4899020805) (lf 8855211861385427648542) (lf 4899020805) (lf 4899020805)) (lf 12819341467) (lf 8929278100447367282850) (lf 3375433)) (node (node (lf 1220629) (lf 9002839847275296391180) (lf 1220629) (lf 1220629)) (lf 125908377247941) (lf 62129722466349) (lf 3408255)) (node (node (lf 8412490009117514285188) (lf 104464611000356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040714439) (lf 139104933028083) (lf 136352529563768)) (node (node (lf 4228210703) (lf 134156391448686) (lf 4228210703) (lf 4228210703)) (lf 8120901717) (lf 14020088513050675216444) (lf 116559775957036))) (node (node (node (lf 13624254603) (lf 8781289765007005958152) (lf 13624254603) (lf 13624254603)) (lf 1548349) (lf 16040927463) (lf 3539279)) (node (node (lf 3825377289) (lf 6789140490831622602772) (lf 3825377289) (lf 3825377289)) (lf 57729259986953) (lf 130307497500845) (lf 13087801408)) (node (node (lf 57728185999399) (lf 129753781469226) (lf 57728185999399) (lf 57728185999399)) (lf 15101173961) (lf 8523800679) (lf 1135043458626453624)) (node (lf 7852154917) (lf 1007691) (lf 1139544861982818492) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (lf 3825508373) (lf 2056413) (lf 1720444884563640382)) (node (node (lf 1155085) (lf 91268592222216) (lf 1155085) (lf 1155085)) (lf 12953559213) (lf 16040911015) (lf 3490133)) (node (node (lf 1261056277933637640) (lf 8707628896098669903892) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 12101532535098123517960) (lf 9298240007368015970476) (lf 13690830915)) (node (node (lf 57728185999369) (lf 134152364916786) (lf 57728185999369) (lf 57728185999369)) (lf 16174915729) (lf 17114783987) (lf 12214992912))) (node (node (node (lf 4630585349) (lf 136353133035596) (lf 4630585349) (lf 4630585349)) (lf 7010591510958326464662) (lf 14832804045) (lf 3375385)) (node (node (lf 87420906365063) (lf 129751499767816) (lf 87420906365063) (lf 87420906365063)) (lf 12819292319) (lf 136905372803301) (lf 3211625)) (node (node (lf 10551816850382935736334) (lf 8707691946493453205524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8634004080183119200394) (lf 1144046262788374734) (lf 16643981379)) (node (node (lf 1417261) (lf 129757942218856) (lf 1417261) (lf 1417261)) (lf 134704738771141) (lf 136905775456441) (lf 105563719991326))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 136902151184567) (lf 1876163) (lf 3522863)) (node (node (lf 79724190736521) (lf 97865930522636) (lf 79724190736521) (lf 79724190736521)) (lf 1614019) (lf 15906726059) (lf 3539321)) (node (node (lf 1351843) (lf 130852890460196) (lf 1351843) (lf 1351843)) (lf 130306960629901) (lf 16443662515) (lf 1135014319085289502)) (node (node (lf 130303739125901) (lf 127555697705016) (lf 130303739125901) (lf 130303739125901)) (lf 1540295949652901910) (lf 2072827) (lf 116559507521576))) (node (node (node (lf 110510650499207) (lf 8855364991469339918380) (lf 110510650499207) (lf 110510650499207)) (lf 12684976283) (lf 16443580645) (lf 3539273)) (node (node (lf 116558232961156) (lf 127552744914956) (lf 116558232961156) (lf 116558232961156)) (lf 8412634141899923931268) (lf 132507057873069) (lf 10939924496)) (node (node (lf 127005875298439) (lf 127554489745446) (lf 127005875298439) (lf 127005875298439)) (lf 1071970524325265550) (lf 136905641205973) (lf 1144021520621748288)) (node (lf 1466419) (lf 8120901705) (lf 139105067245757) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 112163608428616) (lf 1204359) (lf 1204359)) (lf 7852236837) (lf 2056347) (lf 140204511707326)) (node (node (lf 112709673787525) (lf 103363220307976) (lf 112709673787525) (lf 112709673787525)) (lf 138551351550124) (lf 1908841) (lf 3490135)) (node (node (lf 2080595979) (lf 104463537258516) (lf 2080595979) (lf 2080595979)) (lf 14564270277) (lf 69826572574827) (lf 14227767331)) (node (node (lf 101716168319113) (lf 129754720993336) (lf 101716168319113) (lf 101716168319113)) (lf 16175079569) (lf 16577781943) (lf 113259361976336))) (node (node (node (lf 10000343173) (lf 123159127523406) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651826838) (lf 1843297) (lf 3490073)) (node (node (lf 7600770206283894702214) (lf 6567707499954620760076) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1144019871287656606) (lf 136905372803241) (lf 3441009)) (node (node (lf 855771350710796430) (lf 103364025614356) (lf 855771350710796430) (lf 855771350710796430)) (lf 12249124504285601153036) (lf 62129856946281) (lf 16912449603)) (node (node (lf 33538124898317) (lf 134156391448686) (lf 33538124898317) (lf 33538124898317)) (lf 134704470204565) (lf 136904835801273) (lf 116558836432926))) (node (node (node (lf 11208351879) (lf 139654083887216) (lf 11208351879) (lf 11208351879)) (lf 1116998273120780456) (lf 1892547) (lf 3440961)) (node (node (lf 9731940489) (lf 127552744914956) (lf 9731940489) (lf 9731940489)) (lf 46734412161093) (lf 15772246187) (lf 3391869)) (node (node (lf 3020234789) (lf 9002812838871671652388) (lf 3020234789) (lf 3020234789)) (lf 1504245711217672206) (lf 2007157) (lf 900827139132686376)) (node (node (lf 130304812884109) (lf 127555966140476) (lf 130304812884109) (lf 130304812884109)) (lf 2023623) (lf 2056435) (lf 138549740404776))) (node (node (node (lf 900812293645844612) (lf 1135019268498227276) (lf 900812293645844612) (lf 900812293645844612)) (lf 16845889707) (lf 15906676933) (lf 3490125)) (node (node (lf 10671546515) (lf 1163278) (lf 10671546515) (lf 10671546515)) (lf 15503794375) (lf 139104396091621) (lf 10940039198)) (node (node (lf 8486322021408760414342) (lf 103365502009386) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13893214353) (lf 1135043461982863572) (lf 1135019269370642508)) (node (lf 1089971177395601554) (lf 14564368585) (lf 139104664395965) (lf 13825917006)))) (node (node (node (node (lf 1335435) (lf 131954818023496) (lf 1335435) (lf 1335435)) (lf 101717107957927) (lf 6510321741) (lf 3514795)) (node (node (lf 918828891648401546) (lf 1114120) (lf 918828891648401546) (lf 918828891648401546)) (lf 69823350956063) (lf 66527500509225) (lf 3408225)) (node (node (lf 1269907) (lf 130851816718356) (lf 1269907) (lf 1269907)) (lf 15638012041) (lf 8523735147) (lf 15033720928)) (node (node (lf 1044936279962468516) (lf 107764756545596) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1080987069697327248) (lf 13872496543863466164312) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 139651802185806) (lf 11074117765) (lf 11074117765)) (lf 532537) (lf 23623114840) (lf 3440927)) (node (node (lf 927828394254614662) (lf 90169349013516) (lf 927828394254614662) (lf 927828394254614662)) (lf 175926223028280) (lf 8855486620552901755048) (lf 3539313)) (node (node (lf 15101075601) (lf 91270471270436) (lf 15101075601) (lf 15101075601)) (lf 130305886871749) (lf 202317723697256) (lf 100066498166814)) (node (node (lf 59927477723173) (lf 101167015591986) (lf 59927477723173) (lf 59927477723173)) (lf 1098997070629994644) (lf 9187586568371679461560) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 819749700784979998) (lf 1122313) (lf 1122313)) (lf 136352328261800) (lf 1925283) (lf 3547567)) (node (node (lf 10403094675) (lf 6789203536828359393292) (lf 10403094675) (lf 10403094675)) (lf 117111747322053) (lf 62129722662989) (lf 3506557)) (node (node (lf 125905424130181) (lf 101166076067876) (lf 125905424130181) (lf 125905424130181)) (lf 13893198023) (lf 8121131093) (lf 123158390030432)) (node (node (lf 1062952877763674252) (lf 134153170223166) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1777753) (lf 68726792364093) (lf 109962706092076))) (node (node (node (lf 9597722763) (lf 6051162634893771505672) (lf 9597722763) (lf 9597722763)) (lf 1126004373065121946) (lf 15369543845) (lf 3440975)) (node (node (lf 12282159239) (lf 130851414065166) (lf 12282159239) (lf 12282159239)) (lf 1646665) (lf 139104396091565) (lf 1491107)) (node (node (lf 22542605918217) (lf 1392682) (lf 22542605918217) (lf 22542605918217)) (lf 16175079631) (lf 2023543) (lf 1135030264486920288)) (node (lf 4094058533) (lf 761931) (lf 1139548161054572732) (lf 16644489336)))) (node (node (node (node (lf 7158066364012550996100) (lf 113263388508236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802505339063) (lf 8389369933) (lf 3440913)) (node (node (lf 2080514063) (lf 103363220307976) (lf 2080514063) (lf 2080514063)) (lf 17114341567) (lf 136905372803303) (lf 3514795)) (node (node (lf 1288046537603203086) (lf 9002812830075578630164) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 13893214411) (lf 140203907735759) (lf 16107044931)) (node (node (lf 1400875) (lf 130854635290686) (lf 1400875) (lf 1400875)) (lf 12544308438262711230532) (lf 13872496543862660726840) (lf 7379562399781945344016))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 4362543145) (lf 106994141370981130044981282) (lf 3178789)) (node (node (lf 1224988445433233416) (lf 90169349013516) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12953575609) (lf 7449960491) (lf 3424633)) (node (node (lf 123158188507280) (lf 103365099356196) (lf 123158188507280) (lf 123158188507280)) (lf 15906611405) (lf 132507124990184) (lf 918841536971112478)) (node (node (lf 95119232770189) (lf 103366441533496) (lf 95119232770189) (lf 95119232770189)) (lf 729111) (lf 8523849851) (lf 105564391079976))) (node (node (node (lf 2751602697) (lf 9371864810638310735902) (lf 2751602697) (lf 2751602697)) (lf 16845889725) (lf 7047258181) (lf 3408201)) (node (node (lf 172051) (lf 101164465455116) (lf 172051) (lf 172051)) (lf 117111747289221) (lf 68726792429645) (lf 3441023)) (node (node (lf 1026913085091496068) (lf 129753378816036) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16040714383) (lf 136905641320661) (lf 138550680248444)) (node (lf 7449600043) (lf 729173) (lf 14020088513050138345532) (lf 123156845821996))) (node (node (node (lf 11476787339) (lf 81372987424776) (lf 11476787339) (lf 11476787339)) (lf 4362575917) (lf 16577798375) (lf 3375445)) (node (node (lf 1261038683465875464) (lf 6936714443421567451156) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 57729259970569) (lf 139104127393965) (lf 13423108168)) (node (node (lf 57727112241161) (lf 101167015591986) (lf 57727112241161) (lf 57727112241161)) (lf 16174915785) (lf 16712130803) (lf 1144052856904466556)) (node (lf 7852154901) (lf 614427) (lf 2089087) (lf 112163071557696))))))
set_option maxRecDepth 524288 in
private def p23290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124c2bc859e96671b043304b3188ba29842bf85b096432c840834b2f94b2167a54aca95077e0ef45754b2d855a16ea595c6730cb92ca6047801e85b30ec416b82d90a092c9e0768120964b155c5364b23871e04e2590c3c50b3d2c7e2608ad4963b12544d44b1b8ce61872349c6c10d5d14a61f885288c2b16042da400180021a4c30a450b8296142a58cc0ed02051a1e02f81068caf1a7c34346258cae189258bc0ff155e187a36dc41107aa0d6c0408051016119ce36d8672942715e458b41098296284a07fc109077e03fa58bc5130a6a181c58aca8d0d55298e2d8868114c52c4e0818b11955e193a587c2eb060928f61538a3c961b195415c46b18d661ac2585c583093e16c2584c42b0be52c1e5728856941716345058aa0960b0a9c57d8b03819a050a54cc295056d14a62b28a98830f259c0c38528960310ac2fc46478cae191a367c59b045308a43674a9f813e2a7c15a4aff94ee1932505c5cd055204545058afa95e30fac5784afd847a166a56fcadf0b352bee07a8af9822a04ba57bc49106090c7e18f841095eb158422e4af38b3608440814a5b87c627ac2ab8a5a959310642df8ac895e3040c522859a95df0a6c51e42298da21af2113c22707a608a2576c0ed14d92bae4f9812095d316345674ae7880e102413a4ae5855228f252aca55056d2b8e1af80b295c31b6415a4adf887a1af256ec23915b7155c2cd4ad98d7a166a53ac41513d6155c53a4ad7951a1aea345c6db0d160f1a56ac5870b161172569ca93056d195632b865495a31b8433cc6b30cf12b3e2e0860c959b01840834acb8aaa166a564c603151e10d2505ca0b04ed2b1e1f38ac58922167a561c29914f92b061058100957f0a245544abd80c2040255dc4e30b8a17ca55cc46b02b510ce1f08432953310a41da46338c96194c36d869f0c661a7454c8120956f144c29a4ab5886203b435081210c7b195c31e4ab3881e17da558c699155f1b043154aad8b0615fc22e4a5794ae0482555c6d10d9e177a331c66306092aa62e385f6954f192c32986db0d3e18cc34e812114a70fec21a46d994a61b62552c5cb0b921172551c03501c6005404c46818b92153231dc63b0d020ad2550c5cd0556184a16bc2d707612a7e3298a5f024501ce34f869c80e301c40018072953b10942fb4a63894e298a54dc09f02492a661df84348a3b123c11985b88a37146c28e845c952f15dc2dc4a95886a1a5436d86330db229a2314c2370c5129b61ef8a6c95271a74340c69f0ca518a61ef80ed01c2040c31386290db61b44319868102420fec1d14a87882a2a1a548c3f5095a16e2547c695151b1b6c36c4a8b8b8e2a2621584f50bf12a1e0708a6e950b1a544f54a838c062a0636c86db14ff192c1594a7d8a26181253dc2970dbb106452786dd0d9e0ef43688697086929e633d85dc94ef1b443674a7589360e8a539c6870d3e1b5c2ee4a71860e197e34086d10cbd1a0e360868294df0f641d1849b13d51b762df8a4f0c061b3c36886dc94db0e8c0818a6b8d021b443144a6993f20482533c5cd0b020a7c3064a6588fa182a33dc67b0d9d298e2c0849f08ba172c28d860a94c315742b1845c94bf1a7c31d4a5d8b0a16d252dc59b14b31a7434f86c494af0acc52ac63314a71b6c3254a518b021832527c5bf0bb929361f885b494970bac181415180560542524c42705ae0eca523c24107d6041a244c48b09120f5251ec5cd0b771634306424f8292093c11183d5091628f2127c14902d6093c2c185ba948b1b14317c69f0c5d290e23983af0ae918c60e78630945b120c516409b8bda11b42844097812e001404d4a4188e615b2026c0ad009a0f5251fc421076928f602a816c947701fc0d24631806a0264318828e947305342a381ee86730ce41a38410946f17b41474a3581b228ce01a80e294630fbc1ea430b861612da2ddc48b07a9132601e84c88b6716cc1e585ba945f046408b801e945b013c0b84a2b822e09d24f1c4710a0518c62f885e900f90ba6163834505d10d0e0a389e2866f0d0c19b84108c33041c2fec6190c6117d62fa84070bf928a616382e8944f01541ea4a2588fa12da0e4c147006e07240ac4a23809e05b2510c147007e11dc0af4a1f86c610421b2c2c900a20d9424282f4943b140450dc4c3098a104250cc0f7045d285e0a384750a8e058400381ee942b151c2b64a13898e0692508c2c7007e11dc1734a0f898e1412506c3cd045d1ae60a3803f08ee0572320c6b90c81282e03f850b899a0692283c5070886142a504c61d140f1b6c31940b588de17ca059c0b3001a02d2448c5470ae12226444888503b62242502c0830821280e15b8a018d7e1b0432744bb8d66198a25cc4bb088212e218ac3ed07a90c2e18a830b07a927fe266852493fb127429049fb84f2132e2e885cf08b9132616383af08e60ba224ec4cb0992104224dc697087b1b443404113893a10f424d40858226021233dc6d10d2d185e30b867a93f30f1430149f78b9a183a4fac5c70bf514a6442888d02fa224a293c5290896149a4f9c60313e318ec34f86e284e7133c208427184e6103c138411181de044409749ef88ce12ca4f6c4eb09f611724f5c3d9082a10d2436c23710d927a61f2843693cf105c218c3e5086101f603c807d0821279622b844313c700ec0b049e181b207ba4efc14502a1) (q (ReplayFast.packedGroup 6 0x16142da85b90a9e123c0708c330fae018453881010fb2189c1b58a070ce62f6c3ed4c3387be0df425887d90f76106c6194c438b821604528860b057e0af430a85b90bf2158c2ae847d18850c5e3ea88690fba04d43d181370f0a1f943e983170fc6315457787e698ab03b459ac5bf0af227ca18bc7e5083a0fcc12385850b6a16e42a7848f166a0c5c3eb4b3587be03b40308307059e1f641b58beb0fb50c5e3f2852d09620df43dd85070fb2017c26c8317114d21a63ef87d517f21f4c5748869166a3142629c289058531461448c4f85360b0a626c47d1549172e1e9812e8b93183430886150b72172c2e4847d08ce1172625c4cf010606925dac5791769312601b8160988f15e42cd4c4588da15c259ac7dd13d61a6434882330fa6091412387bb0fce2cd43f14c43898211725fcc7dd17f21f92620c5cd04e930fe3178106987b2a344a94c3b8486124c2d04c038142300c1a84c39896216e205ec0a1017930de050811e97f321a43ef8bf913d530d626c87d890d30f7c1f288689867017c5b9465b8cb6190a618c9a5073a246a617c46f05cd30ae305860d0a1a0a446158352985b0bd41ea4b9381422e72198c39f17260cc2615c67d0c7a048a603cc07023d30a6226856c984f11cc1714c25813e23ba191c3230691308e3628c2180e610d260fc5450ad9307603b809298370ff41974c198d222ccc2cb4be589b22f941964b4589de2d1260bc2eb16d12f6e1758bda982b028c1a74c138b8230462c0860a981f07ac2a64c0d895611722bac2eb0ae9302e23b8a28981319e434d4c0787860d3a602c51106a60d441e18c0387fe047a600ca8d0ce616fc288860107820d4a5ffc4c10a092ff6024819697f70b342a783b097f31a5c21e8b2097ef12bc2d94bf588fa1492538c2cf083629c41d04bf395be0e8a5f8c03905cd195e32b85d897672ecc3704bef81da02840808bed955e18da5f5c2eb01422fa431b4b7396e60e8a5f4cb3306092f9e0708b7316412f961fe85d8964310740708b2097c70f0c0834be188160d22309c58d055a184a5efc4b109560b9a5eec5c70be52efe2df8579177d2f6e0508b5a97b30aac5e94bd780da2f5600780e297a717343064bd18c1a182c148850d024a0d445e7c6790c712f360708a6c9797171c2084bc987ca29d60708a74978f16fc3004bc5847a040c5e1c3c50b352f065b38318977f14443004bbd806a024a5ddca6b01fd2ee61fe8600976f10043014bb5847a155c0708af0976719e41a84bb18b7e2ebe2bc860093e7027c14c89f30249197e00a80e2860f0c1c32f839e975b01fc2854bab878e18de31b867716b52ea61e18302974f15e43014ba58a32181a5d1c49d06c60c9a5d0c32b0a652e7e2bc8ac8973b0bac1a742e580660b925cdc46d0a052e6619084108d4b01dc04c40f781ee1a925cbca5f0249126e24d839e8bd317a42084b95859e0e841968b938cda1a125c8c09d06a12e3e1a98ad10c091a7620d82cf0d3a0e825c6c34d0a62185e30b86b495ef0bac57b40ef81de007a5c5c579171316fc3014b8789b214ca5c2c47305cd2e0e17583528aeb14541a9456f8aea11142b74ad987be154c20e83a314da10f41e28ad8970311844ef4b7f893a1492346c5c10c1d0006000868c96fb2c9c52f86e316f7144c3034b7988d20b9a5b9ca6b020128660b18a188b2f2dcc2cb4b7789b214c25b6c69116da2dc4166854f07712dd601f847702c1296652c843696e70f041804b71892216825b7c695086d2db6599869109220c041e0859e96d717043054b499692182a5b4c31d06992d9e1e785b896cb00f41734b6394d60e825b0c335082129be288834c92a716fc56146d188d20b8a365c2eb014a2d6a364c02f00660eca360c0f700960f5235fc2dd07611ace28a85328d5300ec1db46a581e2007a351c41514dd1a7e108895282a3118c0a842d3858a0b4a16ac2c505a91a3e34f868e8c471a7c31146658d3e199232cc6cb0cb119b6359866c8c431acc31043c78d820f1a322c6c10c891a4636086be88071b44201466b8da219aa324c6490d51196e324865a887f1b24351843e8d1b1a9421f44038d22100a1e3c68d078d1a3e34783c681b7151c06d821903dd0b5e1f7842705ad28b60a48a2c9477052c51d4a238292288a448c47511212d7e24389fe82c3051c0b0415f828e057a171c2c705c5056e0a3815a82bb051c0ae4159828e05620b7c14902dd05c60a4817082db05240b6416b829205aa0b4c14902d10c9e165832685cb0b1c17242e7858e0b9a17ac2c905e906960a581a483df05340f749e1829a278257dc2a715f529462e08a5095d30a8c57446818b0e1a025aec2ef07a92d6e08f8b5987fe0d3a5abc31d06592d560838b53956210c25a8c3e513d618643504b4f87ea12b42d84b4d95ae166a5a5c02d00d51b3e20c85bf0af21b3a532c58b14c92d262b485610a352d1e2e08b2c964b03845924b4589c62b525a1c2ed07a9254e105821312a52d0615380f504552c862ad83a28d270f0c18246618d261982337c6d70d3e19ba32bc6570dad1a7632f83008c5710c434e86990d3e1b04362862b1641198e35983c10cc52c861f5824300ca125c59046cf87c61b3a59fc2290bb92cf60838a450b3d1b3e36785dc9573051c55c430d861a01c259dc6d9056d2ce632582b4966f17142e1845c966b) (ReplayFast.packedGroup 6 0x11bc1744d15829a052c13c4c6780f6319a689c54d08b9344615b86d90c0d343e55382b69a1b120c0b5418d88d6064c0aec03102b905be0c6816e99df0c742df8cee82df120c024816e967b03b459e4d0b809e05a2684c04902d9341e241816c8c37337c302408b8c36022a54ac5bf152902ce05c80b29a0b02e404a44ed89da1172681c4cd090e14aa680c52d0a4d02de03f804f016d2566101820712b133fe0c2888c80df0fd403740298052277a67ec5190c0933ee10381f3127533e6260850099ef0fc4214856507610cc61ed833099eb119423685b099e70f8465a4cf187c210da60cc3e709223062677c51119be18041de83c1086a339e604834c99bf1b84371867900e60d341dd8434927f232c49f81b91331325e263847103821412622c1bf006e026258fc72109221c0248ec3f9082e20ac3abc579192d1d36567858714a20a243a685f519ce2c7c22385c10bf210a42b8474d923a10ac2148ce7163e002c22a8019088e0a24158874d01320c1c66f81a502ba06a23a6c91d0852339c58f842508260a24567857714a22ba427b82c3046604143a68756923b339c58f84550512294448e8c44996f0f8c65b843699db1ac434d4cb7996e1a6a675c429085628a2674c2f70965339e0a58289029a09c2672c46f08e617d2671c81709261f02670c7cb09221f02440c881030a22160bc8884963f2c7c670494f99c62672440c94f1101338e4a581b511a9338614482c3020a29445748252963f10a458f4c2387c6308a3aec019001602623accae70bf11d363a68759129a1d7266fc28919bb04141614cdb8c4a1a8248ec91d159d336623a815a99a711ec25a4cd1806e056258fc289159e0f2c2e0860f14a231142fc80b5163d24761e585c1085202d448e49b5931226540fa81f303e226cc48d83a5129502d62148569016a0ec248ec9b500322472597c1fd126926d621485c115aa15a466c85f2929f05fc49b494d87c6124c5978434923f25ac4c181ad127524761e58cd319ae2b540098cd091f7247448f894f041623ea48fc209040e247a48ec9b5123a084c4a64cd9879632741d8846f19af006c00e8ad499ab11c40ad4cd38012002c56a4cd181c6007c16383b2999f0f8c21a4ccd885213bc2b485f299970d44664c3f70869331e20b8434998b01ec04a4cc3872633061af853e997f05240a38198997b00ec1dc4cbb807600fc1d94cb9889e11542924b4988861492562c5f9169217da52cc3e314b22b1265bc6b10a6532d620c8434996705340a5827099630fac0814caf87fa0d32656c691158d32861f68421193e151c4f08ca09957151c654c46d0ad9329e1f68421193b0ec464e83b4994b27b42fc4ca3822a04ea650c56d08e60eca64fc3b50762036464ec03d01c5326e203840904ed32662df8c978b362b5c3004c95891205c2649c40d025d29261f78a48992313141934c8f806a00e41d94c8b892227625a4c5c1168a2d220e6c037039929d603b80b0820b322408283eb14ea322a646c4530ae1322e12287f095e710d434c8691155e2bca644c24b048a1fda643c55b0d45041608282450fe532162158c8389fe17e2640c31d06a131f61f58bc495e3153c5784a6d89ee17e2082c233048a092c3fb813518fa1fc43fd83dd0aae038463c857914da041420d87eb06fa1fb263ec233048a092c16082bf0fee04d463e87f90aaa1fc463c8a7381c229ca63fc5110c0d31f62128c4498f7045c0f74c45959e17042c385f7188a17e2079c54b03dd03be07980ee94df0c741758a6e98f303b43d24c778af21fea63ac2a50c192fbe27b85f495bf2b7c1cf4aed864e1042198c41b059e0cc2539c41d14d9284e1758bee8c8329cc1d1461b8c82186a0d4ca13035225bc0da88c2835306a40d588ca942724fc45b81af12711a2e0d481ad13311a2606a80f88bfb11342b8459d9336234c0d78974874b00ec17ec47502c10bee2488a1285f31054576410585f219fc344843d0d1617f435e810505fa167217cc3a505f6041431385fd0d161b1c17c42fb85f60bfc34586bb0b392fbe0308bee98e70fe421a4c7188360e8a240c48108fe0f5223dc46708f531be0d48976839b11c40e6816098db155c20d8bf287430b3c1d04b4d8452293a301c5550b7e2d343014c239846166a635c3eb0d222abc2cf83c5020531a600281a498cf071c0844c6583461172631c2470b0a2a42074c05f01fd0396074800701c931861238c4e98bf0a741614c5d81fe2abc34c843498b730241a94c598aa6166a5bec57905322df2621c1eb0ae52fe6002806c972b091c52e4b7387b62e5259ac42507e6310a4f1c037012511ee23285f4887f11ec21f4317898e278a183c7d5062e2fe409b81350f0a1e8c3f087dd01da0f7c183842507121f5c03085c705122afc544854f0fb2038420d8b72860f1e8c07687850fca0c1c3f187d315de2cd43f343078fca10741ef83f307061f643e982470b0a2a442da85b90fae153c2478061059e0c1a5fcc7d517f21f743ef87d315d21f9c62c87e314b715e411e8a5a98b31f4c62bc24718a11a1e1218686986701ec0d24bdb8596104257ec55515f92ed612282c285f30be42ce4a9b80c6030a538c6a10c4a030a434c29915350c5e3ea8869026a1e8c3ee80ed062e29c43f187d315d22ed43f34a7187be04d43d180ed026e1e141f987d3048e))) (q (ReplayFast.packedGroup 6 0x2946fa4e138cfa18f408f4e118ce6358a707c0a51901383622585029c171b140398dfa9c1323240d9896c9bff14540f24c59850a37fa320c41d0c812ad620c8ab496a710645a943dd87ba31625f2c41f17c934fe69f85da9c0f31cc5d34e059412030a6eccdd905650b7616e83b898d703746354df58a2a37d2701c07d064d380657287ec9bff136c2ed4dbd859e36f460b463b991e0252196c32d1b96176216dc2db0d92323c65d8040824318ec0904dfd834a09ea575c69514a62baa6fdc3e31969180e11c82970c0537e631982b4940328041594ce787fa0bac6734df78832308a6fac5350c2e0d4a6f9c211163137c61498d6a8d8f2c343634ad981c22b626b5c2810aaa08e4159864f0d222f0c6b583fb14ad2f0e1df8bc29bb3376452b4dd78602375a520c3b314820ed26f7c41f0bbe0ff41964dcf859a373a6ecc64f077e37626f6cae50ff137ae14982b6860312441f3869106020f045634de989b2210a6f1c51f1aad36f66de8de29bcf0b3c6f1459788360b3c24885969bcb0a046aa4de387ba106c1cf4de1940a10426efc8d5112e02ec4774ddd8b1e2d72342c0a1063a1a126abc58d055218422cbc3e70b2d1af618e82eb014a0d3a338c8810f75198e04486710cc51a166ab81248b2f0e7c342843d09761af42cb4a039406166a502c5cd140a09dc6edc4cf064d37663488bc297270c745c94dd78c9e0ae251fc3ed147d37561e08b6894ab03b452a4671818218943384dd38c3a030a6e8c61d0181373e06e8c0c9b9b0fb46478da69b7f0a646a74bfb966e36fa2d0c5791ab50c063488b330b422fec18045dd8bba1af259ec401023d198e04484dd065d18b659e86630c5918d626c85d888070c74050811f080618d26e5c2cd0a9e34ca6e4c2cd065929161f580610922041c52285988c83038432044b388ca12ca6e3c2991715353e5038a8d1a9d371633983549b87124429a4dc18b8229b26b1c0a51ac5049e0528127179e358a6dfc5f90bee15844f64dbd8cf21a126ddc0371af530a62208c28937b26f410689549b73111c22c856c9b6f121c0cd4d99888236626dac447089e12ca516c195145a0672697c44f059211541658d2e97e70f745f94c0b807e302a249c493135136ce67282e29b6329946694daf8076057a6d6c03b1b0936ae2c7858913d927ce07689f29b5305a40b580530911369e1f68a3f170a30326d2c4dd01122342178c2f11461368e0a3814b03a12b5e56b8ac69a7f34fc36a4d9f9b3e11bc20885d10a012de61888b789b43036413a4d9f88de13142804d9d88e2057a6cdc4c70a01366622585009b2f0f2c1e6822a9b2b110c229856c9b2702841a74d919b1232a26c7c04500d516ee15185ba9adf065c6b7819c9b1b16343084d8b8a8e35c26c4c44508a614026c3c31d0a32337c3034d8588e205826c1c1a104ed360627082850bb535fe14c86029afb05940cd4d7b88ea057a301c5790c0535e62e085f885db0bb45184c6d847a31b26bbc2c113952ff65fe819c89cf139c22e4a0d879628325fecbfd00d935d604f80c09ae70a7c1614bc587c610d434c8691155e2f1224dc2cf093610d26b8c4750ad928162e68a0504ed359e11e8d669adf01240b84c8d8886323216cc3ef05b12d4e5a98b189adb10040914d6b85020acc52b864d0802177653b82810aaa177259dc29516762e2a6b4c5151ac6185c2994d6798da0f145924d658af2144c688c2951a212e1e28a8d630c2e2e1a6b1c5151901358657f82b49abf000c00280ac94ab027c1498a550249355e5e7834e9aa303b42bc82971aae281c5468d509abb09fc15c4d5b852e295c2008a8298370fe460d4d578482192c6ab82b2964b106c5924d598b1e0bcc18a4d5784820fac35d86270b3608446584d558aaa354e26c85da9aa30a5c6a7cba708022c9a6a6c3eb0482167a59ec3eb16791a2e4a2868b12e5338e16483d499c31374299449799c6125c6704d4b935214f44d649c9938a272419588de92eb25244d581ad12e9234e469839d1159266e66a815b08ea17ca486c99713360e744864adb87ba2b6a6a4c7110e2a007a26bc6f90dee007a168c4d705a20cb22ccc599077a16826a3c6070e732b4464047378e6e1ce400f47458e8a1d1c00f4adf87ce106c167855715bd35162c6858703dd31b61f580e118d90e8620d83a0993315e464c4a738ab629ca5f3c3df17cd1a1e1f5868698770fac61d469d87b61a725b8c3e116e12a7e1498a9e9a4f092c6934cff830633fa4acc20b12b1311603d8c448c2b0fcc30a4b2187be2c820a8c14502a130361f68c0c9a87144465786049a8310cc34d8d3f8d6214da69ec58b0b0e2a9428d860e9a770bac1a64ba3882202045d14d39822a171c21584109a6f01840614d35863a2e723bac5570aaa1dd2320c55b0c8134ce1f6842107610cc637487150e121c0404483309a6323ec49481f1120134be29183669a5b103c2fc4d2b882e308a694c3c50241349e257819a84db09b42084d2583e2348e4b681ad131d34862e385f88cdb19b434d48819102224c4a1817712cd347e1f883b29a3b03d41174cb1848232c2330cb0f0cc214da67cccf90a02130c3054657883a195c1d14c0d88420eca2f1c4a3181917261f985810b91176e2ed83f90bc5346e26d8532974b18f43728ba49a330fe42008ab49a2f2a3467e42e98072) (q (ReplayFast.packedGroup 6 0xb4e22f82d29d9b04542e682ab04ed3b2e2bc86069d6f144c6f5ceb71bd53836232850097e7155c11e8bf29c0710a455f4c7d8aaa31f26fac14d029609ea3bac0a31be91dce3ba8772810302040584db19c06104256dc1b312711df62208e0c8ee71dcc2ad877c86b312741ac8326952f15e456d48678a26146443349bd891e08cc54b49238b8236c234fc9230d3e26f23a6c29f0e993b2600f8a2f1b05093e1278da8976714640518bb30c01164e1f38b33155e2c3c2c98acc9bab19cc5468dd49d8f091c2c2822a9d8b01cc2184ec385322baa53ec5bf14f9186e28c831d0c353b061558a50973f0f8c5cf4ebf852a106475ec3e51cf310d435086551cf13aee1e083549d730a5c6b54eb79cca192a75acb9908b935961208d6480ab01540b64eb38b022f625dbc5810c1527e611a82b88c67192c4fc8633151a0ef45db497b8a26399223fc5f70b6616d423f8b3692b727444ad81ad12f52a4e11b83e515260aca758c4251d5f13dc756c5c7051617e259cc2971cca2ce2755c4210d92369a754c4650b653a9e2c08610896b12e423380db0a8e12d424083ef0ae13a960d38504849f08841274ea3801a00140354dd1881e04ba566c3e915992eee0508c031ba126e65dd83a0936f03845dd8b2083f307e410381fb136d07e649581f1124105de0bb896883ef26e40fb890303f225420fbc20d03ee24824dcc95b125e07ec4dc4ea187ea0fcc1cc4e9f88ce168c2b64e9d801e00540584e97800a3a5a74dc5111d1d3a6620a841710413a5e03f8d9c9bef15546fb4e958112279c66dccdb01813a4e155811517a627dc1e98bad025d3a1e0188de188d6057a2f4c5f10bd133364d4859513652bd62148ccd15ea17ca0dac1b51d0d1a4e15581150b9a37822e5cba30b950c161df869281f70fa41e180fb06090b6e1f782da9d230f8c21b4e8f8ce62a341a84e8d87d609042cd4e2581ba3892745ca8d0ce614646eacdd50c013a26285800d02d924fe2b98d1f0ad923f647e81ff12a906d674488d1036a24fa744c1b70372232a743c945116e06ec49f4c2d891230b2742c5c115390eee35586b50ce601cc218843707ee0eec1a64e83885217042f949cb926a272c103896281af035c0714bb9852a2dea1a8c35306a20f045dc4e6d83d2085c00f81530331344628c8d109cd7300c34a8e6b1cd91826092812307860f141ff840106aa2b443044a5396b2332c34a8a528c17173430542d385fe0b4a740c1c11b09248e4918929041e23f273fc4290aca2afa73ec50d1b7939ee14082971cf308dc1594e77895212845524a53824a048c1df8a52980719cc5038c02999718e4665867907760d4a736c431086e0fdc7364bcf96b21a545e740178022005c05646bf8ace0fc435f4e7585122a2a607c589181d0e861ed83a0923b0f8c48e4e73894216c2268c3c10c110c8619084d09ce3159416b4e6387e2398a737c5470ae5399e34a8d6d853235b2731c565172937ce20c83e50d322abc34b8a770bb2177c72c8df296cf0f245b34e398532144c7334d93852e14447324d6d940e35b47314bcf814238e421b83fb07ee0eec0918bcf1b2539b61df8e129adb027c6b64e6b87f610c2709c0a11c260d4254fc401153d38e62188b590d2933260528e3896b702841f0843305d61a54664867316b539a651c82749ccf1a54732ca07151a34a63028607080234a2639c4750ae527e614b864b0ca62a9c546807318e627e26a0c4951a8136760eb8d9d03a1398e5468a07053227e44344e618b0616e272fc6950861320e2e38c82956311ac1a141019562040272ec46d0ae50b7617e82dd02c1396e16582c7069139662ec82050bbd395e2df85de95832b040834e55853239526a1c6070782350a724c0a51c9139562df8cfd172e1b8c1df807319692e5e67e86e3014a2e5a729c5bf0c09148e24e85229ca30a642898d190c0a1b8c593c07314be10c41fd8b2696a70f945a94e4f853233f25acc673140e0284092812307862d62726c0ed0249392e1f28cb49b93134c6e44a93952610da703c3e31c0d2bae68c80ed07c615e46a78aea9c930a4c0924e4789be0002722c0ed0d9d390e1208b6c9c8308e46f54e3f835e25da579caf30dc538f620c8a4e98d713fc2fd4c0581da32c233dc67b0bbd2b2e11c8aca95e701cc21b46cf847a15e41f184190aaa2bcc36742df85be0eca5f2c0a118092bc652482d701ba2bc25b6c3e3092210dc34c8c6b16d91a9e1668be48cb319643534c038142300a4a6c2431299300e60183c306a538ee04f8d36999318e450386790d2a33241a74e398c16183428682911996048c1fd83ff086a30241a84c07882e10d434a8a070ce60c740508c06999718e450386790d2a332a71bc3fd1a750be607082f8964b03b411e8b249c6b12446a04e3385e60f526c3c4171b0d384670886949c6314444004a898b822a22274c4e9034938be004801b01c501f603e809894df17046668d3c878f29bc17583c70ced0ed61da83b907de284269ecd3d0c1928a62378a2893df299425989ef0be5381e35d8e070d8938b61758cf11c571a543398b68984330843294e2980760562713c3e30c96194c703ca8d00e6381a712c54f147d388e2b08c0e9c4303844204e1f99ca28a270ecae50fd5386e3f58ae51039386614c81229aab29dc6aa4e1788de11b41d84e1585d6) (ReplayFast.packedGroup 6 0x1c3420b84ad1c2210c2256c01d0016004c00c873708aa113c3a1870d0e7e12b439d85251aae1d2467785110e8227ac34a867316d112b63a1870d048e0a6c533874919de314c3a3411d817a2c7c394870d023a12b437a8bb70a321d2237ac70d0e522c7c05e811d176e0e3439e83e10dea331c34a86730d791bd66658770895b1bd43a283e11c5a332c2564745871a2edc39ecccb0ed51bd61c686f4823b0e34386850d023a1bd639f8e2d0e7904761c6811d0ed20f843868455089e12b42ff852a895b1dc42c085cd19910476386850d071a38b438040bd963e1ca438686e90e8a3a2c05e80a3023a143438684ad0b022f4c1488a530e7e1d1c6408c091c9512b6286870d1cd61cfc3a387490b7e12b208ec11d0e8e2edc665877e823b1bd408e8bb70e91047620c8bb70ee21dbc5e7876318c61dac1f08b5b023a301a3b7c76705262f3a37acccb0b7e1cfc28c84ad882e0c7466f8dd50c021a5476e40bd9d161ba4217870d058e0b241c983f5095a0c6402b86f10ba63d5438489eb0d2a1a8460186250a1a02f4044876f0de93a2e21783968e8b1ca475987350e523a2c58f82c719ee3a64374870d08621a543a28ed89d171ca458f8e8b1ec61d82745c70d1d663d8c3aa8763083210c474586949997029428c829919961822677c41719dd2da65b483c11b0d2c7e3948f5b00263da400c8b1f1eb13dc67a68f589ed33d6c7b3c42f027538660528e189eb73da42178f671eb61c3439a84310d2a3dbe28c82991cc93db624a8b0e9ecf3d9c3784f6b884e347a7b4c44f08aa173460883870a493d9e005801d0032004c0668afb09ad3d960668afa9ec700640098b1f81622bea4bec00b00260df46da8701163e0e144be86e89ec3029447b4f5f87de1dde21482c70016007407183b28ce306a4338476f89ee14fa30dc7770ede186c3bf497d80da0184452495f92be23a40d5897c982b0c741758c149ebb30341d28d3292ab028c061474f80c2017c3a748fd8ce62e0a24dc3d9093523ee4aa88fb03ea07f447e47458a321c323a0c2c70016007400c80130e8233dc3a24f5b8e3210647ad440381da100a7adc4151ea93d66005801d0032004c26b4f5780be227a7aac2c70016007400c80131a9233dc3984f5380c20d3a7a8c42517b5338e2c28ce297b7171c5ed4f2187be0a043204d3195ca2f647904bdb822a2f6a4aac8fb1a6207cc0fd895499c70fcc6714e8783263a1a7a6c5851e993d3e163800b003a038c6064f4d81ea338a696c4091a591d662e387589e9708f45e64f4988520ec25f5c0ed17d53d1e14482870a0d139e27984e69e8b0fcc2d84b2b88ea39ba525c18f1af50d3e17582cf063a292c595834e9e8701cc7254f41996a0ef45c44f3f895e14fa79ec0a90a4d316e21982eb18b53cee05487da9e6f1b8433c8c169ddb171c7764ed7817204e2731c5c70aca17da433c7d310ce32be57287e693df17044f746c18d821b240354baf85d614446578bae897701842488ac70d861b1425d862f060926e603089b89c4b05d44c64d4f93e23b5a433cd4f0bfe38941bc838f10ce149c4d84e259e6e3cba121c2431139353e3f287d5060e3c5473182990fc615e46a786bb0c4e08f41f58b191c4a166a79bcf371e7304d43ea4f37854e3cd614a89a09e670fcc765c585095e09242dc4ad78af2090456b8eca85f70a5417d4f318b1207ac1154a859dea2a1230bc2eb0a2a370c30b8b689a8714446a14f2f856204e2796c09d15f53c9e14b8f269e5713642df8e571e5314446ea86cc9e4f14441a880a10c113c9657086049a2315e468849b9846e26e26c6c23701c22c6255ec3e915792fb61568d8c959b028417580ed17da2b32616ccbb05f92fae1f4806117d5289e5138c2c9e47007400580e31b4d09ce139827a9e27160c24f85b897af10a467b85650a5216cc52682c708d200f471785830afe035c22e8b371e250b4e0178bd6804f009c1694f218026007407c8ce29e3f0fc42dc435380c20bac05180c316360d4a626c5811d4e3134306436586ca04ba78ec5af11013c6e5a184b6937303844dc4f1994360b6278bccd519b217d278ac1350f45374e0508c031ba52b1621485c115893c4e50d85f29e17069c7854f1185ae0392787c1a716e93c362138cbc9e1711ac6244f0980620562783c00d01253c160198c2e879f0f3c2d84f038afe07ba780c5ed1b2a142277fc7970112209a32cc5550f31044e32c81129dfb114c2844efb86860bf42b9893f074e32ea77cc1a7012d18b607683eb04821244030862d15993bde12082b6860b0c1456646b98d720eda77ac2971cc90d4631e86e50c7219e4050851106a12b0e4f88ac297830fd45e04c3987ea16141248c388cb7196c0a84deb852e37aa775ceeb074132f601f8cbc9de70a345364ef181de0f525c7c519171d3aee1fe8eba94c716045314eef9c4e0ada776c4290a52159467b85f3007a0cdc6174eeb8cfe19cc60b4ee98b022f4a337c66f0bbd3b9e08a84109dcb16c42da85e304993b8e2df89f2996309045e18cb096232c4407f4ee1846e03fa68bc2b31a2e192a745c5bf1d153b7e21484109dbb0ef421a4edb885613fc7564ed981463a3a76bc09f1c31361e14a8d869dab018406246238c46194a769c3bf19693b4623485b08c37105c30d4ecf86be149a6d7c4751b5d117e0a68149044d)))) (q (q (ReplayFast.packedGroup 6 0x3ce13880f304ed2da62e3842b18d52d960518b8e96b7173469e4b3f86021b4a3abc3f90ead0f7620e85bf048215e42a98b3f07b92cbe54680731e812c7e14a8ae117152bf60d28c4b023210424a4cba3025d24ee57e893b130e07c44a4493b841207d449d4afd932624f40fe897e893b12745564ad18496178c2d94a7d9a662d9451f4a7587d22ccc5578be3060522c615588b093bf01fc058418588c206144ef454d8aba15324b1c4ff12c529b60a5826b1a250c7e213831e8cdf1304706434388e2072c1a1432f87fe1004337832e94bf30740018a7494a7000c5ea4a4b82ca08ba32fc0050cbd28ee244823088d30fc42344a29859202bc3b789010a3e0d9a234c4690ace16c2509c0e1190d27566bb89d48c830f7c3204a0581c2200a494c23d01c2155c494446988d2119c1d849999ac2177a4bec58107e6185423385b892e7081410186a292df17b45cd42e586260b924b3c031031e01aa4b2c0cb1b1d258e0198a2892b30bdc03848d189821492465c8d112b2230c0d888ca92b306ec0d9896e91a323444b981af1331250e704898e925b28446d783b08caf0f7c32b46dd85021b72480c013003202b247fce6713d50d861b084108d3f0adc36c860484df1a7c100895911fe082449642018d3e25641008205120109b6137826c91a7234c466467b886e106433d48b3919224f40d5896c9163045462048af852e3ada453c2e3184e3b42449c061114d18ce14b863280ef01dc74b487d87d2284a3b1c3ed1d55126e215876288c7105c24d402b88c600aa18bc1c1062d1dfe2c08f448e9f150c74f45cf8b9e1d3a3bdcd2f015d1de61bc80ae8ee300c452540838106376a35fc4270d7d1dbe1bd80ae8edb0dac057476b86da02ba3b4ca23089628ea3b3c40514091d960518b8685bb109c16e47638512320a3b0c3eb15f91d560518d688ea3106c5b9474f8b12388a39ec42514d91c562108dcc85ab00ec071402b80560b52386c60115a22e0a376c441089a160c2518f1f0ae51b2e2e78c0e8d73336435c459384c6127216fc1fb03fe258a0c3c42705bd05f661889b282f705ec0c3896502f705ec446817f131905ee0be817b1125060e0c18593127a05f44a14183926e25940c189668b2705e47124521898e026a26bcb2f12050cc61e28592824722c445981f5115d047614a8a7c817b0a645cb40af824602f416387310ea21c64057854f0aa634cc38a40af815e1c3405e811d06621d4438c80a50e121c0417580ed0c6e1a0c6f38f230e2902be3a8871906621c240918731023a046c38684550032111c00983890e4214041c584d9015e1ba405088f48663047408d83310276048c1988719017a047438684d707021c0226bc7311bf61a543398a0701da1b2a198c0bd070616444be4123823a1c3409183310dfa1d3438c8ccb0e690cc6290838f0ba61484758886707120e0c2e3842502461bf41448abf0bf23d3c2a784d30661048e290811d0e1a1bb41c483830e121c04091838f0dd1048e39e810b0016007400c801301422e4c33e863d09ae048c57282970e691bb608e811b056204f2290c6ed0e42115422785210eaa1d443a7811d017a1c343b085110e691d863b0877902361d4c2c88db519161daa3b0c579052e31fc3718a5f014a18223aac74f0df91d4e1c581388ea31d4437687348ea30474665870c8e9f1154227874d0a421c8439a870d0a22047408d801900263d8406680ae823b1d3c08e87188e9f1bc400c80131eb22bec09980b08deb19dc36f8bae823b1bc408e81310de91d266dc874781c60ee23a2c2c7001600740718db9076d1bd67b186f8823b1bc437687350dea1d0405e870d023a1a546fd8730823b2a343a18f65023a1d823a1c42f02851d062148bda8e770a545cf46f58dda02f42c8870d0016115422c801d0032113c22380130dea15ac39a87310e76352239fc519052a181a39dc5530a5614644ee46f58dfa0b2c69c86ed0e6a1c2405e85791b0e1c32376cae50df1047628c8bb0817b04743788729017a0fcc37686f50e761d9c2c08d308e771bd43948a670e691bae3a786ea8deb1bd437686fc8deb02f47a78715017a04dc38686e907be028437a87090e76144439083891ea61c0239dc70d063a03b405e8e131806042c33f873d16421cc237ac6e90026047400c80af0bfe02f4386800b08aa113c1c1837d0a421c84380806d0a22018443e46ed8e761ca405e86f90e1a1bb429686f50e691bb6572877b07123ccc3b58751047e2b341c786ec8e7702f408e873b0e420e3c797473b8e1a0a5c05e87290df2338c075873b1c911cf6165842517951cee31c863d0cf21b946a146f58e52115422785810a4a182a08ec11d0e761bd415881428e7712b439446f58e5202f409a83f31e9a1d4a256c3f31ee1047609980bd8e321ca405e811d095a3d947598762895b1ca458f80bd023a12b438684170a32186c6c386f5013a1cde7478e5e8deb2bec09887528c37105c1de83c11c5610d2256c4ad1d661dc2256c70d095a1db41c687690c3604c43b2461b99e21a543398a8d0a320a5471b8cfc895b1c3409887650a2217fc14a84ad08621d5434a8afb013a3a3a256c42f08260fe420c8bdb0c35047658f8729023a12b437a870d199632e43b88d570ea91bd63948b1f023a1bd439b8cb91aae1fd239bc70d095a1bd4665877a8deb) (q (ReplayFast.packedGroup 6 0x138c43488130c720dc433c8d631059177e3d780ed107e19ec49387910bbe210443486390c7a19e43728dc7107a253463187f0929b1e4410081951042204c5c983771059249e1c782008cf70654410883b04de1e443d7883f09b22dcc42085df95de1fc2271c0ed1c7618743f88a0715de21a4420426f826e0802108c58119ea33e2100c21104020a2463087f084231fc410085c70512084414e811504ee1d34420883d0af206544108839082e2bec03f80e5047a308c2a7826f0bea13dc27181a484df065441084170e9a21042bc823d1846153c144883b129a1f1c082826f192e17d2108c2010e9a0842100c8390402177c3f883e5032a2bec0988c6f0f222dec35086251521177e3f8883907ca0654637869714ee20fc410841705362b9442085bf162a091c161827d050e177c27087dc84232104677883884031fc459281151072065441083e51076331c34b8a77107e13642168417026203945bd8a67048e161442085bf0bb219ec72c854f04fa084410089271d42315c50e4b7b8d321a4441f8d0d10792c963f887af1072065441083e51076331c34a8a8d107e2c54533895310812c563d7883915ca2c9442040e9847603a255bc1e30a6525f655b8b15176113a636f86910ec106560ca8383065213a4691883b032a04dc3c8897d06fa1d34420881306d6018441689bd8a22374a4bec195026e1e4419484e912fa348c41d883f107a299c1f9837d06d62104409882d0b7e14440508beb159a26f4386497d8fe2065409b8791065213a457788411a46315441f45c988fa16e225bcd4f16f5065619484e9107100461f985c90b0225f40088451029200240a385b9096e01b40ca4d23907204d43d74d218c1a288c6e84a8f951e392a689ce271ded0a8e1518ee899c706b44d64b6985162da262bc46b08ea16da574c94f18ce1a2a553c367015d13d67a186d689d320843f884e910062a9c41e8ae904820f946b282951076389c7038b9f0566311c41f827d0a9e10ac27a89f4954f13a44018aa7107e315c1408ebf1d66210262bcaa7107e1ebc6718ae8954f13a42178ae5160a210440183e50f5e03b414b8aa7100608dc159827f1db61f72274c3e518ae20f4274883f196a1a643488d0d95d233ee2bc876095d32b9442044e998ae20f414d83e508562ba42e38289108233ec08a8afb04ee01fc11e89e90d321a44623854f13ea2da42744cfb98ae2ba44208cef964a1eba62bcc5719de2bec098879107ca20fc5338841196a1a843128695013a2a4441d8d371802204c1b4882c952302741238585152234dc4094cef94ce210462b883f0f5e338e1f28cb50d2a2a3472a8953105a0db441d4cdf8a323a3a594c5bf171218040f08968811b0234594433d867a0762656c2871d2525ee14c897a98430fe46104ac18b9a15622e5ccad0de9156608a82ab17b2172c4fb45518a262ce225ec0ed052e16fc73d85510ab208dc325864d0c9e2a0c52b8a071dea29dc55783bd0afa04340878e4d1cae2b0458c84bd0086008c0004cdb83b2074470b8d9a84db020c1364ccd87ce0f1a334c2eb0b7e19a25c7c2230442289a334c299014a2e3a196c5110b7e107c26c831d1baa19a4366832c99970fa40328f6c999309a4133892d8106104232dccbb125a35ec1da40c580c208dc58b80c4810301442088361010100ae32d802a8a9707bc2a58ee6997300dc6f04c8b94c217d2637ce990869317612c81f882df05bc0c1490b9216264c5a7c1ff12fd262e1f28c5c90db08f4436407d991e01f2277c4ef09ea33dc556803d169e30ba4adcd8505fa17d204cc003001a02624a2c0d30339243e6668994919f171c13c4181933a38fc46a41759a1a25dc4b481db134105be4a5818102de26540ba89689193252c0c0c89703022652345c99d18de252a338c95b0ce225140d889388ce3256c0db868a85f30be409b8670879f262c46481bb131d0be617c8131079d230612585b2879f1e943a687fb19960dec3f743c987920f3a3acc23303f119c63f982f985f231422e1c4290b8615842fb42f98eb20a2415f8245118213dc17c8271042e0344069853d0ce10be617c84290b8e230427184f715f9230617c842910f30a2469042f998ae21e43ac813105122ba4072838705f2233c2a7826f057e2304592829901c2243a467c8530aae210217ccae905f208cc62842f9919e230417c8b259d8620f2467c7b910a620ac592884091831ed43dc8a5b0f5d21e662882471cea04c409b87b1108a208c59288388eb3322c27b82890bea32e43ac417f90f223040bf88ce8eb30a6c3ac4cb998a23ab41238429112114ae29d8db70a55322e1448f17190f09146284c83802a001c04c493d9a4624f263fc14f127931ae018818d05fa16ca607c42916ea30b47a44adb921224640fa890a915b22b40d9891492bf336455c85b2918730b41d848b7981e252a0dcc95f116e06e456d48b7916e06b44614c53829e252a620c54f172907e60fc893d19f623e2618c015000e024a607c97703562352603c9ad037223525f1c02f01c5272e4e58be30412082c4814be39256084c4ab4bdb88ea31225eac1ad12291d4618e8750979f10841f686c900da0df41b88313181a2bb632f80d715d92ebe10b827094e329c44f44ba399b627a25cdc0451d4602c25cbc11504ed2e2e1b8852696e735b428986ab0a65) (ReplayFast.packedGroup 6 0x90475a4cb18aae32c275ac49100c20c12658c0e119612d362bc8b4d0ffd2b2e14b823701c230b42008b128bbb16fc2bc85dd15950f761ee87ae969b15543b0841f16993aae20f88209d533ae43c045a1848221543db80ed0b4134366b6864b1a193a8e429851910653a8603288188447110475042218442088a750c44b0a113a7e1f8855f0b613a762638e9c97f300345fc435b86b6020a74ec5c715f93a5e257824b032d3a2e2468a60968b2d145b54e8988da3aa25f4c4fb17d13a0e2a18d7099a7120c6694e7b890e3a22736c5ad0be9397e0018f0693c7069c0d2453b8a76397a0dfc03718620b72089c07b037e278a013c2ff0226009a733c2f70731397e23e8d8e9c9300c46bd4e3f80963bc271dc15b02b2110c6344be1880e2f82026cef100992fd62668bf49c6f0fb432d4e3380c22072718c55f14990b9e077812e830b0bdc173408b904a144c4154025804a022c0c2404f809e277a111c22307a92fc62378bf09c5715e43634e278f0601843e04e258f2a018440b435786ae0f52711c3df1b1912f625e8a4f15fe39ea6c7c35f13fd00b60168d8e9c2338c44064e0d81462002704c4251af130d62898c3496b32d6453f4e078f561ea416787ae9bf31ecc3da84910f5131c607083df18e137a64258511106530d64278515106d2f5620f899890eb107c72b48738a261e6a438c8650fc22094270884c90cb219443384dd1051219626d8c3484df219443a826f10e521ae4238de910452196438886b09b22192229c44508a6140a47cc8f917aa241255ec06107d22ccc5578abc9b43038c06b8da0941f069c6c383ed08420e141c780d1141d21c626d84e110e137d62138c8e9b9f09844da4d838b7e190261bc3f301ea04cc36d4a0f834e283a5f2c4451df92e9614c8ba51c31283e0da81a91c2e283a5e3c4e111d103c664f8c9d01e23b1a57aca2f003e132c6c1422b84ba098c11548618a2232021a8c3510a2230dc5f283c50cf21b845e3479f8b0a159457a479d90c21e74032879e90c3018402f8860948b12ec1e28a449753132c6e74abd97522af26f3c287189d378606a8c9c8b1316240f58b409a8f14640518d469497163c52542dd85aa0b726edccab03f1375623783b683f726240fd894a9a9f0a2c27b89f4974f353c5d34dd385163ab465989ec8db32ee436c8d0c8d8f1b1c2cd4dd197720a545404dcf98ca09da6e6c491138d29d66e78a7491cb0a5447242d385a61d8a6e5c3ed0842323c04a865f0e29371620f8f2a8ecf10343b34b258b8e2c9265fc0c918391ae671486b8965b17345964185804a0612290c1c50a41200e0ca8802896b32fc73644058b5612d21acc40506b136e623a8efa9b6f11b47804bf381c22fca6dac42107da07640e9807b0c7528ee55d858f147534461208d109b0f2dd47ae4ae181462b826bbc5191e6e1cfa6bac383158135a611b82b895c3146414a8d0d15c23c9432583c107fa37126b1c58f1c651cde28c87369ac314644fe4a6f822a17341558df50e8229ba553c2c905962a9a5dbc1f113112de62b489f48a371604253855f0a352c2e6e58d528a37146c5db4af5947e34cc01e83f30b6204e41c28b789577132c139845c89df33dc2b282c707e22c2c2148abb0a5213bc2e38af48a9b33dc16385290aca10a41f8858114a2304c2e08e8308d216c42fb84c114ca09642a68e2f08b9129e1f88567094e16c263dccbb02bd30b60768120971b147c5db4aab84e231ec13b4321884e0c842768c2c8d5b14c45c686ad07fa2aaa6a1c2931bf12a6e74e811085eb0ddc1c485a3093e0bd418a46239536188c15c4d3d852a228236dc1150b0a1b6a698c4890d7e109c604c4cb1d692e662c18aad09962e624fecc091901127624e89fd1a5f12141ea4d2d852a34b2589ca8305660f141de8b129a5b146479b8cfc8c37146430d8d869a2f08dc14a8d16943b385c50e4d238a52159421481150b8e0f6c2fb85f30516286c27782d89813302421846a996ea1aa21edc1151dd90d3e1ed834e953308fc02f8b1115312ace2048ab29a43096c130822a9a3b160c2bf84e69a1b0a5415a4ae195c21cfa302c2950a32181439f46db8db62bea302cebb0c0933e62888e8f0c3901561ea848900a933d632682b8962f2c5c69b4cef852a24c2662c513052a16fc7924c6f8a260a547924bef85162fba276c4fd09d9318606881d88d3b0bac34e4c5797062c6e58d8d3698572f646158bb0987b2fb407a82ad0b1a2dec2438d209857162c4ff4c23822207ba5bdc58d055a3472550cb7b15412fa65b584eb15a92ec615589f696ff2f645bdc2ab07a62be2596c2ab022a09ea592cd2d1a292c560e98dbb03ad28a61658a2894f329e465a4af799ea10942b185f2952311345484aa5954a3042548c4530a490f0e18e80a518560f0c5e8499989b22662504c5d31d62219a39cc5190e722ec24a6c51501462e0a25bc299096d249e60186ba8ab304542e3842505562b3c2ac89f70b160dac5bf47dd8dea2ccc207c3eb00c22bda1b2c2ad01ea16341be843b165a2fb4207836507a9186666580650c32199a33dc3c117d1177e14382c289c733140e9426f89ba1f92100cc3d0d99065610081350402065441087af01da177c13782f90f221d3475888410fba02244348a091ae909be10085df0f5e03b40ca8821107609bc3c8874d1082))) (q (ReplayFast.packedGroup 6 0x3a6c670809d0f562bec3f64331818a004413e8331104e214c6e28850866308e415c864b151a0cc46a98bbf10550cc642a87f919621682062c0b9002209f430683310ba60a2c4338333104e3bfc030823713723b54062883d14ea187a199c239057219443108637066619a612889948c6f20ac0448ed4866708e41f385c705ee38ac199854f07da02d453e433384820ae43278651180a188457d809d1a6d0cc6008860d04fa0cc4570885286630cc457087fa86630bdc1998df115c220ac3dc8e3315f6027469a86770d220cc43b0460d84fa1834570881c8c1b0e24570884e8b9730b4426451d84720a5c5008a9680230e14008441d90a60ffe57287f687bb0f7440187af10821c3c38983fe87bb10742a985cb0f4e0f743dc449d847a26da07dc06107d2090433d404b959a14745f5401181f6012c15e82c107060df41b580af00221274144813506d60df43c0879b0f161e3c3348798893b03ec1f9804b057a0b041c1837d06d602bc0088289026a09f424e860d0fea1fbc03087fb137a1e92306c27d093a2e542c2854f0b72123c30682870c6e20d43ed84db1a7d18de03083e917d62c3c3dc87b70f462ccc28886af1a3518364188beb0f65127640d8811103a1ea440b851118060d4436683fb0fd63104527404b81f604e4759804a87b714541a9404b8272012c3c487e906fa1ff41b588010706201c7088afb013a315a025c49d01f604e41be827d0c1a0f6c3c387eb00c235a43f882370095183613e80fb093a183409c85d306d60df476d83db15f6219c04e8637103a1e6c7198e21046e2c5a31bc6370f1e3a6c11b864b1ab918de31b8811105a08dc6ae8061009518de74d864b1ad118361c187f507060df47128795027208dc1be8383102e0f6c57d883b013a038458b449d884603ec1f98139022a0dac057838306fa09f43068637101a384440587fd0df61e240308d8310061fa435f8b9901ea1274454463784fa18dc3fd8667998a1fe231bc27d0c6e3b443cc463795f602741b5837d04fa287c13e8cc5103620d467c8d368c1b0dac1c187951d76201a199cae110a903ee1b580fa860701845f340fb86660df407d88190f2e20cc1f4806105d604d43da80ed014221f431b80dd16660c0c1668c0d01c20652274c2870fc503ee199828907060ccc27480fb0c1a2bbc3c3460d8c1a2bbc3f7460d826a199c57787a481f70ccc1c184e907d60df4364860d0f2a1e3c3cd849105d615e437a8bbf0d222ccc3718ac701f61a3a306c1350c1a20c441b8579047a12ea306c60d0f66199e11e8acc8c1b12443ee8beb0f7113a61f5837d102e206c3c5881109d2207409a87a9057a1734306860f047a15542bb850d124e166a274c57909d22efa2e5c0ed1e950cce1b583830cce0df419988010ffa1e24404880717e61f744068b470fd10cce09c85cb0706199c13e83331aaa2d1c3fb4d558706199c2118edb0b8e0b42199c37d1aaa0fb4211824106662d1c6eb87f4866709041be8d5507d20fb469c83331e92153c6f74d55902e206440882410572192c3f58365103a32c67968e9a8b970e0c1be8cb10f2a1e5c3c5878f04821e1c1b285cb0f3532c633383831962108c1be8edb0b8e35542ac82d09aab09f42ac824107d235546c785571bdf38ac2074cb186fa09f440c881304820ae43278691155e32c2168c2d110a5363e41d87dd108135561208831106e15e425d4bf38ffa1e244048801100e37bc3d348fd86061974051851511f9199e3338ae517e61fa233dc2b90976124433d864e97e7199c57287f70cce2b941c187f91be21e1c13e8ae50ff22fcc6aa87b297e70904572837d04fa2dfc5d88bd90aee162c6c78b2d1c7e32845f94e3f84820fac2a986c68ccf0dac333880d0706199c404837d0ffa1e2440087dd100d2fe670888068ccf0dac1c1837d04fa2fe4207c81d10a61e6c41b884f081e0904586866697f30df41c186c904fa2fe413e8b1e97f333144254bf3907612ec40946c9909a214442a881b0f321f7441a406d883a3aaa023c3ed0d92011c036450f9b0e143c0dc4b118a0e3692025c0e11621011e023804b06291d5e1f5857917e6155c3ab4b9988420fcc36481150d7e0df45cc8bf91c7e01b277dc1330f4d3bb614588668087215411b80429dbb1eac6e287ac9db333143dc4ed1998a1e6a6f7c49117d524a6494885084031ffc10084bc9b273ca425e4b919aae2bec2868b909aab37c43c082411be20ae41be864f0f522ccc5578eb49aa70ae46aa864c985b212c6f887b29627212c4128d6710752c2e38f871b14af0ffc3d94a1f95f6027411b82b90ca218841be8d37103921d628887ee8e5729dc383872a824303b420f829313321004090472f998a20aa395c4bd1aa6156c420470789b229dc585872a8e0720ac383870307fe1eaa395c66b14ee37ba287c26912590ffe14b83fe897b136443a43ff897a0fec61642d190961f8c11b81151aba192c3fb8afb054e027474d88330a260a5450f899e80870a5c076872f0e56356c52b82b3077a15ec2be83fb07fe1004086810f0c9619343278b13140e364c77a866b155e393441a850f020e010c011837106d6000440d82d11051172e2bc85ca9d8f1abc29b4c05955e1a441208eb9180a2a5c3d74ebb909e2b844184eb9955e1a446588840980b35447108c049d6f213c6a887b29d6b) (q (ReplayFast.packedGroup 6 0x1474287832d050e3d1c04b8da50fb5143e210838900860e2c1d080110f6620c420182871e8e042c04b850f0fc11476253835100860a241c4838b0562004414380970a0e0bd418344a780860a241a8838907160e843db884d0f3203b425383711069129e144831d0142144470983fb0cc60a1c3f2435180860e24008882507161e34144835106e2207a1a8c011008620a41d087ab04fa02841a88c0107f61b3414388651cad11a614387e6874304d402140c5984e1b442d940c195f6308a021c06d00220304021813307160314406882b0f72207419888410f3e1fea062c0c100da010c1bc813316460e2c00884690ffe1e9c3fe8bf910020fa460b86750cee10f455780c507422c64401823317ad11a6036804301820de40998b23071609f42348237052a29fc3d28ef510ea1fd2234c3f3164600442c2879f114e0394008827d08d22b2c41d882d0a222ce2234c7af1c0e080607089328087030402188550a3a213c008882b101a09f409981210f71010e02180c104fa202c1c788071df60044100404384fa004423484a70a3a010c58581211db114761c780c0894f1c0c4144469826603021eece3300be30e43e840c581ba14a450240c180da031406081390dce1ba469183330f21030606283dd0181103e044887a87bb174c008828b012e219c04488d486630fa419842f581122f1a062c0c104fa03144068855046e0f7442782f502710f763958cf485eb031440682370ff61e6c036827d15f60f7404e83890fa2188c40e40c5818201b41f9801104fa03143c4880b1b06200c2108139022a0bd44038a1d09b20cb440083710ffa0b4c44942f584fa202c6c1880302721e24008838906ee1ff416980610fd210841f980110b0a03d415383dd08d2289c3df8e3714fa08bc44388830b5605e445240c5818a04e2021c84d00861eda062c0c100da09f417a80c50cce1fd2062c27d15f602741ee80c50f321e543c184bd15fe27e2062c40f01890f762c283f304922d042dc85b504ca12ac6218421186d03163e587cf07ba08dc062440f847e017c15c86510c42030a1eec7cf1b061f1a17ac06d07e6004413e83dd0f321e1c6c182370b0a03d457d8f330f22129c18a83890f0601c42108e3714fa01443c5806506ee220c17a889d114a2e3c44243dd80da004413e83dd0712103c16987eb00c2225a207c7f91b061fc21eec2a71e660e240388d3d0453017c71340c18182109403683f300221e34114880f00c20f7467b856505a6327c50888ab113207f444143dd90420cce07280e1123508a600884250fda30e42e3828b0f86266c62987d8818309f400880c10ffe1e34415872f104a0ddc570881e816b360c415406d84fa01b405a87970452214a198c41b01c20b3c5b18d8c84530e3c1bc81331bd21ed459c8137101106b609987b4816b02d414480b500da004413e81370f1a1e6c32c8799083e15e452782290ec102d6036801104fa0ccc20781ad0ba610941c583dd07da2c8c1bc80b5101a207411e884f0602193c1458d5d10cd02d659180110af202d43ff87a70ffa201c40080ed199902d61f685d300223adc19885c7051602d44338a7d09ba17b44d643dd87ba20ac274cd6710810f762bc83dd0ffe31b440143dd8af208e419883dd01da356a1eec7a915be1eba198cd510f5506b613e801100da0ccc207833107ba0fb42108379071e0e2c0d6882b101a213c40e823d167e37920d6c01104fa2d3458581ad02423b72207c78d0f021e6c3c482970af23aa411c8799084a147454182b30f22171c20083f907fa19346ec866b0a9e34cc6e485f2866701b409980110f1a1e6c3c483330f32107c1f585dc86671e2411c879b0af200443c6827d07d631b43c883331ba21e52199c3ed0b8e02d4008827d071229f42a786c68663168440540c1802220a2036c0c100da0a2409a8011066621443da82870172025c3f18d871dfe0cc41c4837710320b4c419806110fa2b34103887686670304160823d13290cc62e9833280db0044207806d0662030413e819510a6209c2df855b16421a0c36985e109c213a2207c0c106620a24428433181820a240608195066215bc42a855301ca388449a433181820654198857918d90cce283887111d10cc60608289002220ac008882104fa360c41442d185d62e4c3428679078a1b845c441ad901e1eac1f38602818b1c1c67a40c181822024060801104fa03145a6880c818b030405c80110dfa1bec3ff880b084a171c145823d1ace1f5404b880301120fb405a8c0f11be04e445f8251022a2bec07a82a70b9e3b7c1ad8a3b118a327c0d68db711d1030613e83310182214c6628331018214b405c8851084a171c14582d081830cc4008827d018208e46a9872e81830cc406280b9002209f411c82b90ca21884199828b012e219c060881f06e203ec40740c18172022446f80c104a23cb409c43339aca2152198c0c50662212c1bb88328663031413e8331163e103a198c0c506660a2c198840f906e0ddc4274333906a0ddc4264331847202e4008809710ce0cc404488df04a204e415388e4866320941bb881e818b02e4062852d066210942e3828b06660b4616881388667004405c83310516025c2e98867084a0314296834b04fa08e415c864b0c9e194435883331056103c75c84dd01121d4c47481150bda3c62199cf270a22) (ReplayFast.packedGroup 6 0x31dc3fc82e19c161d82152c29d048a041414385cd11623b340d081a30692109c152813118ea0f2c2c38d4519ae27840aa82e10cea0eda152c5cd05490d262e6829d022a04141258411026231d43078ac116fe0d8c1a4411f848a092c3fb811f048a1fcc1d9874d048a3b0c3fd411f848a092c08f87f70f4a1a9e3f980ed0ff21b3c3fd411f820a0a7c363811f076709143d2411f9912091408282330fe603b41d98413084e10c43f686950d361fe43fa84d9140e1ac46f984011a322adc08f43b387c61fe43fa8b53196a15545b680dd0d2e1fac3358a7707de29241d986a70fd91b261f6874508420a1c65981350b9a1b1c351860f17a630a42928e830d922b52152c13105491a2635185c31d5a374c55584eb03821b4413a81f7022e294c5f18689192a12040cc46d187da28e406d800f091212045e781988d8f0a1c6598a2916b61b1c2798155026e0e0c6da46c9884204dc1b58e171b691b1e5148b5b09e60554630813a8d5f380c08246a3993e28ac64e463b8c76336a33ac42715ce326c51c81a1000e0254271846d0ce91a3e5108daf1af60ecc0038a3915cd0b8634782e1007219d2347c09509c611bc33a468592021dea33fccb31d9119ee1f280ed16a919d60e881d903461402080c3e501da04042184667819a1dea331cb7719da392a31bc54f014103c61f880f08c670f9405042058d4624ac102892e8c473be446a406380c6255230cc0a30e6d138e27181d88c1b0b044ce45d18b062d72152c2a518ea183c28f8a9b1a8a17421a4ca9b0b0e0f4c1e584270c1a3274529865f01c6290c65480b1191e324c1a4460d8796161c5204603841e240a2fec741085227b45bc845c8be72fdc2578d6f08ea0584635800302e2349a2f0c05f14e103ce0d080f28ba32cb465688b080fb03d415083f1048e1614765807d045d172e06581428b2b239c46f859511d908a605c82288b7708f456c45b5847a1d5a2d9c011141d031e2bf8e9e805b031c01645a18afe38c22a9c0110e7915361a28bf08a3b0044742432188960c8228dc0f50db5143e2668a6c897b069c4da44a787d21862234c4171ac109ce2e88272881f105c4fe44038e82348a1eec0a30e710f0e1f98af6877f00444ce43a18dda30a21cfc0a31bfd0d4628c835286070a5c181432f80221fca196cc0712950cae3668b2f0dad0c0e3258633140e2a341fd83f914d107761498e78824324544d1839d135503160a6814b1659028620c8a7880fb0fc402a406d823604f2025c1dd12ed004602581370021010e22085fc8023004402580c5084a01f409980430b9a30440908ae50a9a3ba4148858107e62bdc1458bff00da17ca03ec0430242012c0628425071627bc57282510142202411e88070ffa01f424880e5140a2492050c04b018a10941c58121008627bc5728251046e0c0a03ec28b0142109402185cd00220fb4607807d06f2332445943038fea1fac6e687f682430e3c02540c584fa0044021804b071e2b9409987f90fd21fb43d281210fe901b62a787e90f4a18a43f8404b8086012c03680c5050e0b4e53387e2818b012c050804315ca1e1c0368011008602d457285cd04fa1fa43f687f90f4a1fdc20f8ee90522096406287f5153e2662062c09f182214342c083f3083e1bdc37c837714c61fbc2a7851b063a300c5e88bbb07861fc433f86cd077e1004169839e816b2b9475987f680db010c2e6806d0b76012c14387d280db012c0218ae5014201b43c340a18ba63bb2036c04315ca004413e80a11c0201b43f485910472172c6a987f88143010c572827d06ee02843d287e904720a4c5ac8d6b10690286021801100db10e4560404b80862b943c3804b0112069c008809711a9012e0088e01008702d403680430022031442a83a10f720fcc09b879b01da0c0c0ca80a11b962074025883706ee0a1c427882b16221f9a025c04b0b0a1fea050c043016a031442a81370f360e843dc80111056107c1c4884f06e220dc18e80a10cc611a2181cbe707ba1fea169c32b0bc103161448042816b031405a806d00860fcc008827d051204dc16087990f1a1e5425e84d90f0e1b542c286b10b72123c29b40c580da010c05a83a1071e1e04076832d0f160fcc008828905821e64062819505a60a1c1c787990f1a0fcc3c284e10f0e161476585b90f0614f4032823b11350316539823b0f0e3b2c3c140b586a2031405a84d916e60d4413e804301720cb41d080110f5201846c18302816b0d4402180b9065a004413e880f00c202d4181c19505a6225a062c0c506a2010c14480b9065a0e8400887b31c4a03b45f3819505a60a1c2838871112903161a8804301720cb403683f30022129c06280ed065e0c0c1698dcb06ee2044030840f050e1f6a181c19506060ddc408432f81da09f4050832f08060fa402582eb0aee2eaa201c2870fad0cbe04484e1083e16fc1978402818b01b402183a1065a129c3d48061058202e400880c505a6372c143840f0f4503160ca8e07018a08060728200894f0cb41d0806d07e6004440787ab06ee207c02585850fd90d46021828901720cb40088829094e0d4442644a780860a24036881b07421edc1f984a706ee20d2253c04b0b0a1fe21a8c287012e141c6d28866865b0dc425385bf06a20e241c5827d065a1e3c6c98794865b129c2df8351083e010c1c4838b0022))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc00b82f90e9a047c09b8667157e17d42148ae71936070402882471b56085c04080ad815a1f32040c24700ce12e4069888080cf019c0bb407787be1a6455780e1020501461438001157e005c21480e50bea326c0e08195082604c41198c7901c22f34301892e809b1ed4425897b10a500b6424884500b216d200bc2870002171c00b829b1966091c3a6811f00a23b6c0168077084a04d47588ead0d0a13ec6d5808107da170c6e9804d07aa086413a810b0f421f343e88b7d0f95020614d828701e501de016801705360a1c0008edb00a2171c0068247023e04ec6518afb04ea151c04084f71de601dc21480030ae202c423d8cc08103005c00085c7050e0a6c13a82170436151c13b81a3023e091c3e680f515f632cc3a680ad085202042fe40ad815a0652016c01705360a1c0008edb0b8e0034659874d023e00b421281351d623ab43428dab01f20fb42e186c11ba601341ea822101ee32ec0bb40f980020a1c00b829b005a109475684fb00a2091c079c0e50ae207ac13881c103ed00b600b829b050e000476d80511966091c2e3811f0276328c57d80f504ee09d40d185470436085c01684290bfa3bcc040c94901021014246402d8a8e22442b8847b09f6220401681d880a3005c123829b0002171c3a6811f050e2acc55f85f504ee09d421284290382085c0ca80510f9a02b63e88a5b0f9101462fa80e502ee258c0be40178002171c08f8287002e39d427b8ef317de01dc0038a3915ce0a74143811f0002005c73a84f717de01dc005800700062c540d18b251d62014464585ab0b5a169407c85d10a7e0f541ae839280ef35ec27140518002171c00b8ef3050e39d427b8bef0852014415f8ae680a328e4448800709c5005e00b811f0f79013617782f30729005e00085c7023e0a1c0798d0b002e045414e825304ee09d473f80e5025602b4026800703de28e4222844d0a9217d40e081c711020c2c020404d823e03cc00b829d04a600042e38287022a09d409580ad0936345413b80771a160254026805109f6070444085af0b4e120478d40518bea35ec0ec404d9a1602bc54d89df03de0144222854902be3c7402640ad80e225945cd83f51686001c7814017850e047c07980771a1600043a68d5f015a1a140288edb012a36740d182530276005c2128abf15c616ac2d28e8a81e700042e3811f050e08cc0798115053a04d457c811104a609dc13a83cd01d639fc51c81950bea0704106805716a21fca079c2bf00021d343bd85c7023e0a1c65982a5027610941f98abf1d5a158c2d5855d0b4a13ac5988aab038236a444080f3171601c2079c881061a123202cc5131085000602c8135000101660008137023e0164577824701e61f443c187a10f9e31543e640f380b2091c0008aef0466078402f833d0f721edc3da83eb0aaa326424e8513032a03cc3d9433d81da017c04f80c30c3a187c5038aaf10d21a1c42941e18f2e1e6c3c083630f3103ce08f83ed07060e241bb8071171e078202cc11f0f7a047c00082a507e636a4119805907060e2403881e1032a31e407941e1823e0a1c0f040f394e61fe202cc11f00020a941f98287057e08cc19e80f300b2108431d8a210d1e0ec219ec11f00020a941f98da9050e08cc1be842300e20cf4079c19501e61e1a19ec6bf18f622040c485ab07610786210865b03c236d2106cda902ed078629e888082ef225c0bb894a83130cec19e40f38ff2017c4db40e995aa2f4a02cc11900b102b603b80ac815720ac42784d910a9016600a80f28003000402c8349023e0ecc4248847108a15e43f98afb19f6155435d89b3151a30a45118b2880b30164123800101561fe4123811f0f7a091c14380e902621e1a074c3e5196a1a6455786450d2a2a342df823300be03a44ce8107041a0f140c4860103c22b22055c0590692091c3fd40598002047c143805904a604c457d809d01561f3c2f0879881570f9465a8699155e1a4420c8cfb0f9a1e5c30c805f01d226744198897041a02ac4b3894a80b300041a4811f050e215420c87d110a604c42aa879b00be2f144ce89b3112e0834724894a800300041a480590767091c3f940018692047c1198001048e01a63de87a50ff21fec20c8299164e19ec3718e5500ca254c3f787eb06e61fd2000c349023e00043e887cd1d861e82000c349004608cc034800101bf1ed417087b88003106406f80011c8a0e1c4258e390861037e20c8853086215543158699103a1a4461d838d109d016611985871089008e42888551d861eda000c4190b7e39143938723104e0f945a984310cf637cc14c8ac90046037c02c84d509be2ad42be857b021e0002034c069108a08cc428879707661ed2034c23300d2161e3d8884710920d8e1f58d7e80d308cc03487b90f6e0b862bc82e080d301a4761885480d310646fd8695151a371c1b1879a80cf01a403380f7003e07a4118400d8032003400280150cfd0d265728348876710641b1c05f0cf50d2653382a584a6047e1438105048a047c1f68421026e0afc15285c71e9e04d434442a5823e0afc082824504960a1c650827103461b2409a87f7026e31dc3fd87f90f4a3b8c3c3411f820a09141258233023e10a43a685c71de61abc76d854f0fe61fdc63b808b87c6166c3628073086a105c045891c823f091412587f7048a1fcc08f8245054a) (q (ReplayFast.packedGroup 6 0x4c4000832d012e37d465f411f81a60c62026cf6700b6000402687e10fc61e8c6fd8555047a2d4c07686950d32037436786730d221f9c5b88d570fae14341ba8a490fb6383c3ec404d809a0236142860c809b2bbc02640699b160812026c5d300b63d9c146811f07ae32d434a829b1b2e07a41e68f3114960f2c50c845f0002013416186671a4208ac04682e100d10236213808d181222dc0ab82dc851b016c14683ef15de12e420c82210476271c24b8df91d4219ea146c29b08be3d9c02d85d300021ae40838aef04420a1e19680cf119108863e887a11c8a1f32102ccbd0e8d071e5738d8b076e1aa46d0411f8536000408f815f96ea0434203840902be0edc32f82d513ca03646fe415f9b2a362c17e8c6904f5047e000829b048a117c083810f81a20cb2086cb751185041e28384270e8a114c3be8ca91c2e327c64e845d0996045c263827a8207098473d8226820310643e688191096136c6a040df8ba6153c06f82d70a0e025c17a80f18aaa209a06fc6590f2d0356142899c814310643e587cd0f82136c71a407d9b1632a40dc405b80b601f42c2824700b629342a783f11d962bbc631829b07ca1064161827d014216fc3dc87d1103a08ec032867a80b70004151805b0fc2213c1f282850b7e18dc06a405b80b60a8415183f10b0a091c00080df0fce144c08085b701e2123c21386630fb10406000805b0546037c3f385bf01ea0fc415082470b0a08bc22f8f4d0abe040426c87d907e2045469840df81aa153c06f41018832153c1a4405b8546000406a854f00b6017402cc0df00b2213a07cc5bf0141037e20c8c591d8a1b5a06ac3f1172901a62e981c680bb1f8472887e680b71e8c3dc8059850a16fc319401f8832007c1428d811c7a20aa00fc7e10fce1f642df8634802f08ec63f40018002081408187f280030004081801701aa0be43fc40018002005c02c801f17ee177c2a7829100ba134c02d84190b7e0cac2ec405d8002005c14380d5095e35cc068853f01a60dec0eb8d031a4d016e0818001050e35cc3fd401f850e03e40008d7301be005c20c801f0b7e01a472a8299173e2a543918727103220cc087810d07ca10c456486951be615f42bd8e6502020db402d851700ba391c413410187ca1064080867b0406082c0504069802e0e3406a401f850e000406a80171ae60be4102841900b2214c11e87330e6a1a9c2aa84310cf60a6c34c80570d221d842cc8577091e28640ce819b02a605540b2801f002a057a02cc1030442047c08187bd0476035400b82f9020e01a200bc0590002314400b82218fe6081609b80d4805b04640d088ce802f01641468221005a005c0728001051a0384102422180b208843fb87f5061a15e419e823d14b21faa19ec30d0af2016414680d5179206541c0823d067a153c69587ec867b10a4554430d80b2088402c874d0ff5016614380d5026201620f0c55f0d95016619e80d5026e0c341b18a67108e21242df8823083e1ec4421886b000207840ca87f307e2161414d8059053225ec36685d91cb2153c4e089c30cde16da0e3c3e5196a1a6c3588695140e02ac42787b9038e03b46f98ab716790d8e1b180d5026e0cf442488470f6216fc07680bd06de20ba19ec363067a0e4e3db88551ca2213219ec1030f4a106419e87fa86c7299c186435d9b52060a199c419066616fc1a4c4f50bb1071e20c87b90156071c218433d886238e43fa4333909e20746a087d0861b0c3408187f6861b041c06a800105860a4409b830d10aa1edc5758846861b035400082c3052204dc18681030d4d0c363dc8b9f0f610c2e2518d7c85e7160c2e442a5813e028c3d6416788522fea06ac0d502ce39fc19981948487017c121416781aa00046288166853f2cdc65242539976323c0ec4221800231420b3c22102ce04d43d242218fee03543a682531d621fd43c387fb0af20882129c11b027508864f98401096d08367028e4c83db0fc476541eb955e1a4463e41e18ab6038432b41c79a3237ca0d1c4a31cc1007e2658a2f003e09d40f68ba882cf047c09d415f996605540a98af4823f000414e85de820f0a7c00085de820700046f340d5850e0352079c79901e61e6a06ac001189e0352079c79305c21e5a06ac0f3020604d43fd87f90f4a16fc07680bd01aa0ddc3f74103827603e60008c5e81e700046b940d58ff61fd42df878718f21e9456188688117144c4be408181c2262a03bc4eb13da2ab473940679cfa1f12028c3e507d6211200bc3f10852159467b85290b861ddc00b402d851a174c0ca8f5507e210a42b28cf70a52170c00bc5f5193a38bc01e89ed09fe30bc06a85d0800308cc08f8077048e005c0008137005a0be43a687cd00a2153c04087c90fa215e4045402d850e047c000874d002e0be4028807702620a6c12380810a9e00b42a78067108a1ec44248843187625ec35d4067885208cc0338d7b1b5e0b6c25c810301f201947508493102d019e659866708523ab46d5856113da171c006823300ce03cc08180f900ae220410b848b02ce088413a83a9074e010451741038f6a124c3d940f987ca03b433d8107082e189c412897b105503ce06781c7175e2202033ccb319a6019c25c402d832a2a1c01640819db6000203bc017000208cc15281371cfe065409887f318f201dc4f54051857e0a1c00085c7001a) (ReplayFast.packedGroup 6 0x1a1422a8001003206941658447012634e428240938002002c00c809302fd01ae000800b0032024c05782cb08aa0b240d2806b120206fc1b3406b88aa000400c81a50016024c14e817f08aa000400c81a50016113c223816100d6092c25785f318722ff2035c0af0016113c009806b02da22241b9853d11021baa0dfc53902fd06c60d2817f8002022c005844702c206e20bbce5b06da140a0afc8cb03ae022a0acc99d12ee06c44d6410d8af22b72081c281137d022e3e9808b0faa040c14a8cae82070434045c08b026e040a086c10d0fbe219c2e980110faa022c1c783850a0e21c414089d0821b05643ea87d3021a1e8c1818237056d0436045810d077a10dc34a8673151a2bec04e80a90c0a1f6a086c08b07ca10dc34a8a8d15f61cfc79d410382061f7a045c08b021902f64b982b68117022c3f3815f0faa219c2e980bd0f0a0dac09a87a306ee1f844388b728117057c3ea82d302be1e14045830682bf219c0adc281077d02f605e81598fce2b943e940bd8fb602f43c241579c9e044e4f88608817b028c28c81570fbe044c05e870d17661f5c18e837d0fb102f6051851902ae1f7c05e87a302260f045b282951e71055e1f28e8f16dd044e1fc85bf10ce18643ef40bd8a3239ac07687df017a16fc433410f852a18641fc83f716ca0f045d9410d8fbe050c081c0170fa5022e21088670116040c3ea810d0fae0904089810f00220dc4349411381160df43eb410f96761f9a086ced70207040c78a408b8206022c086813515de215a086c7d507da10844338241021a124407d8a4506021754763410d8116040c58387e1084235d2045c7e70206022c086885d0206219c1c1885906ee0f7442d410d90ce04d43ea810784822cea045c7e70922022c433410382061f543e98aef10ce31543f341039be2219a080c281109903ce39687251ad61bba078c21f043609c206ac14b18c9033e13b8215119d02b60e18c3280ff163c034c22f04b208b202ec44b1ac60c9a011c80d05321e9a00fc1af120a0e744b8401795de005c1228022802f007c14d80170512000466c8cd513ea38ec64d401f800201740348131002e0be400f405d8046091c0348017051210bc4a7868b019e017407280ad03ee085c0bb405d8852319c43c402398a2005a00fc05d0f45005e0348017003e04c414d80d500fe008c1228ecb17ee0fc45958d9681ab01a400b801f026201fc011808d848a12bc4a2407f80d2007c0988392802f007c00087e500fe005c3e7808d1e12056466a8ab9006e0b04465853f133a39ec0bf80a1837626b2046c01f011a005e03f801f00021f9414d82c3002e335455c81c90a7e040c06a87ce80ff007c000807f048e1f3c0508ab910a2124c42640a1803e023603480010fca0b04068894e80ff007c03480010fca0a6c04682c30f9e01fc0508cd503921ae41e583cd1a42035611d894281430a6c161845f00020a1c4648107019e0f2c1e68d21116d0236000895f002f007c00087e5002e1f3a034caef00d101fe0ca80e50ade24a2034c069048a01fa034c001085e04ec57d809d00d21e142f087ba80d301a400082891e2e000403485c705120a6c2178ca304ee04ec57d8769013a253c0438e5f169605dc5d1878280ff3144034c01f0f32215400087e5085e27a434a86a10c4a04ec57d809d19be34dc74a883510360da4414405b928224e40ed8936803f007c5098194803f016c577801f00021f8c17087e6809f06fc04b401f803e2bbc02d84190ba60004217829b011a04c457d80f300fe2dd405082450b1235c406a810d00d20f5c5068113009e040465a836d079e1a5c3358a7701e213840448c1b1cb103c6078882a81ab007c122800116ea0a6c577805b0832174c217827d02be0f5c1f78d97141a32d40f4818b0d2e081453b8427021e134c66140a180022dd457d829b0d7205640ad8cd51572000c220816d141a0b0429f8bad00d101fe06a808d15f60454098829b15de016c00082c10142055c1968d9704ca01fa050c27d0832134c27a810e811b0a6c00f8aef00b610642e98001085e023412280a116ea04ec1f28cb50d2a1a5c5468a77038e04040348387188a0f3c078823d10a503c62df8419050a396471e84e101e1071e5ba85d304fa057c6cb81e91b160814213810f09c21eac4158dc7104d043e72b85db0aaa214a050c29b011a091400f805b000210bc09d8bb5021e174c1c38db70142098426381091b2e142432f8dd4821b2dd40868407038d01a61388c9b03d201a2080c00116ea0a6c6c28005000e04241388c9b00d103e602c88b6811b0234577805b044208ec4ca40df836625da050c8b71546272a02cc261127501361f1855501f1007e0268001003e016c3f185550fc203d420c81310f0a08f45e28df7148a03742bb87d714920bb43ec87650fb5007e57780d50ba60134217813100b603d402c824505423cc457d81150002007c1e583ef1b2e34840f4826500fe22dc03e8b75040a109c1cc407f812e0c7c52f401f8ba60134217813100b6392c34b8a7705420164122845f0002041c0ab810d084e007c06f839880b3013451e804d15f604c402d800101420b0403f83ef00b21554080407f8d721a2c4a7807f012e30745de81868143174c026842f0262016c079822b07de02840388243020108ae150845f00021ae4083815795f6))) (q (ReplayFast.packedGroup 6 0x2c1ea8ef10256021208fc5b916ce0f4c2c2812f02d6047c0658a2d0fe60ccc3e741db81f201fc14781cb03f2098c07180d90756367a071c07f01f20a3c0e589ca81b301fc07c828f0396272c0fc846d1cdd01fe03f80e4818f05cc1ae407f81b20fc403f80f9051e072c06385b90b0a27840ba40d980fe03e414781cb01b236246c8893b13c2265449d81e901c608ec017819d047a08dc431416d833a05b206cc0f9051e072c06c8ca91276098c132842716c1036607c828f03960044213833503b61b2c49d80d90a9604f20edc54702e9052e2af80e480ff01fc0a5854701f20a3c0e5817592962edc4ca414b80fe362422680f9051e072c49d854903b63c44259407f81f20a3c0e5807f13c2052c49d800b01f20a3c00484ed038a39741d683a102ea097c12e8b608297002c03f89e108ca03e414781c500123664265814b04f604540f841f7802204f20a5c07f13c203e414781cb04ba24ec6548e5d0b520eb450e407f801603e414780090022052c276848300fe03d409e414b81f20a3c0e5814b1296265410489b28297002c2328501098a00246cc84cb0022052c77381f1802203e409e41dd83ba2b6a0c1c84905321ec20b5c17302d6060a0efc1df11ba07f446b41df83e2082446c40f98016000422981770116002407c8ca912de39741f884c10986131c1908341116d03e60bb81df01f224ec1318265067103e60ef800101f2022a0efc00108a605dc5ba834303be05f60be819483bf109c7b58ca9077100d601a80e301b224ea0eec20b169d076e52680e483af002c78984e683a7074c4b581f31209074e45681b303e6231a0cbc943130607cc0cb41c7802e21120d5c001011606cc6e78976832f22b448341779e8e0044000808b051226b413780170fea137426d886e829b252c10388f882970eb42164149923e34944a5410d80222a72079c1ab12ad031600580091dc901ae27b808a8013043437d8e2f00d6002414a8732801300240bb814b04fa051c0a680c5077a05242df86dd01e62a0a0a4c06b0e65031620c827d028e053421a86a10caa1d64159406b80d60314377406b852605340a3800902ee052c13e814900d61cca0a4c30314f60acc079c54f046623ea035c11b02ee052c13e8149032e00240a3814d01e62e3438581f9014a08cc03582b2829705240048cb30e5a052c39982a90ded052e1408cb30522052c0a3832b0832395c2698124832f00240cb8176834b0a54540811c832f0a040a5814d0e3a065c3778b2d198a1cca0cbc4190526350c2a881dd056a042c200873307b201ac5ea85cd0e220294382831f0e1505de396814982920024217810d027905260a5814d022a171c13d82a70ded00260048716803716340a4814d055a03d41184009828e0534004801b01c600440fb416f85be135a09fc14b028e368c0d4808a824b074c338808a821b04341448125021a04fc15d8147029205dc0b7874a82ef0a6c09f4125827e0a6c0a3810d027e0aec0a481970002022c22b8449034a12bc2818124827f051c0a4813f02ee071c74b81a58ebe116c224856d034a1d6a0e3c0010116052c0a381490e96053c02d417782ee04320d2c555136505de00880170e2d04fe000808b08b6115c0a5814700360024224814d0a06247c092845f048e15b44ba81ff01c623e2092c75f0fea136c4d6410d8002022c0a581470d1502be5b4808a812b11045a4406b8c96194c50380731da6049200ec0170fe9006600585f51d1210941f9847e80270ca404484e10a0e025c470400b8016076c086400b8016004c00e842903ae1bf43908f5f1e9e1c047218718801702bc1bd800b003a02bc00983770e820a2409f400b8032115400581a5002600742148eae8017002c00c801d0ed6025403584f702bd01ae00580190ed602540c0808a803b05dc00e81c700d505de3b7806b888e05dc22a850103ae01ac22c87210e621c242aa84d90ada276a00ec01d028505de057836b003a02bc1b78142803b0004009806b058e002c00e81770eba109c3a441778002004c0578455088e077c213817683bf00040058455088e14240b0821483b73d3c00941d780d61ca2009c1d7002601ac3b941d780d6004c22c84470ad626ca086c21b0e31004e0ed810d03ae002c00e801900261cd46a486f10e32077c10dc0170df1077e47f86e90dfa2a1428680cd154d076e0eb81c70ef2043434241b192ee26c40ef89a0821b0434000801908aa0a242e381b0821b04347a88718821b075c005801d0032004c39a8d4900d61ca41f186fd13d61a64348810c83af075c05786f917da0d7c57d41d783ae1c6400e8013001600646a4874d0dfa27ac35086550de201ac720872883af02bc1bb806b06e214742a7800b003a006400987210e52352438085970eda1c220d8c1a5053a2e5a035c1db000200640eb8455088e01ac282875d03610856000832d011501ae035836f015d076e03580af06de01ac05782c703b6174c3848f55134a0b3c1ba870083b7111c0eb84550a02076c38c806b015e0b1c16582c9027a0dd405483670e421c0438487310a1a034c26c8663040b225417f89a283b71de403541d78ede01aa0e3c377015d06fe1408ebe836f0384770417f8d4208dc1408b0c80d701ac0a184ad0271024e0db894a80d701ac22a800100320694223817f0a06024a0bfca6700d6) (q (ReplayFast.packedGroup 6 0xa431f86430c920124654854100a625dc4d289b1097e0b1421f40538a720102024c591008214b4004849908f2052c117402982a200a4466402f808205bc10981cb02f225a40b9806b000200bc229824e805f05cc2478cff009201ac004802f1a121134614806f01150126004805300920674073848900aa150c11740e7801e000c1d480e688a716b41d4856e842701042698d4a823f0a543fd40418082047c0b7c1cb03f504ae2f6816e8083096400880010286113c020821301b6098c0954213823e072c109444f8022000409e42139296246c10989b2823f047c0e28011000207dc51e82a715f606c479e814283fb252c4d981fd1311047e020800900020394128824d07e2047c2f682dd05ce0c7c67b825d007a2f7c2d8411f8082000412884d3002209f409e8eb3023d0106145804088930cfc5b043698a8e24fa0fdc1fb123505be0b7895106d226ea223c9d712ba084c4984369842624820f2c51901460792181c3691d990b5e11b87e885ab03345bf427384e60ee2165c36f070e07fe0098527186a26c20f8c81d0a2220420ebc53719da10da08fc7f307ca1fe465a84190d2e29dc72b87fa8203246c4c481ff136503fe1f88a1c803b15fc2c181f1023e17ea009c0ff003a004a07fc807109e0a5442780ff048e08dc3fa81010f660c0c15b410181fe1e5442782a715f602a441885270a32267a07fc23701fe213c14a8eef10960adc3258653151a01cc1658f41109903fe3fa823705aa212c427884301fe075c21083ed002204042c280b9137e09243e586c11ead0b56427884301fe075c083884c83af1fd42e785c70e3a01dc425857908420fb40088d510f660a9c08a80f515f61a8c76f8277013a153c2b4831b099e3a3407186bb1ab2377433982d481ff210c07f82d7109a20ec00880e501c20b6413f892e834f069c5f2408b83ae022a016c02d0115094e129808a8017002c04540d581aa022a0c4c18901150036006808a800300040454223834e088a027c1a7009d11060d38e9c82bb069c0ae426f834e09ba218c1a708a5106e0d38cd08827069c6c342a98552022a203cd4f01150a36146808a880b2fbc0454287850e022a084c1a702110f7e642808a87af069c35243d1834e256a1e7c1a7190502660d380988797069c55843c5834e2f6a1dcc1a715f90ece0d38c0e8763069c61843ab834e25ba117c22f01150e9e0d38e28874b069c6dc43a3834e2ffa1cec1a7146d0e660d38db68137069c04d4395834e33621c9c1a718910db6756808a86d3069c74942218442022a1b3c1a718950bf60d382fc86c7154c045435d9b82022a1a4c1a71b090cf60d38dac831b069c0c64337834e142a19ac1a719a90cce0d383a48657069c5054327834e2a8a190c1a7142d047e08f808a863f13ac045430d834e27920e5c1cb0115054e0a9808a82c3069c0b041cf839e022a145c28b0115070e0e1808a838b071404541c18382022a0dec1bd01150c1e27c808a8603069c28342f5834e14220ecc1d9011507560ea808a85db13f404542e789f6022a0aac15501150b86279808a83a3074404542df834e140a147c1a7051d06860d0808a85bb13fc04542d99db6022a07fc2470026210c403884f1076209420d8b1301c226e41f9881706e203fc41886770dbe028c30242d7909e16fc790883a81ff03fc3e58c390fe903fe02f83df155e1a0c07f83a304661fd42a78a5c80ef10841f680110a52159467b85c305ae04342fa803d0b8a0cec617807705b10a7e14f808a85af004467285691a650a16008856519ee339453e4247848e210c3ca82850e361c7c42782d7109a04040998a5685af0044212813307160e143d98817104a0cc4731883a850b004c40342478f2a004c421813310963adc40340918122022a009c843026a04dc42782d70f6621342df87950002022c0088285002620943fa80ed0c8220ec1f682dd1096091c2c285b906d60df4247883117d6205a16ec3eb19f615e411e8af10d8a389461f42d785ae321c3fa42d78002022c0b38c530f950b564188b9d102d02f63508e790caa02f2169cd4707822d92165c9eb13ce33c441d88251ce2205a164c00101160a2404381bb82ce253a090c1211219059e00082891e2d007e2ce801f1219048609081bb11a5007e00f88d2812f00040bb82f9012d002e0058166853f002c14f40d58016035203bc00b00ed03a600580e8858f002c5a242b580160b9a159c00b15490aa60058ba88547002c60442a180162aea146c00b1a390a1e0058be884bf002c645425d80162ab2125c00b15a1090e005850e8463002c5ad422f8016139a116c00b189908ae0058ac481df002c0774221801612d210fc00b1ced03de00580f68437002c2f1421580162cd2103c00b145d07c60058b3683d3002c53041db80162b520b5c00b099504be00589fa823f002c4f640e38016117206cc001129e022a03fc28504fe202a020c0d900fe0fc4020407f81c601fc07c828f0396376a020c00b01c611b406c80090abe010426082f308b9010603f80f9051e072c62e8ea701b201fc07c828f039607e4131826500820cdc7b5404181f2038c236807f051e072c0e281cf09a6366428084c503b60104088c0110285010600881f904c6153c09e811f0e9e02140658040810b044457d8a3880830024020808507a204ae066812e810b) (ReplayFast.packedGroup 6 0xb2466e84290881036609b80d8827707f44144137826e048464b40d98276131c06c80011d4a0be417a40d988e2016c00080d9029f0b044a740d988da11c4000809b80b2253a04cc05b01b1025e0b08000803f000464d801f069100ee02d8180803f041c0008cbd007e00ec00f8194811b107c423405b839a319c000868b039a00a419382c100b6098429088fa80b70b040148327039a272c0bb8029012e069c77c8327013611b4261838d0a9a24fc204805b057a09ea02dc029012e069c77c832708da05dc1e7809b1b2a0e342a6893f081239741f8854f058207340f381ef011a16142dc805b0132073463f80288133130c008814f057609ec0f782450131053e008899312fe32ac51c84af0131016e1198011064e0f3c02d89cb03f228e404cc0170f91016e04c814f057a341c02d41838022060a09bc0010022253c00081371df107f6044879882430e0c0008011026e3be40fe81210402253a090c1370706000477c81fd042600444a78001056200441178803181604140b383a70242093e263847105e908be209800084270e0c008810702be11c41008213071229f2109c10700020ac44018c0b020a0e9c00f420180020e54209810483fb004416181370706000477c843906ee09b40c04187898e061a0f6c001038b071434541d986823be2084c109000a3a020e9c46d068a0da2050c99d014223520e8c53d0225073e6a28bd883730a640dc41cb8a3e0b1a0e2c159039a06020dccd6d0d2a333c1fd83f9174d06d60358f3e83632bcc67e40cf8b962bea023c421008d00c62e380ce804700c4011401b80360caa016c28b0059065e0dc81d48137026c014418793c600020a8ccb30551004e61a801281cf0a545b240c386ee039c1f9838902960e0c0c38197102214640518e8f0c3a030c0a887ea832f02e40308351105a1fbc16785851d96229c03888a2830f052c1bb83890706207c1a8880e81cf0ddc073410783020742073c38902960e0c0c3819701ce041c41340e781ce0f7440c40e78ba617fc03083dd107a039c1a74197829602e41588139022a06c441e883f07d609040cb41b1830e34441c483830022214441388191b6606a616789a4832f15e40a580b9070600442128a090b8e3be42fb854f14060a4413a8891129d061e1c4814b0706204441689b9103d0546765822882970e3c1c4878b07061e340a8801102961e641428db30f220b3c100414b871e052a0abc0a50a32055a0a8c38f0f2e0e243c5857907061e341bb8d770f1d052e1c1878d0b7e0e241bb878b1a5a1e3a089c1b503b103f62108011181a1c546d38a11036a094a073c0a301ce20cc083883681cf028c41a408b85321464089860680fb057c19e81a8809711c44a7403185260a543dc402786660bf41ca8f0f006201f40b78069009631cc073859102e6245404581a70a5a12bc194802681cf039c0f980fd00d2012c59582fd0062222a025c06902de3c3c1998f6b051e05dc0b78f0f0666347c0a583f100fa039c11982fd006200141e28395095e066c76583210096065a013c91310fe009c488404b8466062c19b853f00961fd2034c07d01ce08cc1e283330bda061c0348367032d01a60c3840d02de15742f785ed05fa00141ca801108ea051c19080691872062c0b28150830f17bc2f385ed00fa039c1e28333030e098c20841878466065c133841082df01f40738233078a0bf4199816f1b1615bc6ca828f03620e640c381b30536365a0d9c23d0fed06c6119800513c6065a0b7c07d01ce08cc1e283330bda05bc0cb81b1051221b20b7c5ef0bce17b4073823305fa00141ca8011066611d40a385470642098c12c889107660b6c1e68a0d0822292c0c5815181c60a8c1928151072101f607382fd078a0e54008833308ea051c269816f03a601f42a3832104c609940c5816501c606cc14781cb0bde224416d81c4839706cc23a84d301ce0ccc1e2816f03a6151c0a3807d072a0c840b280e303160bf41328263046600c47878011051e17bc5e081c58822164c15183250a7e0e420d9c16f08ea134c0738333078a074c1908f0f072a004414480171b1639bc7b581ed04dd06c617e800504c208cc12d8d9713c60ecc64641798fea2b94009407d89a6039c11983c50666074c2a3832104b22834034807d07662242034c33308ea0bf4073823306420e54018819b1e1e168c257806901ea05e47378f6b02ee0a3a0bcc28903ed05be13080e7046612f20a2c8db03e622d2073c16f051e05144d683c511aa06cc4bb80e70bce17bc1b3841082df0b044ca415186b214fa0a5c3331e1e022c17e80310006052c1ca414586663c3c04582fd0062000c1ca814b0289022e2f6808b060210c47b58e5c82970cfc2f68399073a069c1118d271cba07b40b841458bda039c199828f05fa0e942a284751e1e0da40028109028a09ea073c40901ce17b41d281a708620e1c0088ca2828b0aec25e40e781ce099c1e282c11285039e08a81f6811717b46ca83aa80df08e43f4405584ce09ca024c1df0091012e025898f130607cc48a404b8096014c0f989170a5e244a029c98d0a5e2642025c9850a5e2602020c04b11dd00a60e28041005214e40d8402984b200a2024c8b903ea22f2014c0290396252a017c1db0c1500a601481cb03f900a6017804102de0c1c264821308c2051403581c5039e)))) (q (q (ReplayFast.packedGroup 6 0x3e402c84f1004e013c0e6808f00560af416080df006a28d406b809481f3048c02cc0ad009e009c1e2838700b1009e02a802b116e031c0138f0f067a03e2027c02b009e044400088b7018e01540138f0f067a001c07ccf0d02f9013e0888001076228cc77c82c10512037c1e2804f02ee04d44d940df815a272c0fc834703a500d601a89ca815b00ac0568976805300ac45b802903a9031e1a48054815b338c4a54055805626b406f88d48057015414580550002004409e80550002096c0ba81bd04c200ac0fc825100222c12015c0550002096c0ba8011015a050c0158f6504a100ae02a8001028a096c0ba80ad14a630a413081bd0022052401580cf02da089a015c05504b600040ba81bd029205142b783a9075e0e6c01481c310da031c4ab89c900562712056c055089d026e08f89a880ab01540a2809b00aa0a3a04dc5ef0215015602a8c6700aa04c404d82c104fa098407c8105004e02b409a893502762752082c2c1013609840fc40f980aa03e4130810503f1038e00480e281370b0402a8007098e002409b80f9013613c407280e38b420fc4071413780aa04c62f885ed157d026e0988055067a0b042b7809a82630154003842704d2131c1dc40ad80aa001c0138f0d1d0101561608131004e02b4004828904c2096c13381f901ca01542d083ad07e2159c78982a0815b04c40b7832d02620a246ca80ac826304c413082c1127504c60a282c1028a00041448261026204dc1e5853f0002197c19b41778002072478588c0828b096c0ba8177037a062c18681448317098408041838596050a0bbc01102ee2c140fb417784c2094449d40e9899a03a20bacee9012d047e4d6852f1361025e0088b0303ee002404b840315f6047a04bc09701ca246a04bc27d01c2004441c8a051c420a5454940198022092404b847b0031025e1248096809301240af416b8682001a0b3c4c705bd05862f88a1a82af063c0ae411f865e09f43f487f90832047c75e414982c224ec0ab8029029105862338a1502e9055e4e58467005207e450a85ef06d9053e0708820829b08dc11e8808826f04dc485414984c228d40cb41458cbe278a093c14b0f3502fe30e80be80ab0a3c0a28131024e0b040fc814904d205dc072842700a905160988127051e0b04130893d032e28d40a6405982620a3c1608059051e0b04098812712ea24f4104894a826f04dc105813b83e6261a09bc91903ea2422098c13111aa049c14782c1035626b2098c28f004e002420d8393088611141258131026a03440274135832a156c2ab88508263009c4d94127851e048e16080f88217171c02ac25b04c2015207ec4cd01aa097469740eb87be0b745f04019884a0fcc00881a30032157414f40e39e26038a06cc4c103b5031614c815680cb0e24114878b00ca389a04bc58507e616e2040c4150101025660f827a802f3a1c00b405b80b6299c759813880fb0044704405b80b60fcc03e8385012e08440088421071603441bc85cd0b6603f40af8c1104a61334576405b86f2173403e809700b60254608409787e60e1402d854f001201f42c080110b82109410a83c300ee2944609855d02661d4c6bc82910a1a0e8c0698379053e299424382f3090a025c0cc81c107aa03ac06d82790216031406c81231076208441681270f5d048e31480e10f5a3bac3d540d98f5218a44094095952202542b940c58f4e1ffc40080ed063a02945e840998cf20d5204bcae50499016e30a877f0012004402d8191094612ac1598097099a1304092409780121dfc02d84a309560acc11686150322147403e83f30022086c292868106d609ac108812480b7016c3bf807d0b020fcc2e68c11144a299c5728443088a031202dc58100fa1dfc25484a10012087c11682b3048612c41f9851d06fa0844008812500b6057a03eca671d662c8a02dcdbb19721dfa026c2b10e85012e11d84a68093133429f403b8f5220745428814803f14f464b40178ee216e2003c001012e001c01d801101b2005c144813b057a0b040bb827d0012012c238810504623bfc02687fa800f012402d8001116e00ec15e805b0092025c00f8001034e048c6548301044604c4004847102c20cf4787816b046226840038cbd02f9001e003840904f607bc00b8182803f000414482c9020e01f4238801f133a06bc04c82031209048e024800102460a240e241238092016c000830103da0b0445b8105866a009c5fb40d9904602243c94099835e25b204bc05b00760b0446f804b0002026401d8161000e0b0408280d9004e2fdc14481a70686004402d80970b2a048c0e381ee8247077409181f311b1025e0258001013200ec0b08007020a0a240d3834300b6062c04b81ef0289025e01d82c10002012c013809905120bd47878343057a00445068227076e098c2168a1a807700ec000401f857e025c122801f000e28e4138410580020cd402540d9800205dc01dc04900750266238804b8092016c45b80008093016c00084c7026e026406c82f508e2012c16082610092077c45d404b8096000206cc28901b20a74161805b000204d408281ba826b380c04cc4c7000211b417a85e50a42036414e8131026a0b0c04c8167012e09140038ca31cd102662908098826f131c000813705ea11c402d814f098e000409b82f508da11c402d809a826f03640008289053a) (q (ReplayFast.packedGroup 6 0xadc610869e8037022400d806d0266038c0d3406d80021ea400d8139037602e40a588170bfe08dc6f5837903e100ee00c8058803702240dd85ff102a01b405e8819102e144c00d87a9007625ec409869513ce203c13f81a70aca02ba00dc001037602f40a187eb15f602a400d4089837604c404488170116205414a86d918de0ef41fc8e78811706ec0988089102e022c3c581330aa21ea2045c1bb026202e40718148811306ec0458a0902960e0c05c880f1df2022408141318fd606ec0988815026e205c0a58159052a03ca0acc1bb054e052668687a8826f06ec662881a826306ec40d85bf085e02f4637881681c706ec08a85c70262205c061838306ee282476f808301c504c62e38425026220641f9851b0fd504c66b281ba80db35940368816817b022c40d806d103220540b581a71d7e2072045c06d102a1bfc40c814909de3a64409816b103a0a541ec80bd13d501b62c8808b02363874036408b81161fac3d48b471bc604c440d408b902a207414a8d1280db01b440c8815103a1ea40dc878a80db022c09b800100da1ea209bc0a915f61faa045c81510322044045811b0262207440d81490c36203a045c81d102215e43d48043814a022a00dc81102b21a543508673026e195440e81151722006c0638d570b9a0c6c18e89ff16be203c5bd82330572069c76080af1dbe010a0acc9e9102904de7968cde826304c440a8e1d0e762072098c1310b76204a098c7a9026203740f582410c9e0a0415c413188420904408813102b22cec40e4131981a28fc239854f0dfe0e0c40b81310dbe2efc050881c826304cc3c5824107d61a445578c471786291c3f583651c65025e000814280b3000402c809700da1e8204bc7bd000207143e880590f922bec0a1809d01521f1423481830f85019e00081c280b3016403387c3070604dc3e680970fa204c41be84971351025e00081370f9a019c3e18383012d04de03387c307061f2c02d836b0fa20e141be87c50f061f042888352812f1f2c6b287be80cf000402c87bf012e1f4402d87cd00ce04c409b87830716125c1208257138d04de04b87d100b61f3403387cb00b201f4269851d08da1bcc0b08287063e14340ed8533159e1adc14886550002016c3e68ef70f7d025e04b837700b2025c1b887c106521bcc0de87cd00ee1f1c09b81a8837b00043e587c105f61efa04bc0010bfe1efc21787c5037a025c3c18247071614443e08c170cfa19e431e86e102661e8414b8d28837b1f140b08059084a171c09184d306c61d543e5416181720ca4044862280cf0e0c3e1805907121f04379851d00fa058416381cb0a9e019c3e34059838a06f400087bf038a1f4402c82970f9e0e0c04b83890f861f0416883770f8901663d087bd00021f3c3df81c515f604cc0de8377050201620e2cae50f79070e12b8c3c837b00043e587bf0f9e1f441408cc4837700043fe41af80021e2414087988357000405c8142834f00043fe8281103504f6000813c82d70004759805b027903a6146800704b9037e00087fe80ff000403f40a197620aac07480c681270004155813c8003024c05080930002037c03d89e308860e4a06fc16b01bd024e0008049812a01a404989ac800f001c02441a3800e387a075c00701d5065e00381d0832b001c580418f800e0f4200ec0070039062e00383028313001c1ae413f800e04fa018c007006103c600380f08017001c0054187800e0a7a0c0c00703110036003800c82fb001c6d04151800e05420bbc007030105d6003825e82df001c6bc415f800e057a0b6c00711610586003822a82b3001c3494113800e044a0a4c007151505160038a888277001c6594137800e36ca09ac0070ecd04c60038922820f001c083401b800e006a097c00715cd04ae003812e824f001c2fb4125800e265a091c0070bf1048600389d2823f001c0924111800e09da085c00704e90416003888e8207001c4714101800e273a07cc00711e103ce00389cc8143001c00080a1069200140c381c481c7001c0e240a1800e028400040df800e056400040d7800e041c1a08124818f001c76640ad800e16ac2fa409782961f4204ac00715d1023e090804f024e1e22034c0071339019615582b480b3001c0328b9b113d0136026879280ab001c4e8404f95ca1e1a020c007056209440814035800e253a015c0071cd900a60038158804f001c2fa40118142001e00880070002009c7598096804f009c02780cd15f60042013c007000221b43344011889e001e0038011027a00d40148027000e0a3c2e3804f0012045432f80e508063b7c0a6802b04a22bec0548c9100a900ae015894311be25e419e80f2806b001c01a82630052009c147804f0056010445b81610bd2031c23880051d4a0dec64840418052015201ac029000e0a3c02a85ed020100a601a8029078a04040038029004e00dc1eb8393088a0f3c12c81ef01822b9401189a0805300a40564035804e0c9a014c027000e18c4003828f0bda0734027802b0256096422380c90081009e003828f0b8e009c01481cd006a04ac1318338806b009c0148007051e013c04785c701ae0ce2014c027000e0a3c2e38b09078a02b2013c029000e0a3c2e3805500d20cf408082630891001e144804f004e001c0688054804f009c02c81cd01f213c427280350582037c07180e4806b) (ReplayFast.packedGroup 6 0xd8a018c0111411007e28c8098800f001c0bc401d81d2048c2bc80428017004401f847719d6302c0058565028e007450883ef0612007c518400b807e002c605847719d628440a38129006a03c40188119040e03dc1784035802207041b6400b806a11dc5088c0b028e004451084a5001500d650884771816051c008800b007e33ac1f78037006a28840cd816503662652024c053131d00de0088565003a16da01ac033034610a4189803500662e145ee403586263c1200fcde10769004600880b5003e0764068801f803e00442208176803f02d4008c037003e021c008401f806e021c21585eb0092007c01a8471031a05dc0ae8157192e2fdc4878046809300dc04384290856302c01a401f806e021c01a8037010e10ac4d28049003e05da024c037010e10942158177112e26a464b82ff00360e3404b403791aa012401b818e82930dec015410986f200aa077c7f902120a9c57288551e6a03ba084c7b701de08dc077811b027a04c405c814902f222bc084414982960426572885480d701241278010800f01ac00380d1012d01ae035810900920f140084109804e01ae0358049039a04240bb4143833a232402c407f80fe01a209cc205134d041618c801a80530124622802881e704140798100824b31c453581b681e70bfc092408f871a006a03bc1131b36041a027c3710035010656989e8805700ac09c403b80b6011a015c04f0f361e1c14a802b02620a9c079402b835e01043c3804f0f3609fc373802b00761e04015808f115e05e201dc239046a00ec02340418f0e013c3cd802b00820a9c3c880e501c233ba020c08f0082050c2ac8076828701040a4407782860532020c07706fa010203bc0770286006a03bc79b052a023c0bc88730dce2b5c02380770f320474370867906d61e3c5c18f2d0f0d053600d808f02f21e6c373814900ee0bec0234149811e05e43c6811507da10843cc8a1d0291050e08a808f02f21084373837d0f1a050c03b80ff0f32052626c828100a9050e04781790f363594023407d80fa134c28e854f14060adc2bb865116d61ac4286853281b301f428e846d159e036434640018002060a0a0c001029904e60008788819f000406741378002383209ac00105ad008e00080228263000409c412f80020502094c00104a1048e000880081fb000440240ef8002202a074c0011019036e0008256815b00043d3404d9102066402c402b800201343c440078002001c5048142800f034c000806b02be044c013800906f6158c0b580ad095e06d40a980e9000e05d42958485005609241ea80db06da068409780ef055d02b6035815f0012009c2b1855d00b202b407e849f01a903f6003853f02f6121c0ba40ad800201ac0af80270ac61574004802b015a093429f836d01fa086410e812e82071d44775852f0d3903160bb8011062e00d2023c0c51066048c1bb8123018a20cc081836b008d040e09a8102808f0314419812306e2040c06288330246212c0988797026e1ed400d804100c2214c3fb851301ea011c45088a9087610e40948d630a45011e08180c51066048c42581310f2e209c09b87b50082214c0a4851300361d8c02380dd0aee2ee436f86e1157a18843588ba11da90526413801b107a0b940d441378526027c106837100c2006a098c123018a0de4419412382621ed40918096826b0a5420e4131908a040c14983e501da08dc6874123818a20cc0548afb0fed039e1b98040818b039c1a583ff1d46214c04cc0c508020262087c09d1541039e07387b506963a8c2868bb081cf1ed4073810f026e212a087c14902462114081810f0702209c30d813110a5043e081852d029221141a58797072e10ac08783bb026a214a0a4c8450696040c4288137109605144298295151e394a09bc123108a0e341bf8797026e209a0a2c52d017904de051840e826b1acc269816e82630aac08a85c106960ca418e81351dbe20f44f586950ce62e443fb4123908a040c00d804107c2214c14a81b119ce10da073c0e7035a1e5c0518b831902006c1be882681cf040c3da867d0c8e04c41c7838900821e5c00d885305d60a54073812303c904c633c86e10ce61aac08187b5109606b43cb813106fa006c02082eb10a6039c359811d0b7a134c0ca885082631e5c42588270206028c5c388510ce61aac33e86470d66134c03e8853052a0b4c1cf81238fee16f40cf8115054e044204cc0a5018a38645d283fd0c720f0404c41038002202207dc37d0035038e1c4801a816b171c091406f800201ba020c01b016a0aac071804101f629bc0a2868d03161014286851f1412153c41788391b7a208a07dc0410ab203ec07187f281f72d1c020c0411bd9038e16a842f012d02f661580c6815f2b94045c0010fd101c624883e700c2090407d8a450baa1982020cae505aa022c0578071016a08e402d804080e32f64000858d00b602f43ce825510da01c444640bd80020aac09d80a1031605542c6858b00b602f41288d6e817b0aac5d883d315f214ec06340af97b216343f9408b81160aac4fb850d003602d45728dfb0d361ac46e187f48117022c155816d1762147c54d81ce8117106400d808b08661a543508655015e02d41408241057102be0008673015e14345c1809d15f61fa2057c0011aae1fa2045c37b147a1fba00dc01b1c3502260bf8e4a80db))) (q (ReplayFast.packedGroup 6 0x345a00ec1b5008e00743f980010b8e04544118afb054e02a40418d671dbe20e200ec001109200140238051104603bc04685dc800b0014056802101fa011c05781b90039008607e80010372016c06f802301d2048c01a8519063a029430486390c7a19e437284d106a9001609980fc800300840238025035203ec1b58001000a14346e186ab0d6a19cc31786651d6a04aa002c00101e200941b580fb03520084039804701de26c400280710c5a2ec43d64073802634044d84021804a06a407d836b004203c4043800100b6340400980ef00e60a04090407381de048c09b80e900c2300405f400b8a5a002a01ac03502f1019629680b8802714b4009404d81ce05e2024c0c302f1011629680fe808706340bc4031806205e201fc52d015500f67998178807714b4767402f8a3e05e2015c4af02f1008603f802105da044c000802b070606aa015c001004201fc0aa805908d600ac07d81aa80572c740bc4021804200960d58000804300041c180fb06d605e4010802500b6011c248802b00f633a4225845108fa00ba015c38301f600041b58021004a02f405940258026149c03088a8804300842698057070605e41b580fb000200ac02383e70922198429b81230d6a09040d6402180fe000c07580fb000205bc012842300fe000c191838306d60082012c193022500860778179008a009409b802b008e1244010402b80b607fa012c17911e60094248803b0a4d009647a88f30a5e23da010c2810201002e2e68179033602dc5af8613026a0122000c00b033e05e4021819d0056034406980cd0042000c012803d092a01640a980f1007e059c00080c7027900060218000807f03bc09f817902be03cc09c82810a5e175c0d0812301fa316c04d80a500ca02b201ec00b13510096021802b033e05e400580d30042000c06b8143033a01345af80d10226061c01e84d3004a05e201ec0ef09221254079804700b2092401cc28101150086068819f0189002e0ce819f0042134c0bc848f008600ac0c3800b004b03bc29b86ab0d6a19cc546807319e603f44178e15023a15d43d8810f109100860cf819d004a02440af8bf50226000c5f0802b01e200e46088020807303bc235804702fa33a42aa8a6503220e8400989dc804b123c0cf8179033a00ac021801101de136c29b86ab0d6a19cc0398cf3105e06cc1758515069a0fdc3564021802626c2005c47d11a1001628a81228007000c00280e3012e03ec0ae800b01420084237807700720ba4682807908422872010c0050016000c071804f0042147400985270242251c10789ae8043000c002809701420624212804f01f6002c2f280210262041c08a892c804300e468280791b61006e14987a4800b06ac00580d10006023c015803f019a058400d817b022604fc083804d16be065400989d91152258447b802511d5000e00580bb01a2044c03a803d030211bc0bf8107019a0014001803f0b8e10a409381fb04d6021409e4003801602ec068811300ea008400180cd01a6001429681970286013409e8afb02d205c40b98479129626a42308b810c86192424c8591025102ee00281aa8143002c0c0811e80eb11bc0db402580ea009203dc8e711e602ec452400580160604002811f01a2044a002c033001606040028179059a134c237818502fe00f42948a3f008e153c05040378a2603a2019c07b02f2001601b83770706002c08f82e1030a000c0028039006602c46ef411f8226047c01c81b0808b0114058412b929a048a050c49118323b1a03dc52d00160604050846f0226047c01c807b1a0a00fa050c185007201da01fc0d1022611bc03b400b859a11dc01f800b014204ac0c2838300860dac0bc83bf01de0a0409183e900c20bac47e412b8142002c07780fb01c6013c04b8179077e0a0406f8765024502860d5812b001603bc23b81470056067c0ce817900d20a0407e81230832145462d80a5015a0284000412b8356002c077803f08ee0b340c2808f02c205e4034828101fa037c09183e5196a13643368198813705e4293809a81ab058c0b2820701aa04ac1128150801703c400541bb80120532016c0e302f1005600a8a39005906e61bb817882cf11c40b381c0836f0cec0c241b595ca1fca0d9c28301f906c603d8d04829305240bc41af84920c2a020ce2d1a6a078c02041ad8c5e199418241a9870605e20d3c08f02f1068e01b8178817302e473340b1817202c20b7c0b912b104be05c812e826302e4098402b82de00aa0b0c1610055023e047802a81230244015419f870e00aa0cec36f00550336066802a81a3034401540c9819200aa069c0d3005504ce099802a814f029c01540a9815200aa065c0cb005501ae008806a818b00440624065822a01920ccc41716ad06560088286831f093c0e04019802200620b3c01102cd023620b808c81d70044075418d8022101a03fc01100fd00b6008802c8313004418f418780220b720c1c01105cd05fe17b82e282fb0bdc25c401b8622006a0bdc313003505be1c0801a82c30dd400d415d861e006a0acc2ef0035055e1fa801a829b00440c3414b850601a2041c40b081a020c08841198b8e33dc294803d02f903de1bc813081e3004416c40998962006a04bc01b071600aa029c425002206240bc401980120062021c385005500de1c7802a806b16f42df80ef0022) (q (ReplayFast.packedGroup 6 0x2bec00480cc802f2b9400585c1002e0a4400d860f00f60d7c5bf401781262682002c0170009007600e80048037006c002400b801603ba000c0910001007e11b8004803300141988000802b388c002401380a60002008c04d0001003e6a68004801b002404b400b80d20a040024009801200160028010800f07a40ba85b109a6123c0184005800200140d580fd027a0f9466386950ce60094000809d015201d40914005800a048c2ff801f015a04cc03c8012800b00142ff8037136100162ff81090076009409840018056005400080070032025401380470482005407785c1001602140108023055a2fb4286800f0086123c2698afb019e05b40638067001a029c05482210009009e00a80ef1d82001a00cc00b010a0f9411b80168017001c00a80010265001e045800b001202140768027012a001c02380190045009e00a801d01dd006600a80ef003203dc02c80330096025a005c0230116020c0054017807a0a54036401580460054045802b15ca0254140806a802b00ac004813301120212008c0af01d1002600480ef002206ac11b82810572193421e8a771642021c077828100b600fc42080550bb61084022854f022e329a004c011004206ac0018cf70ba6000400a8009005e016400c89b90fe100260d5801107e600542478009002e043401385b10b8a060c12e4017802200840d5800319ee03940048015091e0fcc2128029020a015c09885d30002016c2a785630aba04940a685830b72005c3f881fb042e2bec01d848c80530f240ac85630aba06ea008c1ab008e09041f580290022005402381ab005a004e0278013008226c2014c047048206ac01080ef050216ec15c864d0c9e29dc0f5804901ba00d40018c0c802b06ac00a815b01dd00560d58021084a171c01483f3001204c405a810d022a11b40c4855d04ba014400a805d025a10441ab808e80bb04542e381110216030403b8bca80a3002421285c7021a157405a846d029a04c408a83f3054e03d4006805d082100a60d5801d0ba600042e38425008e09040148577078215e463b8a5500a21ee441b811515f603d41b0831509d100a60238241035601846a686c30d6200a40278012803b109402d8ae5008e01c403783eb003601f2008c07d052204ec06c400f9d221a6c35886990d220f8c04680290b3e1664269850d0aee15e42a78611004e00fa005cae501290006007800b01de000400880030046161467b803502ae007402c8249013216e200ec23f00be0204042400b801e007401140058016001201bc03700090006000806500090256000882a8027004c002407d80fa0012048c1030009012e0258004811f0004648408d83ae0012022c00500020112045c0010f55021e0d2800480bb000402e40858002208a041ce51000900fe000803f000901ee0a2800480f30f6c002407780020d6a03ac861000901ce665800480e30004560406b8aa20012031c6f50009018625d800480a7185c002403b80760012028c775000901361e38004809337940024043996e0012020cd01000900f6289800480731444002403580022082019c001103d00c62988004805f1254002402d89220012015c00101bd00a629a8004803b000400e80290f56000402d82a701de20ac08c814f153100a6077801900b1007608d809f05260834030804f01663092007c047000203bc3f6800f168e001c415400f801e00140008ae51aca217a007c0011aa22b9441540079aca0016003808b0002001c06f801d02460c7400780e9000a04dc28c8e8f0c3a11a407e8035005a2ecc031857900b200f4023401d800a06e40d54007800e06ac0024007800200140dc800f000e20dc051882b005a2c6c60a4007800a00c40778049005a04c400380210065001e0dc8005181a197c529828101622b84003400f803a00145bf816d018e0aac5d8818b17a6068401780b1001e351200ec01d025e001200ec05315ca03bc00281b9054a02cc01c80f8800f2bec3f74005800a10bc00e80c9000e2bec09e401d803a001e003808a803b0074003804700562b94014402b8a9e15542ab80ef100610a402140298002011c00380e9000a037c20b83e3086a1a643488141188d00760008041000e037c014813f003a001401582490286066c0aa815301aa069c36581e10a9e118c40140418002001c06f8005085e01340b580e9027a2bec054809d008101360008005000e037c20b804707c610d434a8673009a2bec0a481a7015a1af4091404d800a001c000809d01be10bc09e80db187a02a4074804188d2048a014c0cb000e0014217813d004b2bec045401d803a00040148001002202540c780d102ed0086008814b01dd001e00080250fda00140038047004a01bc0d38cf10d2a19cc0208005085e0084012813d0ff601343f74021800a00940d38023004205243f7402199e21a5433985ff0042305a012c005085e04f40668afa804700043f6400780020014217800701de392c09e86951d662a34011882b052a16fc3f68cfd00a1008e002842f027a3acc011802500a30014217813d1d66001c0778afb015206fc41b4025885e001c07781bf0ff5008e002842f000e03bc72586950ce604f4759831d034e34d469d809d15f6008628c87fa800b068c002401d800201ac0bb4005827a1fcc00e8eb31092001c07785bf000a2bec054882f0502) (ReplayFast.packedGroup 3 0x400680048003007c00d8013000200b42bc800f0d761a440318dbf0f59000603f801f0036002c023800319ee001c3d787ad01c20002003c07f003e002c023800319ee001c00c882c800f002403f8005002e002c00980ed008e000c67b80d1027e034c1f983e91ede00e400880b50cba189c3558577031201cc003801500b206bc3f840138016001400d807f0026011c02d80030f7233dc00c88408027007c00e8012803f00240848004803b001400e800a8037001400481328027004c41b4017800a109400540058042005c1f2801f0009005e00d80170ff500863f9801b827a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23290 : (runProg 6 (evenMask 217) (s23290,get4 s23290 0) p23290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s23290 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5150 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u26 Z1318 26),(R u45 Z2311 45),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z6781 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u26 Z1532 26),(R u113 Z2604 113),Z3708⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z7200,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R Z1858 u40 40),Z2781,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1003,(R (R Z7638 u24 24) u88 88),Z1003,Z1003⟩,(R u104 Z2088 104),(R u107 Z3031 107),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5166 u14 14) u78 78),Z35,Z35⟩,Z1394,(R u109 Z2356 109),Z3395⟩,⟨⟨Z309,(R (R Z6862 u64 64) u128 128),Z309,Z309⟩,Z1604,Z2662,Z3764⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z7247 u64 64) u128 128),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R u109 Z1924 109),Z2834,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2177 u41 41),(R Z3078 u64 64),(R (R Z5057 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5182 u14 14) u78 78),Z87,Z87⟩,(R u12 Z1432 12),(R u113 Z2506 113),Z3491⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z6947 u24 24) u88 88),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u80 Z1663 80),(R u113 Z2708 113),Z3861⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z7426 u24 24) u88 88),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,(R u104 Z1985 104),Z2893,Z4232⟩,⟨⟨Z1128,Z7744,Z1128,Z1128⟩,(R u43 Z2222 43),(R u109 Z3134 109),(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5373,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u93 Z1497 93),(R u49 Z2526 49),Z3654⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z7005,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,Z1777,Z2754,Z3884⟩,⟨⟨(R Z934 u90 90),(R (R Z7487 u64 64) u128 128),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2035,Z2978,(R Z4508 u27 27)⟩,⟨(R u23 Z1166 23),(R u43 Z2247 43),Z3183,(R (R Z5098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5154 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z1322 26),(R u109 Z2317 109),(R Z3237 u47 47)⟩,⟨⟨Z263,(R (R Z6806 u24 24) u88 88),Z263,Z263⟩,(R u93 Z1549 93),(R u113 Z2616 113),Z3715⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z7227 u24 24) u88 88),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u104 Z1864 104),Z2785,(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R Z1010 u24 24),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u104 Z2092 104),(R u107 Z3041 107),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5170 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1408,(R u109 Z2361 109),Z3433⟩,⟨⟨Z335,(R (R Z6882 u64 64) u128 128),Z335,Z335⟩,(R u93 Z1611 93),Z2668,Z3800⟩,⟨⟨(R u80 Z753 80),Z7255,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1943,(R Z2838 u87 87),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1100,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z1100,Z1100⟩,Z2197,Z3092,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5186 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1448,(R u113 Z2510 113),Z3613⟩,⟨⟨(R u80 Z381 80),(R (R Z6972 u24 24) u88 88),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2718 113),Z3866⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7432 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1994,(R u113 Z2934 113),Z4252⟩,⟨⟨Z1138,(R (R Z7765 u64 64) u128 128),Z1138,Z1138⟩,(R u107 Z2228 107),(R u109 Z3143 109),(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,Z5494,Z180,Z180⟩,(R u93 Z1501 93),(R u113 Z2551 113),Z3671⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z7033 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z1782,Z2768,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R Z983 u87 87),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u104 Z2076 104),Z2989,Z4592⟩,⟨(R u93 Z1292 93),(R u43 (R u12 Z2251 12) 43),Z3193,(R (R (R Z5128 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5158 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z1326 26),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z289,(R (R Z6821 u24 24) u88 88),Z289,Z289⟩,Z1572,Z2645,Z3735⟩,⟨⟨(R u109 Z657 109),(R (R Z7231 u24 24) u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u104 Z1875 104),Z2795,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z1030,(R (R Z7649 u24 24) u88 88),Z1030,Z1030⟩,(R u104 Z2096 104),Z3052,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5174 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1412,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3439⟩,⟨⟨(R Z349 u87 87),Z6907,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1625,Z2674,Z3829⟩,⟨⟨(R u80 Z811 80),(R (R Z7271 u64 64) u128 128),(R u80 Z811 80),(R u80 Z811 80)⟩,(R Z1969 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1104,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z1104,Z1104⟩,(R Z2202 u105 105),(R Z3099 u128 128),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5190 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1462 u76 76) u90 90),(R u113 Z2514 113),Z3617⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z6978 u24 24) u88 88),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,Z1743,Z2731,Z3875⟩,⟨⟨Z906,(R (R Z7443 u64 64) u128 128),Z906,Z906⟩,(R (R Z2020 u40 40) u47 47),(R u26 Z2953 26),Z4312⟩,⟨⟨(R Z1142 u88 88),(R (R Z7793 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2239 107),(R u109 (R u93 Z3151 93) 109),(R (R Z5087 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z5828,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u93 Z1513 93),(R u113 Z2555 113),Z3679⟩,⟨⟨(R u107 Z554 107),(R (R Z7144 u64 64) u128 128),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u107 Z1819 107),Z2772,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R Z988 u87 87),(R (R Z7571 u24 24) u88 88),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u104 Z2080 104),(R Z2996 u90 90),Z4648⟩,⟨(R u26 Z1309 26),(R u107 Z2271 107),Z3204,(R (R (R Z5132 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5162 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1389,(R u45 Z2332 45),Z3339⟩,⟨⟨(R Z298 u78 78),(R (R Z6838 u64 64) u128 128),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u23 Z1592 23),Z2650,Z3760⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7236 u24 24) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1887,(R u23 Z2807 23),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7656 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u104 Z2101 104),(R Z3074 u64 64),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5178 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z1426 26),(R u104 (R u80 Z2476 80) 104),Z3464⟩,⟨⟨Z353,Z6935,Z353,Z353⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),Z2679,Z3854⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z7411 u24 24) u88 88),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,Z1979,(R u104 Z2869 104),(R Z4208 u27 27)⟩,⟨⟨Z1114,(R (R Z7704 u64 64) u128 128),Z1114,Z1114⟩,(R Z2206 u105 105),(R Z3103 u128 128),(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5214,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u93 Z1493 93),(R u113 Z2518 113),Z3633⟩,⟨⟨(R u65 Z440 65),Z6990,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1771,Z2748,Z3880⟩,⟨⟨(R Z930 u90 90),Z7459,(R Z930 u90 90),(R Z930 u90 90)⟩,(R u104 Z2025 104),(R u26 Z2964 26),(R Z4500 u27 27)⟩,⟨⟨(R Z1147 u88 88),(R (R Z7847 u64 64) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2243 43),(R Z3179 u64 64),(R (R Z5094 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6719 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u93 Z1517 93),Z2575,Z3684⟩,⟨⟨(R Z559 u76 76),(R (R Z7190 u24 24) u88 88),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1840,Z2776,(R (R (R Z4144 u14 14) u27 27) u78 78)⟩,⟨⟨Z993,(R (R Z7596 u64 64) u128 128),Z993,Z993⟩,(R u104 Z2084 104),(R u43 Z3005 43),Z4708⟩,⟨(R u26 Z1313 26),(R u45 Z2300 45),(R Z3208 u128 128),(R (R (R Z5136 u14 14) u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5151 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z1319 26),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z6792 u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1534,(R u113 Z2605 113),Z3710⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z7201 u64 64) u128 128),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R Z1859 u40 40),Z2782,(R (R Z4157 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R Z7639 u24 24) u88 88),Z1004,Z1004⟩,(R u104 Z2089 104),(R u107 Z3033 107),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5167 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1395,(R u109 Z2357 109),Z3397⟩,⟨⟨(R u23 Z310 23),(R (R Z6868 u64 64) u128 128),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1605,Z2663,Z3765⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z7248,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R u109 Z1925 109),(R Z2835 u87 87),(R (R Z4177 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7669 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2178 u41 41),Z3080,(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5183 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u12 Z1433 12),(R u113 Z2507 113),Z3496⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z6959 u24 24) u88 88),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R Z1673 u88 88) u128 128),(R u113 Z2712 113),Z3862⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z7429 u24 24) u88 88),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,Z1986,(R u113 Z2921 113),Z4240⟩,⟨⟨Z1129,Z7745,Z1129,Z1129⟩,(R u43 Z2223 43),(R u109 Z3137 109),(R (R Z5080 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z5379,Z160,Z160⟩,(R u93 Z1498 93),(R u49 Z2532 49),Z3656⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z7008 u64 64) u128 128),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1778,Z2762,Z3885⟩,⟨⟨Z970,(R (R Z7488 u64 64) u128 128),Z970,Z970⟩,Z2038,Z2983,(R Z4512 u27 27)⟩,⟨(R u23 Z1168 23),(R u43 Z2248 43),(R Z3184 u64 64),(R (R Z5099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5155 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z1323 26),(R u109 Z2325 109),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z268 u14 14),(R (R Z6818 u24 24) u88 88),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u93 Z1554 93),(R u113 Z2617 113),Z3716⟩,⟨⟨Z618,(R (R Z7228 u24 24) u88 88),Z618,Z618⟩,Z1866,Z2786,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z1019,(R (R Z7643 u24 24) u88 88),Z1019,Z1019⟩,(R u104 Z2093 104),(R u107 Z3042 107),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5171 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1409,(R u109 Z2363 109),Z3434⟩,⟨⟨Z344,(R (R Z6883 u64 64) u128 128),Z344,Z344⟩,(R u93 Z1614 93),Z2669,Z3826⟩,⟨⟨(R u80 Z755 80),(R (R Z7256 u64 64) u128 128),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1962,(R Z2839 u87 87),(R (R Z4181 u14 14) u78 78)⟩,⟨⟨Z1101,(R (R Z7683 u24 24) u88 88),Z1101,Z1101⟩,Z2198,Z3093,(R (R Z5065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5187 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1457,(R u113 Z2511 113),Z3614⟩,⟨⟨(R u80 Z384 80),(R (R Z6973 u24 24) u88 88),(R u80 Z384 80),(R u80 Z384 80)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2719 113),Z3868⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1996,(R u113 Z2937 113),(R Z4266 u27 27)⟩,⟨⟨Z1139,(R (R Z7768 u64 64) u128 128),Z1139,Z1139⟩,(R u107 Z2229 107),(R u109 Z3145 109),(R (R Z5084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5499,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u93 Z1503 93),(R u113 Z2552 113),Z3672⟩,⟨⟨Z512,(R (R Z7035 u64 64) u128 128),Z512,Z512⟩,(R u43 Z1789 43),Z2769,Z3988⟩,⟨⟨(R Z984 u87 87),(R (R Z7567 u24 24) u88 88),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u104 Z2077 104),Z2993,Z4620⟩,⟨(R u93 Z1293 93),(R u43 (R u12 Z2252 12) 43),Z3201,(R (R (R Z5129 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5159 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u26 Z1327 26),Z2329,(R Z3263 u111 111)⟩,⟨⟨(R Z294 u78 78),(R (R Z6824 u24 24) u88 88),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u23 Z1580 23),Z2646,Z3756⟩,⟨⟨(R u109 Z659 109),(R (R Z7233 u24 24) u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u104 Z1876 104),(R u23 Z2796 23),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨Z1031,(R (R Z7650 u24 24) u88 88),Z1031,Z1031⟩,(R u104 Z2097 104),Z3061,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5175 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1413,(R (R (R Z2457 u16 16) u40 40) u47 47),Z3460⟩,⟨⟨(R Z350 u87 87),Z6915,(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1648 u16 16) u64 64),Z2675,Z3830⟩,⟨⟨(R u80 Z812 80),(R (R Z7277 u64 64) u128 128),(R u80 Z812 80),(R u80 Z812 80)⟩,(R u104 Z1970 104),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z1105,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z1105,Z1105⟩,(R Z2203 u105 105),(R Z3100 u128 128),(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5191 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1463 u76 76) u90 90),(R u113 Z2515 113),Z3618⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z6980 u24 24) u88 88),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,Z1754,Z2734,Z3876⟩,⟨⟨Z921,Z7444,Z921,Z921⟩,(R (R Z2021 u40 40) u47 47),Z2958,(R Z4476 u27 27)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7795 u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u107 Z2240 107),Z3158,(R (R (R Z5090 u14 14) u27 27) u78 78)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5830,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u93 Z1514 93),(R u113 Z2556 113),Z3680⟩,⟨⟨(R u107 Z556 107),(R (R Z7166 u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1827 107),Z2773,(R (R Z4126 u14 14) u78 78)⟩,⟨⟨Z989,(R (R Z7574 u24 24) u88 88),Z989,Z989⟩,(R u104 Z2081 104),(R Z2997 u90 90),Z4684⟩,⟨(R u26 Z1310 26),(R u107 Z2274 107),(R Z3205 u128 128),(R (R (R Z5133 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5163 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1390,(R u45 Z2334 45),Z3375⟩,⟨⟨(R Z299 u78 78),Z6844,(R Z299 u78 78),(R Z299 u78 78)⟩,(R u93 Z1599 93),Z2653,Z3761⟩,⟨⟨Z724,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z724,Z724⟩,Z1890,Z2815,(R (R Z4173 u14 14) u78 78)⟩,⟨⟨(R Z1040 u88 88),(R (R Z7658 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2155,(R Z3075 u64 64),(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5179 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 (R u12 Z1427 12) 26),(R u104 (R u80 Z2479 80) 104),Z3465⟩,⟨⟨Z354,Z6936,Z354,Z354⟩,Z1652,Z2680,Z3858⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z7423 u24 24) u88 88),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,(R u104 Z1981 104),(R u104 Z2872 104),Z4216⟩,⟨⟨Z1115,(R (R Z7732 u64 64) u128 128),Z1115,Z1115⟩,(R u43 Z2212 43),(R Z3104 u128 128),(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5215,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u93 Z1494 93),(R u113 Z2519 113),Z3641⟩,⟨⟨(R u65 Z446 65),(R (R Z6991 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1772,Z2749,Z3881⟩,⟨⟨(R Z931 u90 90),(R (R Z7460 u64 64) u128 128),(R Z931 u90 90),(R Z931 u90 90)⟩,(R u104 Z2026 104),(R u26 Z2965 26),(R Z4502 u27 27)⟩,⟨⟨(R u23 Z1159 23),(R (R Z7851 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u43 Z2244 43),(R Z3180 u64 64),(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6730 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1518 93),(R u49 Z2576 49),Z3686⟩,⟨⟨(R u12 Z573 12),Z7191,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1841,Z2778,(R (R Z4150 u14 14) u78 78)⟩,⟨⟨Z997,(R (R Z7604 u64 64) u128 128),Z997,Z997⟩,(R u104 Z2085 104),(R u43 Z3011 43),Z4720⟩,⟨(R u26 Z1315 26),(R u45 Z2301 45),Z3209,(R (R (R Z5137 u14 14) u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5152 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u26 Z1320 26),(R u109 Z2315 109),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z244,(R (R Z6794 u24 24) u88 88),Z244,Z244⟩,(R u26 Z1537 26),(R u113 Z2613 113),Z3712⟩,⟨⟨(R u12 Z589 12),(R (R Z7215 u24 24) u88 88),(R u12 Z589 12),(R u12 Z589 12)⟩,(R Z1862 u40 40),Z2783,(R (R Z4158 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R Z7640 u24 24) u88 88),Z1005,Z1005⟩,(R u104 Z2090 104),(R u107 Z3035 107),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5168 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1397,(R u109 Z2358 109),Z3399⟩,⟨⟨(R u23 Z320 23),(R (R Z6877 u64 64) u128 128),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1608,Z2664,Z3773⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z7252,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R u109 Z1930 109),(R Z2836 u87 87),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2179 u41 41),Z3082,(R (R (R Z5061 u14 14) u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5184 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1444,(R u113 Z2508 113),Z3510⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z6970 u64 64) u128 128),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2713 113),Z3863⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7430 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1988,(R u113 Z2924 113),Z4246⟩,⟨⟨Z1130,(R (R Z7753 u64 64) u128 128),Z1130,Z1130⟩,(R u43 Z2224 43),(R u109 Z3139 109),(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5483,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u93 Z1499 93),(R u113 Z2549 113),Z3658⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z7015 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1779,Z2763,Z3886⟩,⟨⟨Z971,(R (R Z7502 u24 24) u88 88),Z971,Z971⟩,Z2041,Z2984,Z4560⟩,⟨(R (R u23 Z1172 23) u24 24),(R u43 (R u12 Z2249 12) 43),Z3189,(R (R Z5100 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5156 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u26 Z1324 26),(R u109 Z2326 109),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z277,(R (R Z6819 u24 24) u88 88),Z277,Z277⟩,Z1560,Z2626,Z3719⟩,⟨⟨(R u45 Z631 45),(R (R Z7229 u24 24) u88 88),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u104 Z1870 104),Z2787,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1025,(R (R Z7647 u24 24) u88 88),Z1025,Z1025⟩,(R u104 Z2094 104),(R u107 Z3044 107),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5172 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1410,(R Z2381 u78 78),Z3436⟩,⟨⟨(R Z347 u87 87),(R (R Z6905 u24 24) u88 88),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1617,Z2671,Z3827⟩,⟨⟨(R u80 Z756 80),Z7263,(R u80 Z756 80),(R u80 Z756 80)⟩,(R Z1964 u40 40),Z2840,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1102,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z1102,Z1102⟩,Z2200,Z3094,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5188 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1460 u76 76) u90 90),(R u113 Z2512 113),Z3615⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z6975 u24 24) u88 88),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,Z1731,(R u113 Z2720 113),Z3873⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2017 u40 40) u47 47),(R Z2942 u105 105),(R Z4268 u27 27)⟩,⟨⟨Z1140,(R (R Z7775 u64 64) u128 128),Z1140,Z1140⟩,(R u107 Z2230 107),(R u109 (R u93 Z3147 93) 109),(R (R Z5085 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5669 u27 27),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u93 Z1506 93),(R u113 Z2553 113),Z3675⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z7036 u64 64) u128 128),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,(R u107 Z1815 107),Z2770,Z4048⟩,⟨⟨(R Z985 u87 87),(R (R Z7568 u24 24) u88 88),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u104 Z2078 104),(R Z2994 u90 90),Z4636⟩,⟨(R u93 Z1299 93),(R u107 Z2269 107),Z3202,(R (R (R Z5130 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5160 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1387,(R u45 Z2330 45),Z3325⟩,⟨⟨(R Z295 u78 78),(R (R Z6825 u24 24) u88 88),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u23 Z1581 23),Z2647,Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7234 u24 24) u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1877,(R u23 Z2797 23),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u104 Z2098 104),Z3067,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5176 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z1424 26),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3462⟩,⟨⟨(R Z351 u87 87),(R (R Z6916 u64 64) u128 128),(R Z351 u87 87),(R Z351 u87 87)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2676,Z3831⟩,⟨⟨(R u80 Z813 80),(R (R Z7292 u64 64) u128 128),(R u80 Z813 80),(R u80 Z813 80)⟩,(R u104 Z1972 104),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z1112,Z7695,Z1112,Z1112⟩,(R Z2204 u105 105),(R Z3101 u128 128),(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5192 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1464 u76 76),(R u113 Z2516 113),Z3619⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1756,Z2742,Z3877⟩,⟨⟨Z922,Z7451,Z922,Z922⟩,(R Z2022 u47 47),(R u26 Z2959 26),(R Z4484 u27 27)⟩,⟨⟨(R Z1144 u88 88),(R (R Z7796 u64 64) u128 128),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3176,(R (R Z5092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5864,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1515 93),(R u113 Z2557 113),Z3682⟩,⟨⟨(R u107 Z557 107),(R (R Z7169 u64 64) u128 128),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1833,Z2774,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z991,(R (R Z7576 u24 24) u88 88),Z991,Z991⟩,(R u104 Z2082 104),(R Z2998 u90 90),Z4688⟩,⟨(R u26 Z1311 26),(R u107 Z2276 107),(R Z3206 u128 128),(R (R (R Z5134 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5164 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,(R u45 Z2335 45),Z3392⟩,⟨⟨Z300,(R (R Z6847 u64 64) u128 128),Z300,Z300⟩,(R u93 Z1601 93),Z2654,Z3762⟩,⟨⟨Z736,Z7238,Z736,Z736⟩,(R u45 Z1892 45),Z2818,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R Z1041 u88 88),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2175,Z3076,Z4789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5180 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 (R u12 Z1429 12) 26),(R u49 Z2490 49),Z3467⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z6944,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u80 Z1654 80),(R u49 Z2682 49),Z3859⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z7424 u24 24) u88 88),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,(R u104 Z1982 104),(R u104 Z2878 104),Z4220⟩,⟨⟨Z1126,Z7739,Z1126,Z1126⟩,(R u43 Z2213 43),Z3105,(R (R (R Z5076 u14 14) u27 27) u78 78)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5218,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u93 Z1495 93),(R u113 Z2521 113),Z3652⟩,⟨⟨Z459,Z6999,Z459,Z459⟩,Z1774,Z2750,Z3882⟩,⟨⟨Z932,(R (R Z7467 u64 64) u128 128),Z932,Z932⟩,(R u104 Z2028 104),Z2973,(R Z4504 u27 27)⟩,⟨⟨(R u23 Z1162 23),(R (R Z7852 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u43 Z2245 43),(R Z3181 u64 64),(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6745,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1519,(R u113 Z2602 113),Z3688⟩,⟨⟨(R u12 Z579 12),Z7192,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1847,Z2779,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z998,(R (R Z7629 u64 64) u128 128),Z998,Z998⟩,(R u104 Z2086 104),(R u43 Z3016 43),Z4724⟩,⟨(R u26 Z1316 26),(R u45 Z2309 45),(R Z3210 u128 128),(R (R Z5148 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5153 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z1321 26),(R u109 Z2316 109),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z247,(R (R Z6805 u64 64) u128 128),Z247,Z247⟩,(R u93 Z1547 93),(R u113 Z2614 113),Z3713⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z7223,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R Z1863 u40 40),Z2784,(R (R Z4159 u14 14) u78 78)⟩,⟨⟨Z1009,(R (R Z7641 u24 24) u88 88),Z1009,Z1009⟩,(R u104 Z2091 104),(R u107 Z3037 107),(R (R (R Z4756 u14 14) u27 27) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5169 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1407,(R u109 Z2360 109),Z3432⟩,⟨⟨Z331,(R (R Z6880 u64 64) u128 128),Z331,Z331⟩,(R u93 Z1610 93),Z2665,Z3794⟩,⟨⟨(R Z750 u47 47),Z7253,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1939,(R Z2837 u87 87),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z7678 u24 24) u88 88),Z1095,Z1095⟩,Z2195,Z3087,(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5185 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1446,(R u113 Z2509 113),Z3543⟩,⟨⟨Z380,(R (R Z6971 u24 24) u88 88),Z380,Z380⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2714 113),Z3864⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7431 u24 24) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1989,(R u113 Z2928 113),Z4248⟩,⟨⟨Z1131,(R (R Z7762 u64 64) u128 128),Z1131,Z1131⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R u109 (R u93 Z3141 93) 109),(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨Z174,Z5490,Z174,Z174⟩,(R u93 Z1500 93),(R u113 Z2550 113),Z3660⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7030 u64 64) u128 128),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1780,Z2764,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z982,(R (R Z7507 u24 24) u88 88),Z982,Z982⟩,(R Z2048 u111 111),Z2986,Z4588⟩,⟨Z1254,(R u43 Z2250 43),Z3191,(R (R Z5101 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5157 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z1325 26),(R u109 Z2327 109),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z286,(R (R Z6820 u24 24) u88 88),Z286,Z286⟩,(R (R Z1571 u78 78) u90 90),Z2628,Z3722⟩,⟨⟨(R u45 Z633 45),(R (R Z7230 u24 24) u88 88),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u104 Z1874 104),Z2789,(R (R Z4165 u14 14) u78 78)⟩,⟨⟨Z1029,(R (R Z7648 u24 24) u88 88),Z1029,Z1029⟩,(R u104 Z2095 104),(R u107 Z3045 107),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5173 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1411,Z2435,Z3437⟩,⟨⟨Z348,Z6906,Z348,Z348⟩,(R Z1623 u87 87),Z2672,Z3828⟩,⟨⟨(R Z776 u111 111),(R (R Z7264 u64 64) u128 128),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z1967 u40 40),Z2841,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z1103,(R (R Z7685 u24 24) u88 88),Z1103,Z1103⟩,Z2201,Z3098,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5189 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1461 u90 90),(R u113 Z2513 113),Z3616⟩,⟨⟨(R u80 Z390 80),(R (R Z6977 u24 24) u88 88),(R u80 Z390 80),(R u80 Z390 80)⟩,Z1742,(R u113 Z2726 113),Z3874⟩,⟨⟨(R u26 Z894 26),Z7442,(R u26 Z894 26),(R u26 Z894 26)⟩,(R (R Z2018 u40 40) u47 47),Z2946,Z4280⟩,⟨⟨Z1141,(R (R Z7790 u64 64) u128 128),Z1141,Z1141⟩,(R u107 Z2238 107),(R u109 (R u93 Z3150 93) 109),(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5685 u27 27),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u93 Z1507 93),(R u113 Z2554 113),Z3677⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1818 107),Z2771,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z986,(R (R Z7569 u24 24) u88 88),Z986,Z986⟩,(R u104 Z2079 104),(R Z2995 u90 90),Z4644⟩,⟨(R Z1304 u90 90),(R u107 Z2270 107),Z3203,(R (R (R Z5131 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5161 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1388,(R u45 Z2331 45),Z3337⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1582,Z2648,Z3759⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7235 u24 24) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u104 Z1882 104),(R u23 Z2802 23),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7653 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u104 Z2099 104),(R Z3073 u64 64),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5177 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 (R u12 Z1425 12) 26),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3463⟩,⟨⟨(R Z352 u87 87),(R (R Z6934 u24 24) u88 88),(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2677,Z3832⟩,⟨⟨(R u80 Z823 80),(R (R Z7399 u24 24) u88 88),(R u80 Z823 80),(R u80 Z823 80)⟩,Z1975,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4206 u27 27)⟩,⟨⟨Z1113,(R (R Z7696 u64 64) u128 128),Z1113,Z1113⟩,(R Z2205 u105 105),Z3102,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5210 u27 27),Z141,Z141⟩,(R (R Z1465 u76 76) u90 90),(R u113 Z2517 113),Z3620⟩,⟨⟨(R u65 Z437 65),Z6982,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1768,Z2746,Z3878⟩,⟨⟨Z925,(R (R Z7452 u64 64) u128 128),Z925,Z925⟩,(R u104 Z2023 104),(R u26 Z2962 26),(R Z4496 u27 27)⟩,⟨⟨(R Z1145 u88 88),(R (R Z7817 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2242,Z3178,(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6716,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1516 93),(R u113 Z2558 113),Z3683⟩,⟨⟨(R u107 Z558 107),(R (R Z7171 u64 64) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1837,Z2775,(R (R (R Z4142 u14 14) u27 27) u78 78)⟩,⟨⟨Z992,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z992,Z992⟩,(R u104 Z2083 104),Z2999,Z4704⟩,⟨(R u26 Z1312 26),(R u45 Z2299 45),(R Z3207 u128 128),(R (R (R Z5135 u14 14) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5165 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1393,(R u45 Z2337 45),Z3394⟩,⟨⟨(R u23 Z308 23),(R (R Z6855 u64 64) u128 128),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u93 Z1602 93),Z2659,Z3763⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z7246,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u109 Z1918 109),Z2821,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z7664 u24 24) u88 88),Z1042,Z1042⟩,(R Z2176 u41 41),(R Z3077 u64 64),Z4859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5181 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u12 Z1430 12),(R u49 Z2505 49),Z3488⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z6945 u64 64) u128 128),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u80 Z1657 80),(R u49 Z2694 49),Z3860⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z7425 u24 24) u88 88),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u104 Z1983 104),(R (R Z2888 u88 88) u128 128),Z4224⟩,⟨⟨Z1127,(R (R Z7740 u64 64) u128 128),Z1127,Z1127⟩,(R u43 Z2214 43),(R u45 Z3108 45),(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5291,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u93 Z1496 93),(R u49 Z2525 49),Z3653⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z7000 u64 64) u128 128),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,Z1775,Z2751,Z3883⟩,⟨⟨(R Z933 u90 90),(R (R Z7485 u64 64) u128 128),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u104 Z2032 104),Z2975,(R Z4506 u27 27)⟩,⟨(R u23 Z1163 23),(R u43 (R u12 Z2246 12) 43),(R Z3182 u64 64),(R (R Z5097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6752 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u26 Z1530 26),(R u113 Z2603 113),Z3707⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z7193,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1853,Z2780,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z999,(R (R Z7633 u24 24) u88 88),Z999,Z999⟩,(R u104 Z2087 104),(R u107 Z3028 107),Z4732⟩,⟨(R u26 Z1317 26),(R u45 Z2310 45),Z3211,(R (R Z5149 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23290 ok23290)
