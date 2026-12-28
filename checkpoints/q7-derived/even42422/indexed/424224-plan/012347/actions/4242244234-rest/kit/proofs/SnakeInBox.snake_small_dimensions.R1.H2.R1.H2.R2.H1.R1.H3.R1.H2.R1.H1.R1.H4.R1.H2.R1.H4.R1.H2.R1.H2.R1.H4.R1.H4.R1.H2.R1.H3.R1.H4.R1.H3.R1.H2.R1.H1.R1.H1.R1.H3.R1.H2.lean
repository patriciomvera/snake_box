import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32372 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207165) (lf 27938289720) (lf 3589)) (node (lf 14107824679) (lf 22586390568) (lf 14107824679) (lf 14107824679)) (node (lf 99907) (lf 15417615608878) (lf 99907) (lf 99907)) (node (lf 62770887) (lf 26324529164) (lf 62770887) (lf 62770887))) (node (node (lf 27015844485) (lf 215971) (lf 8390126299830352) (lf 27015844485)) (node (lf 8199096845) (lf 6767239608948760) (lf 8199096845) (lf 8199096845)) (node (lf 11688645606020164) (lf 7895893671979072) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 33873457) (lf 16374323247118) (lf 33873457) (lf 33873457))) (node (node (lf 7400970914441363) (lf 13422887981086) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 63794867) (lf 7259821627168798) (lf 63794867) (lf 63794867)) (node (lf 60951) (lf 9776435043336) (lf 60951) (lf 60951)) (node (lf 66975475) (lf 8387371615160356) (lf 66975475) (lf 66975475))) (node (node (lf 57750676) (lf 26221279290) (lf 57750676) (lf 57750676)) (node (lf 16794286637) (lf 7893828866436136) (lf 16794286637) (lf 16794286637)) (node (lf 130783) (lf 8386955540200456) (lf 130783) (lf 130783)) (node (lf 199949) (lf 14316489177130) (lf 199949) (lf 199949)))) (node (node (node (lf 83595) (lf 215373) (lf 17623358165048) (lf 83595)) (node (lf 23800925833) (lf 37812270) (lf 23800925833) (lf 23800925833)) (node (lf 101959) (lf 14596199980078) (lf 101959) (lf 101959)) (node (lf 28628523) (lf 17617720998924) (lf 28628523) (lf 28628523))) (node (node (lf 19667467) (lf 221567) (lf 19667467) (lf 19667467)) (node (lf 6589011471) (lf 6556820569615384) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252632262) (lf 15421649502292) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12956659812966448) (lf 19879981076) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 77335) (lf 13423427475496) (lf 77335) (lf 77335)) (node (lf 5586648824694721558) (lf 7893827524258846) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25473561) (lf 8314800089090056) (lf 25473561) (lf 25473561)) (node (lf 6886012574028586078) (lf 12116923801638) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 83491) (lf 15420057501768) (lf 83491) (lf 83491)) (node (lf 8471211551) (lf 15415743922216) (lf 8471211551) (lf 8471211551)) (node (lf 58987) (lf 11426502024204) (lf 58987) (lf 58987)) (node (lf 210207) (lf 8386136275182640) (lf 210207) (lf 210207)))) (node (node (node (lf 51712645) (lf 218455) (lf 16245742149692) (lf 51712645)) (node (lf 14376786475) (lf 25807616064) (lf 14376786475) (lf 14376786475)) (node (lf 5911824443228325896) (lf 7894517940256822) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32823853) (lf 5851894829828110) (lf 32823853) (lf 32823853))) (node (node (lf 9505146765057542) (lf 26220240950) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 14910508559) (lf 7261195211407384) (lf 14910508559) (lf 14910508559)) (node (lf 30253883081) (lf 16246159497252) (lf 30253883081) (lf 30253883081)) (node (lf 125683) (lf 11704338502692) (lf 125683) (lf 125683))) (node (node (lf 78361) (lf 23128242220) (lf 78361) (lf 78361)) (node (lf 8739122729) (lf 7261745772531742) (lf 8739122729) (lf 8739122729)) (node (lf 63051) (lf 11700579357704) (lf 63051) (lf 63051)) (node (lf 33881725) (lf 17614499770406) (lf 33881725) (lf 33881725))) (node (node (lf 44386949) (lf 34142485628) (lf 44386949) (lf 44386949)) (node (lf 25684700831) (lf 12530062748716) (lf 25684700831) (lf 25684700831)) (node (lf 124579) (lf 15964957591564) (lf 124579) (lf 124579)) (node (lf 216361) (lf 17615841949744) (lf 216361) (lf 216361)))) (node (node (node (lf 52240007) (lf 207209) (lf 8317830993846334) (lf 52240007)) (node (lf 6588487205) (lf 6766277536267288) (lf 6588487205) (lf 6588487205)) (node (lf 7614145052117128) (lf 8950049647657018) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288293583) (lf 12113702576142) (lf 34288293583) (lf 34288293583))) (node (node (lf 28097979023) (lf 13421544225816) (lf 28097979023) (lf 28097979023)) (node (lf 25950509713) (lf 8951419473799192) (lf 25950509713) (lf 25950509713)) (node (lf 15725791765) (lf 34393335356) (lf 15725791765) (lf 15725791765)) (node (lf 67497717) (lf 16377276035108) (lf 67497717) (lf 67497717))) (node (node (lf 79387) (lf 30115938350) (lf 79387) (lf 79387)) (node (lf 8471209515) (lf 7259822969346088) (lf 8471209515) (lf 8471209515)) (node (lf 113245) (lf 13487288905736) (lf 113245) (lf 113245)) (node (lf 199939) (lf 9023439365003302) (lf 199939) (lf 199939))) (node (node (lf 31052354215) (lf 21244173342) (lf 31052354215) (lf 31052354215)) (node (lf 17071665) (lf 8950597524426796) (lf 17071665) (lf 17071665)) (node (lf 64346853) (lf 13079533868044) (lf 64346853) (lf 64346853)) (node (lf 202035) (lf 8389847126954032) (lf 202035) (lf 202035))))) (node (node (node (node (lf 9739) (lf 213313) (lf 32779565112) (lf 9739)) (node (lf 14105727525) (lf 12804945900588) (lf 14105727525) (lf 14105727525)) (node (lf 102083) (lf 14181197181998) (lf 102083) (lf 102083)) (node (lf 8671741968485542) (lf 34393321484) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022140041) (lf 212349) (lf 8390129521055848) (lf 27022140041)) (node (lf 5408123594653062180) (lf 7893139524179992) (lf 5408123594653062180) (lf 5408123594653062180)) (node (lf 106063) (lf 8952249476235328) (lf 106063) (lf 106063)) (node (lf 28627505) (lf 7331837491841038) (lf 28627505) (lf 28627505))) (node (node (lf 18969802318852) (lf 12528863702046) (lf 18969802318852) (lf 18969802318852)) (node (lf 47008405) (lf 8948671500015646) (lf 47008405) (lf 47008405)) (node (lf 111255) (lf 5991532002289672) (lf 111255) (lf 111255)) (node (lf 65918651) (lf 9021514951204900) (lf 65918651) (lf 65918651))) (node (node (lf 16530959) (lf 13769684059712) (lf 16530959) (lf 16530959)) (node (lf 97855) (lf 8949634914874408) (lf 97855) (lf 97855)) (node (lf 6345578553394901072) (lf 8387367857063944) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 200975) (lf 17615036643370) (lf 200975) (lf 200975)))) (node (node (node (lf 6836920372497540) (lf 215375) (lf 17624968783928) (lf 6836920372497540)) (node (lf 31319216805) (lf 15417628213302) (lf 31319216805) (lf 31319216805)) (node (lf 54366919) (lf 28486707246) (lf 54366919) (lf 54366919)) (node (lf 65919723) (lf 17618526308364) (lf 65919723) (lf 65919723))) (node (node (lf 44899979) (lf 21917409304) (lf 44899979) (lf 44899979)) (node (lf 14911036967) (lf 7471614250740760) (lf 14911036967) (lf 14911036967)) (node (lf 8389164117101710) (lf 14311926571016) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349875) (lf 17612083853332) (lf 64349875) (lf 64349875))) (node (node (lf 14433815) (lf 26216560680) (lf 14433815) (lf 14433815)) (node (lf 5588619561848556566) (lf 7049677465744414) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 111317) (lf 6203875186985992) (lf 111317) (lf 111317)) (node (lf 6885977045520137278) (lf 8315628749348902) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 26147) (lf 14596229081166) (lf 26147) (lf 26147)) (node (lf 17062196767) (lf 12804923350060) (lf 17062196767) (lf 17062196767)) (node (lf 120549) (lf 13488094190604) (lf 120549) (lf 120549)) (node (lf 220447) (lf 14317294481456) (lf 220447) (lf 220447)))) (node (node (node (lf 69127) (lf 211297) (lf 16248963387452) (lf 69127)) (node (lf 5372024290913567754) (lf 15420849438798) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31325523653) (lf 13768355516470) (lf 31325523653) (lf 31325523653)) (node (lf 31871060140) (lf 7329638468569102) (lf 31871060140) (lf 31871060140))) (node (node (lf 21378702983) (lf 25812607040) (lf 21378702983) (lf 21378702983)) (node (lf 5444222897720151054) (lf 8950045084254232) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 30119664840) (lf 28366108720) (lf 30119664840) (lf 30119664840)) (node (lf 33353319) (lf 12116655366180) (lf 33353319) (lf 33353319))) (node (node (lf 7656974857) (lf 24470383662) (lf 7656974857) (lf 7656974857)) (node (lf 10981929802813464) (lf 7895476791712798) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 113363) (lf 6274931126460424) (lf 113363) (lf 113363)) (node (lf 33881665) (lf 16240104994854) (lf 33881665) (lf 33881665))) (node (node (lf 8033879178167428) (lf 20438866968) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 13219823971486) (lf 12804940657708) (lf 13219823971486) (lf 13219823971486)) (node (lf 30724709) (lf 12116920650764) (lf 30724709) (lf 30724709)) (node (lf 203051) (lf 8386960908909616) (lf 203051) (lf 203051)))) (node (node (node (lf 70153) (lf 211313) (lf 9023442586228798) (lf 70153)) (node (lf 8199099941) (lf 7892177451498520) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701662856) (lf 15418159841338) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32139496654) (lf 8385994272825358) (lf 32139496654) (lf 32139496654))) (node (node (lf 14317311564936) (lf 26212326424) (lf 14317311564936) (lf 14317311564936)) (node (lf 25816291472) (lf 6063278089326622) (lf 25816291472) (lf 25816291472)) (node (lf 32940337861) (lf 17622171189328) (lf 32940337861) (lf 32940337861)) (node (lf 67496665) (lf 15964957603876) (lf 67496665) (lf 67496665))) (node (node (lf 79507) (lf 13425310200886) (lf 79507) (lf 79507)) (node (lf 25684698795) (lf 8948672842192936) (lf 25684698795) (lf 25684698795)) (node (lf 47701) (lf 16373517938696) (lf 47701) (lf 47701)) (node (lf 204035) (lf 6697148158074922) (lf 204035) (lf 204035))) (node (node (lf 15828072088710) (lf 13765139533854) (lf 15828072088710) (lf 15828072088710)) (node (lf 17070641) (lf 8951009841290284) (lf 17070641) (lf 17070641)) (node (lf 64342693) (lf 23637024780) (lf 64342693) (lf 64342693)) (node (lf 217399) (lf 23906512946) (lf 217399) (lf 217399))))) (node (node (node (node (lf 75397) (lf 202053) (lf 16243326221368) (lf 75397)) (node (lf 7663276553) (lf 15416286036012) (lf 7663276553) (lf 7663276553)) (node (lf 26520133) (lf 17479744648238) (lf 26520133) (lf 26520133)) (node (lf 12673603213496360) (lf 31165806604) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 7048438653193348) (lf 219517) (lf 9023997979191400) (lf 7048438653193348)) (node (lf 31856089765) (lf 12802238995480) (lf 31856089765) (lf 31856089765)) (node (lf 6020121941324106766) (lf 15420038889544) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33870417) (lf 8599299530203150) (lf 33870417) (lf 33870417))) (node (node (lf 40184467) (lf 13770109259806) (lf 40184467) (lf 40184467)) (node (lf 46745748) (lf 13765120646174) (lf 46745748) (lf 46745748)) (node (lf 102039) (lf 5851894024521736) (lf 102039) (lf 102039)) (node (lf 17346914877) (lf 9023439096567844) (lf 17346914877) (lf 17346914877))) (node (node (lf 15281266963606) (lf 14594751899712) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062723131) (lf 7894516061208616) (lf 17062723131) (lf 17062723131)) (node (lf 17622443342040) (lf 8599298724896776) (lf 17622443342040) (lf 17622443342040)) (node (lf 198933) (lf 8317003675764778) (lf 198933) (lf 198933)))) (node (node (node (lf 5511685) (lf 211285) (lf 16243326221372) (lf 5511685)) (node (lf 15966585310372) (lf 13768897630266) (lf 15966585310372) (lf 15966585310372)) (node (lf 54365831) (lf 34124396590) (lf 54365831) (lf 54365831)) (node (lf 62772939) (lf 17620136927244) (lf 62772939) (lf 62772939))) (node (node (lf 11803147) (lf 21244184094) (lf 11803147) (lf 11803147)) (node (lf 8468059687) (lf 6768201681630232) (lf 8468059687) (lf 8468059687)) (node (lf 41551) (lf 29967784972) (lf 41551) (lf 41551)) (node (lf 125557) (lf 6696460157996068) (lf 125557) (lf 125557))) (node (node (lf 40185479) (lf 26217569324) (lf 40185479) (lf 40185479)) (node (lf 24608853655) (lf 12803061609502) (lf 24608853655) (lf 24608853655)) (node (lf 59093657) (lf 6696456399899656) (lf 59093657) (lf 59093657)) (node (lf 34291441343) (lf 22295900198) (lf 34291441343) (lf 34291441343))) (node (node (lf 91811) (lf 15421668114516) (lf 91811) (lf 91811)) (node (lf 17062190623) (lf 15416273427500) (lf 17062190623) (lf 17062190623)) (node (lf 120551) (lf 17611278523404) (lf 120551) (lf 120551)) (node (lf 204069) (lf 16791205081136) (lf 204069) (lf 204069)))) (node (node (node (lf 10231303) (lf 218465) (lf 16799258171452) (lf 10231303)) (node (lf 31586604683) (lf 30102583392) (lf 31586604683) (lf 31586604683)) (node (lf 31327621829) (lf 15417622970422) (lf 31327621829) (lf 31327621829)) (node (lf 62245036) (lf 11426506755086) (lf 62245036) (lf 62245036))) (node (node (lf 27824823943) (lf 30102568995) (lf 27824823943) (lf 27824823943)) (node (lf 8737021481) (lf 13764328984600) (lf 8737021481) (lf 8737021481)) (node (lf 43603) (lf 31730751544) (lf 43603) (lf 43603)) (node (lf 130807) (lf 8315628480913444) (lf 130807) (lf 130807))) (node (node (lf 5047131659050690568) (lf 26222821422) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 95803) (lf 15414401744926) (lf 95803) (lf 95803)) (node (lf 114331) (lf 7330462296989704) (lf 114331) (lf 114331)) (node (lf 17346904641) (lf 8316590822030374) (lf 17346904641) (lf 17346904641))) (node (node (lf 13838864935) (lf 13764334227480) (lf 13838864935) (lf 13838864935)) (node (lf 17480567057566) (lf 7472304129867820) (lf 17480567057566) (lf 17480567057566)) (node (lf 28625445) (lf 13491315428364) (lf 28625445) (lf 28625445)) (node (lf 216367) (lf 8387373225773104) (lf 216367) (lf 216367)))) (node (node (node (lf 9293627408781830) (lf 219505) (lf 8388200543854660) (lf 9293627408781830)) (node (lf 14645746219) (lf 6415121007530008) (lf 14645746219) (lf 14645746219)) (node (lf 61710027) (lf 7472856570040384) (lf 61710027) (lf 61710027)) (node (lf 29153897) (lf 8386131711779854) (lf 29153897) (lf 29153897))) (node (node (lf 75283) (lf 13426107645976) (lf 75283) (lf 75283)) (node (lf 7933290003) (lf 7892865451577374) (lf 7933290003) (lf 7933290003)) (node (lf 8600134121530516) (lf 18268297224) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34424350936) (lf 6909215659555876) (lf 34424350936) (lf 34424350936))) (node (node (lf 41760395) (lf 15417633194038) (lf 41760395) (lf 41760395)) (node (lf 13081846043802) (lf 14178781256744) (lf 13081846043802) (lf 13081846043802)) (node (lf 115421) (lf 14311925774344) (lf 115421) (lf 115421)) (node (lf 213919) (lf 8315766725174314) (lf 213919) (lf 213919))) (node (node (lf 6587436581) (lf 21244213278) (lf 6587436581) (lf 6587436581)) (node (lf 33849913) (lf 15416280793132) (lf 33849913) (lf 33849913)) (node (lf 27577895) (lf 14317294477324) (lf 27577895) (lf 27577895)) (node (lf 205113) (lf 16241715607602) (lf 205113) (lf 205113))))) (node (node (node (node (lf 75399) (lf 213321) (lf 16244131530808) (lf 75399)) (node (lf 5335924988247821320) (lf 25002275886) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 14595424355460) (lf 25802342446) (lf 14595424355460) (lf 14595424355460)) (node (lf 61196969) (lf 13494536666124) (lf 61196969) (lf 61196969))) (node (node (lf 71179) (lf 213375) (lf 9023998784497774) (lf 71179)) (node (lf 31720821924) (lf 14588952206360) (lf 31720821924) (lf 31720821924)) (node (lf 28105873039) (lf 8951426721556558) (lf 28105873039) (lf 28105873039)) (node (lf 12956659814027344) (lf 8390117441460238) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 55915157) (lf 21918971934) (lf 55915157) (lf 55915157)) (node (lf 93751) (lf 21238930462) (lf 93751) (lf 93751)) (node (lf 25473621) (lf 6696318960945160) (lf 25473621) (lf 25473621)) (node (lf 6849983639570143324) (lf 8385585177187366) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 17055257) (lf 26222852160) (lf 17055257) (lf 17055257)) (node (lf 8740691487) (lf 8950596987555880) (lf 8740691487) (lf 8740691487)) (node (lf 54885) (lf 8390116636153864) (lf 54885) (lf 54885)) (node (lf 206101) (lf 8390121199556650) (lf 206101) (lf 206101)))) (node (node (node (lf 18098693) (lf 218453) (lf 15969252575292) (lf 18098693)) (node (lf 15966585309320) (lf 13769702936640) (lf 15966585309320) (lf 15966585309320)) (node (lf 10890807817) (lf 8949636793922614) (lf 10890807817) (lf 10890807817)) (node (lf 8812479994762410) (lf 17623895037964) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9502945590383622) (lf 26217619500) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 14914706987) (lf 7894101596861464) (lf 14914706987) (lf 14914706987)) (node (lf 25469513) (lf 31733897228) (lf 25469513) (lf 25469513)) (node (lf 25579378755668) (lf 8385310030842916) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 41758343) (lf 14591657289772) (lf 41758343) (lf 41758343)) (node (lf 16930540709014) (lf 7472302250819614) (lf 16930540709014) (lf 16930540709014)) (node (lf 47691) (lf 8385306272746504) (lf 47691) (lf 47691)) (node (lf 9024756338244798) (lf 15965226037286) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 5263725831013024772) (lf 30115952736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34276212411) (lf 6767929488075820) (lf 34276212411) (lf 34276212411)) (node (lf 124651) (lf 22026405900) (lf 124651) (lf 124651)) (node (lf 200999) (lf 14317294483504) (lf 200999) (lf 200999)))) (node (node (node (lf 43848327) (lf 207203) (lf 8176268870715454) (lf 43848327)) (node (lf 16103487915146) (lf 6062590089247768) (lf 16103487915146) (lf 16103487915146)) (node (lf 31329723081) (lf 7261199774810170) (lf 31329723081) (lf 31329723081)) (node (lf 33349167) (lf 9018625780370446) (lf 33349167) (lf 33349167))) (node (node (lf 14177456430726) (lf 37812291) (lf 14177456430726) (lf 14177456430726)) (node (lf 17064489) (lf 14176645848088) (lf 17064489) (lf 17064489)) (node (lf 108227) (lf 29985120316) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 13491047002148) (lf 64874167) (lf 64874167))) (node (node (lf 29031214228) (lf 28505319470) (lf 29031214228) (lf 29031214228)) (node (lf 8202774043) (lf 6415398032922664) (lf 8202774043) (lf 8202774043)) (node (lf 128715) (lf 9019312169836552) (lf 128715) (lf 128715)) (node (lf 34560918209) (lf 9020690585913382) (lf 34560918209) (lf 34560918209))) (node (node (lf 5299825134215644166) (lf 20438906904) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740698673) (lf 7261747651579948) (lf 8740698673) (lf 8740698673)) (node (lf 62247653) (lf 17614499761164) (lf 62247653) (lf 62247653)) (node (lf 203057) (lf 8388197859500080) (lf 203057) (lf 203057)))) (node (node (node (lf 27015844487) (lf 202101) (lf 9023443391535172) (lf 27015844487)) (node (lf 14642600485) (lf 11565305712664) (lf 14642600485) (lf 14642600485)) (node (lf 28615237) (lf 7473268886903872) (lf 28615237) (lf 28615237)) (node (lf 33873513) (lf 13075775780878) (lf 33873513) (lf 33873513))) (node (node (lf 39660179) (lf 14594741413912) (lf 39660179) (lf 39660179)) (node (lf 10774259140674578) (lf 6415396690745374) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 45591) (lf 16236078438408) (lf 45591) (lf 45591)) (node (lf 128635) (lf 8386959298296868) (lf 128635) (lf 128635))) (node (node (lf 78996) (lf 13426116558906) (lf 78996) (lf 78996)) (node (lf 17205014647962) (lf 6767928951204904) (lf 17205014647962) (lf 17205014647962)) (node (lf 65119) (lf 17610473240584) (lf 65119) (lf 65119)) (node (lf 200969) (lf 16240641863722) (lf 200969) (lf 200969))) (node (node (lf 7663276583) (lf 13216725893160) (lf 7663276583) (lf 7663276583)) (node (lf 67207870) (lf 13218583964718) (lf 67207870) (lf 67207870)) (node (lf 62771943) (lf 17615841943564) (lf 62771943) (lf 62771943)) (node (lf 198973) (lf 8317004749506610) (lf 198973) (lf 198973)))))) (node (node (node (node (node (lf 5637) (lf 201023) (lf 31165806648) (lf 5637)) (node (lf 14103629321) (lf 17477333482536) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 24460160046) (lf 35395) (lf 35395)) (node (lf 62770855) (lf 27938287628) (lf 62770855) (lf 62770855))) (node (node (lf 27022135941) (lf 199555) (lf 9023445002147920) (lf 27022135941)) (node (lf 14645746213) (lf 7048714587756568) (lf 14645746213) (lf 14645746213)) (node (lf 11688643993831436) (lf 14594331420736) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 29139505) (lf 16786641680398) (lf 29139505) (lf 29139505))) (node (node (lf 76309) (lf 11841668929566) (lf 76309) (lf 76309)) (node (lf 63796915) (lf 7470927861274654) (lf 63796915) (lf 63796915)) (node (lf 6165082517612825622) (lf 7328125834763272) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975467) (lf 9020690317477924) (lf 66975467) (lf 66975467))) (node (node (lf 112788) (lf 17480968371258) (lf 112788) (lf 112788)) (node (lf 21723960603692) (lf 12529525877800) (lf 21723960603692) (lf 21723960603692)) (node (lf 114335) (lf 9020274242518024) (lf 114335) (lf 114335)) (node (lf 203021) (lf 15965762910250) (lf 203021) (lf 203021)))) (node (node (node (lf 99979) (lf 216397) (lf 16386939738168) (lf 99979)) (node (lf 31319216807) (lf 34129116206) (lf 31319216807) (lf 31319216807)) (node (lf 20746823) (lf 15420836846638) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 14319978842124) (lf 29152811) (lf 29152811))) (node (node (lf 11279883) (lf 42803267) (lf 11279883) (lf 11279883)) (node (lf 14911036971) (lf 6767926803721240) (lf 14911036971) (lf 14911036971)) (node (lf 7825252091006094) (lf 8952252160589908) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956659544530992) (lf 16237689073684) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 8139287) (lf 22591331368) (lf 8139287) (lf 8139287)) (node (lf 5588619561984091174) (lf 12528183700510) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 23368217) (lf 8385168833792008) (lf 23368217) (lf 23368217)) (node (lf 6886012574028577854) (lf 6908253855309862) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 18979) (lf 26894727240) (lf 18979) (lf 18979)) (node (lf 17062196791) (lf 8952246255009832) (lf 17062196791) (lf 17062196791)) (node (lf 58947) (lf 12113699413004) (lf 58947) (lf 58947)) (node (lf 213279) (lf 23638077488) (lf 213279) (lf 213279)))) (node (node (node (lf 43330181) (lf 210267) (lf 16383181627452) (lf 43330181)) (node (lf 5370334616419582986) (lf 17480554708032) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5912387393181747208) (lf 13218599698486) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 55853) (lf 11289068849166) (lf 55853) (lf 55853))) (node (node (lf 4866635143709463558) (lf 25002280506) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14914706959) (lf 7472301445513240) (lf 14914706959) (lf 14914706959)) (node (lf 28105872017) (lf 16247770109988) (lf 28105872017) (lf 28105872017)) (node (lf 125669) (lf 7330053738222628) (lf 125669) (lf 125669))) (node (node (lf 14955031) (lf 26217609260) (lf 14955031) (lf 14955031)) (node (lf 8739122713) (lf 7895064474849310) (lf 8739122713) (lf 8739122713)) (node (lf 63003) (lf 11700580406280) (lf 63003) (lf 63003)) (node (lf 17347443297) (lf 13078997006374) (lf 17347443297) (lf 17347443297))) (node (node (lf 60117669) (lf 10878116183064) (lf 60117669) (lf 60117669)) (node (lf 34275686071) (lf 8949360573836332) (lf 34275686071) (lf 34275686071)) (node (lf 100003) (lf 16239836547084) (lf 100003) (lf 100003)) (node (lf 220457) (lf 6909217270168624) (lf 220457) (lf 220457)))) (node (node (node (lf 43855495) (lf 209257) (lf 8389849006002238) (lf 43855495)) (node (lf 8200149547) (lf 7047752515075096) (lf 8200149547) (lf 8200149547)) (node (lf 8177095005538440) (lf 7895068232945722) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288291535) (lf 6697144399978510) (lf 34288291535) (lf 34288291535))) (node (node (lf 28097979017) (lf 11841667356696) (lf 28097979017) (lf 28097979017)) (node (lf 25950507665) (lf 15413596438552) (lf 25950507665) (lf 25950507665)) (node (lf 6128983214411523140) (lf 34415116348) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64875241) (lf 17614231334948) (lf 64875241) (lf 64875241))) (node (node (lf 15482395) (lf 51181614) (lf 15482395) (lf 15482395)) (node (lf 7932237339) (lf 7470929203451944) (lf 7932237339) (lf 7932237339)) (node (lf 25475669) (lf 14311925772296) (lf 25475669) (lf 25475669)) (node (lf 201607) (lf 9023576803957798) (lf 201607) (lf 201607))) (node (node (lf 31052353159) (lf 12528188943390) (lf 31052353159) (lf 31052353159)) (node (lf 8740172337) (lf 7473266202549292) (lf 8740172337) (lf 8740172337)) (node (lf 62245573) (lf 14316489167884) (lf 62245573) (lf 62245573)) (node (lf 207155) (lf 8390122004863024) (lf 207155) (lf 207155))))) (node (node (node (node (lf 4650039322884967428) (lf 220481) (lf 34393323576) (lf 4650039322884967428)) (node (lf 7661177353) (lf 13217262764076) (lf 7661177353) (lf 7661177353)) (node (lf 104131) (lf 14593515615278) (lf 104131) (lf 104131)) (node (lf 119401) (lf 25517651980) (lf 119401) (lf 119401))) (node (node (lf 27022144137) (lf 213919) (lf 8601235755161704) (lf 27022144137)) (node (lf 23801976485) (lf 11840183621656) (lf 23801976485) (lf 23801976485)) (node (lf 14919441935) (lf 17480549988416) (lf 14919441935) (lf 14919441935)) (node (lf 33872465) (lf 8316999917668366) (lf 33872465) (lf 33872465))) (node (node (lf 18977855382532) (lf 13424767036446) (lf 18977855382532) (lf 18977855382532)) (node (lf 64317093) (lf 12528165346334) (lf 64317093) (lf 64317093)) (node (lf 114375) (lf 10188751906824) (lf 114375) (lf 114375)) (node (lf 17488499299514) (lf 8319476771639332) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5155429569463331854) (lf 13770118172736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697655) (lf 7050091124785192) (lf 8740697655) (lf 8740697655)) (node (lf 34553051857) (lf 8177086256685064) (lf 34553051857) (lf 34553051857)) (node (lf 203023) (lf 8316591358901290) (lf 203023) (lf 203023)))) (node (node (node (lf 3412485) (lf 216399) (lf 13494536666172) (lf 3412485)) (node (lf 31317117577) (lf 24465438774) (lf 31317117577) (lf 31317117577)) (node (lf 60658375) (lf 17483234322478) (lf 60658375) (lf 60658375)) (node (lf 62248651) (lf 15970863194124) (lf 62248651) (lf 62248651))) (node (node (lf 44906123) (lf 20438877720) (lf 44906123) (lf 44906123)) (node (lf 8468585999) (lf 7893826718952472) (lf 8468585999) (lf 8468585999)) (node (lf 107089) (lf 14527762571272) (lf 107089) (lf 107089)) (node (lf 64874163) (lf 6203878945082404) (lf 64874163) (lf 64874163))) (node (node (lf 14429703) (lf 17477338463272) (lf 14429703) (lf 14429703)) (node (lf 25683650215) (lf 7260783699850270) (lf 25683650215) (lf 25683650215)) (node (lf 56994457) (lf 6274243931687944) (lf 56994457) (lf 56994457)) (node (lf 34560931567) (lf 8385997494050854) (lf 34560931567) (lf 34560931567))) (node (node (lf 84643) (lf 15420862808142) (lf 84643) (lf 84643)) (node (lf 8470158879) (lf 13217241783340) (lf 8470158879) (lf 8470158879)) (node (lf 124645) (lf 14312731057164) (lf 124645) (lf 124645)) (node (lf 198949) (lf 15966568214576) (lf 198949) (lf 198949)))) (node (node (node (lf 3936775) (lf 213345) (lf 16386402865212) (lf 3936775)) (node (lf 5372024291182003210) (lf 15421654745172) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31327621831) (lf 7895480012938294) (lf 31327621831) (lf 31327621831)) (node (lf 31871060140) (lf 8314800894396430) (lf 31871060140) (lf 31871060140))) (node (node (lf 27821153927) (lf 25807586880) (lf 27821153927) (lf 27821153927)) (node (lf 90673) (lf 7261744967225368) (lf 90673) (lf 90673)) (node (lf 15421268398224) (lf 23647254576) (lf 15421268398224) (lf 15421268398224)) (node (lf 33353271) (lf 6908253586874404) (lf 33353271) (lf 33353271))) (node (node (lf 14955017) (lf 26220194862) (lf 14955017) (lf 14955017)) (node (lf 21449081646120) (lf 14177451154462) (lf 21449081646120) (lf 21449081646120)) (node (lf 113355) (lf 12112896221192) (lf 113355) (lf 113355)) (node (lf 17347428929) (lf 16377544472614) (lf 17347428929) (lf 17347428929))) (node (node (lf 85543) (lf 12527383637016) (lf 85543) (lf 85543)) (node (lf 17480567059638) (lf 8949635451745324) (lf 17480567059638) (lf 17480567059638)) (node (lf 27576901) (lf 22294842380) (lf 27576901) (lf 27576901)) (node (lf 207147) (lf 9020279611227184) (lf 207147) (lf 207147)))) (node (node (node (lf 9808654857) (lf 213361) (lf 8601367556971582) (lf 9808654857)) (node (lf 6051088909) (lf 10878110940184) (lf 6051088909) (lf 6051088909)) (node (lf 104011) (lf 8952248670928954) (lf 104011) (lf 104011)) (node (lf 34154075342) (lf 8597100506931214) (lf 34154075342) (lf 34154075342))) (node (node (lf 27963499150) (lf 12528862129176) (lf 27963499150) (lf 27963499150)) (node (lf 25816289424) (lf 11566090571806) (lf 25816289424) (lf 25816289424)) (node (lf 32939281045) (lf 17623895038035) (lf 32939281045) (lf 32939281045)) (node (lf 67490521) (lf 16239836559396) (lf 67490521) (lf 67490521))) (node (node (lf 79499) (lf 13218609922102) (lf 79499) (lf 79499)) (node (lf 25684694683) (lf 12529507523624) (lf 25684694683) (lf 25684694683)) (node (lf 32815701) (lf 17610473238536) (lf 32815701) (lf 32815701)) (node (lf 205711) (lf 7330466860392490) (lf 205711) (lf 205711))) (node (node (lf 8104935117636742) (lf 14177456397342) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33849917) (lf 7895890987624492) (lf 33849917) (lf 33849917)) (node (lf 60132005) (lf 23638073356) (lf 60132005) (lf 60132005)) (node (lf 220471) (lf 16241715605554) (lf 220471) (lf 220471))))) (node (node (node (node (lf 83589) (lf 202055) (lf 16380765699128) (lf 83589)) (node (lf 14107828777) (lf 23123261484) (lf 14107828777) (lf 14107828777)) (node (lf 22317573) (lf 13769684058158) (lf 22317573) (lf 22317573)) (node (lf 61198025) (lf 31703726092) (lf 61198025) (lf 61198025))) (node (node (lf 7048439726935172) (lf 221565) (lf 8601373730987116) (lf 7048439726935172)) (node (lf 23667758244) (lf 13214557428760) (lf 23667758244) (lf 23667758244)) (node (lf 6020685853485732878) (lf 8952250549977160) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33870385) (lf 9021511998414862) (lf 33870385) (lf 33870385))) (node (node (lf 76435) (lf 14182426123294) (lf 76435) (lf 76435)) (node (lf 64054436) (lf 14177439079454) (lf 64054436) (lf 64054436)) (node (lf 126615) (lf 6203737748031496) (lf 126615) (lf 126615)) (node (lf 17346910781) (lf 9023576535522340) (lf 17346910781) (lf 17346910781))) (node (node (lf 15281266963598) (lf 15418975371328) (lf 15281266963598) (lf 15281266963598)) (node (lf 8740695599) (lf 13216720650280) (lf 8740695599) (lf 8740695599)) (node (lf 17622443342032) (lf 9021511193108488) (lf 17622443342032) (lf 17622443342032)) (node (lf 199957) (lf 9020691122784298) (lf 199957) (lf 199957)))) (node (node (node (lf 9705989) (lf 212309) (lf 16380765699132) (lf 9705989)) (node (lf 8174891678910600) (lf 14593531357242) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8106588688450694) (lf 6768205708162102) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772907) (lf 16248963387404) (lf 62772907) (lf 62772907))) (node (node (lf 18422728758276) (lf 26213949470) (lf 18422728758276) (lf 18422728758276)) (node (lf 6319525391) (lf 7049676660438040) (lf 6319525391) (lf 6319525391)) (node (lf 13040393801) (lf 29973563404) (lf 13040393801) (lf 13040393801)) (node (lf 16807945813) (lf 7329778860313636) (lf 16807945813) (lf 16807945813))) (node (node (lf 48050839) (lf 12804950881324) (lf 48050839) (lf 48050839)) (node (lf 25683644055) (lf 8949633572697118) (lf 25683644055) (lf 25683644055)) (node (lf 111305) (lf 7329775102217224) (lf 111305) (lf 111305)) (node (lf 34290392767) (lf 13078997004326) (lf 34290392767) (lf 34290392767))) (node (node (lf 84517) (lf 28505339988) (lf 84517) (lf 84517)) (node (lf 5730834862954798110) (lf 23117978668) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 124647) (lf 11429454825484) (lf 124647) (lf 124647)) (node (lf 207141) (lf 17615841947696) (lf 207141) (lf 207141)))) (node (node (node (lf 18632199) (lf 220075) (lf 17623895038012) (lf 18632199)) (node (lf 31590274699) (lf 17484849675360) (lf 31590274699) (lf 31590274699)) (node (lf 28104297097) (lf 8952248134058038) (lf 28104297097) (lf 28104297097)) (node (lf 122479) (lf 11426507803662) (lf 122479) (lf 122479))) (node (node (lf 10877042234502) (lf 30107574368) (lf 10877042234502) (lf 10877042234502)) (node (lf 12869161) (lf 8950594840072216) (lf 12869161) (lf 12869161)) (node (lf 42563) (lf 31703744056) (lf 42563) (lf 42563)) (node (lf 126695) (lf 9019315927932964) (lf 126695) (lf 126695))) (node (node (lf 20574972553) (lf 26894700590) (lf 20574972553) (lf 20574972553)) (node (lf 8471737907) (lf 8952244912832542) (lf 8471737907) (lf 8471737907)) (node (lf 108235) (lf 8174887233413128) (lf 108235) (lf 108235)) (node (lf 33866305) (lf 8386959566732326) (lf 33866305) (lf 33866305))) (node (node (lf 7394315783) (lf 14176651090968) (lf 7394315783) (lf 7394315783)) (node (lf 17480431529118) (lf 7894516598079532) (lf 17480431529118) (lf 17480431529118)) (node (lf 30722629) (lf 14315952294924) (lf 30722629) (lf 30722629)) (node (lf 220463) (lf 9020691928090672) (lf 220463) (lf 220463)))) (node (node (node (lf 9293627408781828) (lf 221553) (lf 9021519246172228) (lf 9293627408781828)) (node (lf 14641550861) (lf 6555858496933912) (lf 14641550861) (lf 14641550861)) (node (lf 54367883) (lf 7895069038252096) (lf 54367883) (lf 54367883)) (node (lf 33873517) (lf 19074674702) (lf 33873517) (lf 33873517))) (node (node (lf 13380115) (lf 13765812719640) (lf 13380115) (lf 13380115)) (node (lf 15450533427) (lf 11566111019038) (lf 15450533427) (lf 15450533427)) (node (lf 8600133718083732) (lf 18269345800) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33081643224) (lf 7331428127767588) (lf 33081643224) (lf 33081643224))) (node (node (lf 49102491) (lf 15419383005238) (lf 49102491) (lf 49102491)) (node (lf 17205419664554) (lf 15415736556584) (lf 17205419664554) (lf 17205419664554)) (node (lf 113365) (lf 15961199507464) (lf 113365) (lf 113365)) (node (lf 220075) (lf 8386135469876266) (lf 220075) (lf 220075))) (node (node (lf 7661178405) (lf 17475991305246) (lf 7661178405) (lf 7661178405)) (node (lf 5769115597764849712) (lf 8952246791880748) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 29150759) (lf 15966568210444) (lf 29150759) (lf 29150759)) (node (lf 212283) (lf 17616110385202) (lf 212283) (lf 212283))))) (node (node (node (node (lf 83591) (lf 214345) (lf 16245742149688) (lf 83591)) (node (lf 23800925861) (lf 25807585326) (lf 23800925861) (lf 23800925861)) (node (lf 15694935983236) (lf 17480549957678) (lf 15694935983236) (lf 15694935983236)) (node (lf 61182633) (lf 14319173532684) (lf 61182633) (lf 61182633))) (node (node (lf 3938827) (lf 215423) (lf 3938827) (lf 3938827)) (node (lf 31721609892) (lf 15413589072920) (lf 31721609892) (lf 31721609892)) (node (lf 28105870991) (lf 15420844195918) (lf 28105870991) (lf 28105870991)) (node (lf 12956659814027312) (lf 9023573582732302) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 76421) (lf 26213939230) (lf 76421) (lf 76421)) (node (lf 8470687283) (lf 17475986545694) (lf 8470687283) (lf 8470687283)) (node (lf 23374409) (lf 6907425195051016) (lf 23374409) (lf 23374409)) (node (lf 6849983639570135100) (lf 9018903879504934) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 25443865) (lf 17480969944128) (lf 25443865) (lf 25443865)) (node (lf 17062723119) (lf 7895478133890088) (lf 17062723119) (lf 17062723119)) (node (lf 58981) (lf 9023435338471432) (lf 58981) (lf 58981)) (node (lf 213273) (lf 9023439901874218) (lf 213273) (lf 213273)))) (node (node (node (lf 18106885) (lf 221525) (lf 16244131530812) (lf 18106885)) (node (lf 87595) (lf 14182019800128) (lf 87595) (lf 87595)) (node (lf 14112033289) (lf 7050093003833398) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 17624163474444) (lf 121453) (lf 121453))) (node (node (lf 9505144613639174) (lf 37783086) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 14910510607) (lf 12802256303128) (lf 14910510607) (lf 14910510607)) (node (lf 41545) (lf 15348108648484) (lf 41545) (lf 41545)) (node (lf 13097123365570644) (lf 9018628733160484) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 48053911) (lf 14594746656812) (lf 48053911) (lf 48053911)) (node (lf 16929599868054) (lf 7894514719031326) (lf 16929599868054) (lf 16929599868054)) (node (lf 48715) (lf 8596412506852360) (lf 48715) (lf 48715)) (node (lf 9024755801373886) (lf 16240104992806) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 10280713976038404) (lf 17484844941347) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25954184863) (lf 7260510700989484) (lf 25954184863) (lf 25954184863)) (node (lf 120515) (lf 22027454476) (lf 120515) (lf 120515)) (node (lf 202023) (lf 15966568216624) (lf 202023) (lf 202023)))) (node (node (node (lf 52236935) (lf 199017) (lf 8317006360119358) (lf 52236935)) (node (lf 8245948021818506) (lf 10878090492952) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29180138121) (lf 7472306008916026) (lf 29180138121) (lf 29180138121)) (node (lf 29138479) (lf 11701385712654) (lf 29138479) (lf 29138479))) (node (node (lf 14177456166022) (lf 51191932) (lf 14177456166022) (lf 14177456166022)) (node (lf 10700453750265896) (lf 8951007156935704) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 124627) (lf 31730751548) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 14315683868708) (lf 66973415) (lf 66973415))) (node (node (lf 14863981684872) (lf 30089960483) (lf 14863981684872) (lf 14863981684872)) (node (lf 16524801587) (lf 6556135522326568) (lf 16524801587) (lf 16524801587)) (node (lf 104091) (lf 7330599735944200) (lf 104091) (lf 104091)) (node (lf 67486401) (lf 9023164487094310) (lf 67486401) (lf 67486401))) (node (node (lf 5299825683971458054) (lf 17475185998872) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071677) (lf 7472853885685804) (lf 17071677) (lf 17071677)) (node (lf 64344805) (lf 12117457523724) (lf 64344805) (lf 64344805)) (node (lf 207153) (lf 8599304093605936) (lf 207153) (lf 207153)))) (node (node (node (lf 27022135943) (lf 205173) (lf 8319482677219408) (lf 27022135943)) (node (lf 8200149517) (lf 11840163174424) (lf 8200149517) (lf 8200149517)) (node (lf 21269005) (lf 7895481355115584) (lf 21269005) (lf 21269005)) (node (lf 29151825) (lf 13488094214158) (lf 29151825) (lf 29151825))) (node (node (lf 40708755) (lf 15419375140888) (lf 40708755) (lf 40708755)) (node (lf 10774259677545490) (lf 6556134180149278) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 61011) (lf 17610473216008) (lf 61011) (lf 61011)) (node (lf 33356411) (lf 9020278000614436) (lf 33356411) (lf 33356411))) (node (node (lf 57750676) (lf 13770116599866) (lf 57750676) (lf 57750676)) (node (lf 8740173357) (lf 7049403930012712) (lf 8740173357) (lf 8740173357)) (node (lf 48671) (lf 6909211901459464) (lf 48671) (lf 48671)) (node (lf 201993) (lf 16378081341482) (lf 201993) (lf 201993))) (node (node (lf 6587436553) (lf 13766481711144) (lf 6587436553) (lf 6587436553)) (node (lf 34410429616) (lf 13768341875758) (lf 34410429616) (lf 34410429616)) (node (lf 64869095) (lf 23906509836) (lf 64869095) (lf 64869095)) (node (lf 199997) (lf 8317829383233586) (lf 199997) (lf 199997)))))) (node (node (node (node (node (lf 5639) (lf 209815) (lf 31703726136) (lf 5639)) (node (lf 7663276581) (lf 23123221548) (lf 7663276581) (lf 7663276581)) (node (lf 36419) (lf 17479207775278) (lf 36419) (lf 36419)) (node (lf 64868007) (lf 31703724044) (lf 64868007) (lf 64868007))) (node (node (lf 22722978441) (lf 201607) (lf 9023582441102416) (lf 22722978441)) (node (lf 14641547789) (lf 7259820821862424) (lf 14641547789) (lf 14641547789)) (node (lf 11688645606020108) (lf 8951424842508352) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 33872489) (lf 17611278546958) (lf 33872489) (lf 33872489))) (node (node (lf 11415071251) (lf 13423424854046) (lf 11415071251) (lf 11415071251)) (node (lf 63792787) (lf 7893140329486366) (lf 63792787) (lf 63792787)) (node (lf 111303) (lf 8313288260590600) (lf 111303) (lf 111303)) (node (lf 66975419) (lf 8317827504185380) (lf 66975419) (lf 66975419))) (node (node (lf 81439) (lf 13769684058147) (lf 81439) (lf 81439)) (node (lf 11126791401141292) (lf 8949360036965416) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 115297) (lf 7331836686534664) (lf 115297) (lf 115297)) (node (lf 206093) (lf 16240641865770) (lf 206093) (lf 206093)))) (node (node (node (lf 83603) (lf 210255) (lf 16799258171448) (lf 83603)) (node (lf 31317118601) (lf 13218604941366) (lf 31317118601) (lf 31317118601)) (node (lf 27037191) (lf 27681397806) (lf 27037191) (lf 27037191)) (node (lf 6525512327493358634) (lf 16244131530764) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 19682827) (lf 51141667) (lf 19682827) (lf 19682827)) (node (lf 8468586023) (lf 7049401782529048) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252632206) (lf 17483234342996) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 124531) (lf 14313536387092) (lf 124531) (lf 124531))) (node (node (lf 14430743) (lf 26216520744) (lf 14430743) (lf 14430743)) (node (lf 5588619561984091158) (lf 8949358694788126) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 59093717) (lf 9018487536109576) (lf 59093717) (lf 59093717)) (node (lf 6886012574026480702) (lf 7330466323521574) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 20003) (lf 17481633430600) (lf 20003) (lf 20003)) (node (lf 8471207455) (lf 17477328762920) (lf 8471207455) (lf 8471207455)) (node (lf 6381115388755739682) (lf 19074653196) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217375) (lf 13080339181616) (lf 217375) (lf 217375)))) (node (node (node (lf 51718789) (lf 212315) (lf 16795500060732) (lf 51718789)) (node (lf 5372024291182269986) (lf 15420044132424) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5912387943877872648) (lf 8950049110786102) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32823853) (lf 6696319766251534) (lf 32823853) (lf 32823853))) (node (node (lf 21378702987) (lf 26221289530) (lf 21378702987) (lf 21378702987)) (node (lf 5444222897855681574) (lf 7894513913724952) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 30253883025) (lf 28366106672) (lf 30253883025) (lf 30253883025)) (node (lf 125653) (lf 8315216164049956) (lf 125653) (lf 125653))) (node (node (lf 6564361) (lf 17477875334188) (lf 6564361) (lf 6564361)) (node (lf 7664849433) (lf 13765134290974) (lf 7664849433) (lf 7664849433)) (node (lf 6237280849675981850) (lf 6907837511914504) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17347443265) (lf 14315952306214) (lf 17347443265) (lf 17347443265))) (node (node (lf 45435525) (lf 11565310955544) (lf 45435525) (lf 45435525)) (node (lf 34275686047) (lf 7049679344792620) (lf 34275686047) (lf 34275686047)) (node (lf 8530729332999330) (lf 16377276024844) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197931) (lf 8175854674803760) (lf 197931) (lf 197931)))) (node (node (node (lf 52252295) (lf 210283) (lf 9023167708319806) (lf 52252295)) (node (lf 6588487181) (lf 7258858749180952) (lf 6588487181) (lf 6588487181)) (node (lf 8177644761352328) (lf 13768892387386) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17486886587598) (lf 6908250634084366) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23660403848) (lf 13423423281176) (lf 23660403848) (lf 23660403848)) (node (lf 25816291496) (lf 8952244107526168) (lf 25816291496) (lf 25816291496)) (node (lf 6128138514200037396) (lf 34418262076) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 67497705) (lf 13491047004196) (lf 67497705) (lf 67497705))) (node (node (lf 15480339) (lf 34134096942) (lf 15480339) (lf 15480339)) (node (lf 5660817894048289818) (lf 7893141671663656) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 49757) (lf 15961199505416) (lf 49757) (lf 49757)) (node (lf 201987) (lf 12117459623978) (lf 201987) (lf 201987))) (node (node (lf 12529537205382) (lf 12803066852382) (lf 12529537205382) (lf 12529537205382)) (node (lf 17070649) (lf 7895478670761004) (lf 17070649) (lf 17070649)) (node (lf 62245541) (lf 16240641856524) (lf 62245541) (lf 62245541)) (node (lf 210231) (lf 9023440707180592) (lf 210231) (lf 210231))))) (node (node (node (node (lf 69253) (lf 222127) (lf 13494536666168) (lf 69253)) (node (lf 14107824677) (lf 13767018582060) (lf 14107824677) (lf 14107824677)) (node (lf 100933) (lf 15418152481838) (lf 100933) (lf 100933)) (node (lf 27577929) (lf 26324531212) (lf 27577929) (lf 27577929))) (node (node (lf 5921439234722948) (lf 215421) (lf 9023448223373416) (lf 5921439234722948)) (node (lf 31856089771) (lf 8948670694709272) (lf 31856089771) (lf 31856089771)) (node (lf 10622897679) (lf 7895482428857416) (lf 10622897679) (lf 10622897679)) (node (lf 33872433) (lf 8387368662370318) (lf 33872433) (lf 33872433))) (node (node (lf 18977856170500) (lf 13425303909406) (lf 18977856170500) (lf 18977856170500)) (node (lf 64317077) (lf 12803044301854) (lf 64317077) (lf 64317077)) (node (lf 126687) (lf 7328538151626760) (lf 126687) (lf 126687)) (node (lf 16809519677) (lf 9023164218658852) (lf 16809519677) (lf 16809519677))) (node (node (lf 25677344399) (lf 14182435036224) (lf 25677344399) (lf 25677344399)) (node (lf 8740697647) (lf 7261197358891048) (lf 8740697647) (lf 8740697647)) (node (lf 34553049809) (lf 8317823746088968) (lf 34553049809) (lf 34553049809)) (node (lf 206095) (lf 8386960103603242) (lf 206095) (lf 206095)))) (node (node (node (lf 9703941) (lf 218447) (lf 14319173532732) (lf 9703941)) (node (lf 31319216777) (lf 17479212530742) (lf 31319216777) (lf 31319216777)) (node (lf 52792967) (lf 30097326126) (lf 52792967) (lf 52792967)) (node (lf 62248619) (lf 16245742149644) (lf 62248619) (lf 62248619))) (node (node (lf 53302923) (lf 26212376600) (lf 53302923) (lf 53302923)) (node (lf 14914708015) (lf 12527378394136) (lf 14914708015) (lf 14914708015)) (node (lf 21274185) (lf 14311929716744) (lf 21274185) (lf 21274185)) (node (lf 65922739) (lf 11429459545124) (lf 65922739) (lf 65922739))) (node (node (lf 40185491) (lf 17480963652648) (lf 40185491) (lf 40185491)) (node (lf 25683650199) (lf 7471889933956126) (lf 25683650199) (lf 25683650199)) (node (lf 59093705) (lf 11425701448712) (lf 59093705) (lf 59093705)) (node (lf 34560929471) (lf 9019316196368422) (lf 34560929471) (lf 34560929471))) (node (node (lf 85667) (lf 27700033614) (lf 85667) (lf 85667)) (node (lf 17062194735) (lf 14179318127660) (lf 17062194735) (lf 17062194735)) (node (lf 117443) (lf 16236883745804) (lf 117443) (lf 117443)) (node (lf 199973) (lf 16241447170096) (lf 199973) (lf 199973)))) (node (node (node (lf 10228231) (lf 215393) (lf 17623358165052) (lf 10228231)) (node (lf 25144153739) (lf 28491970644) (lf 25144153739) (lf 25144153739)) (node (lf 28104298121) (lf 7895892329801782) (lf 28104298121) (lf 28104298121)) (node (lf 62248108) (lf 8385169639098382) (lf 62248108) (lf 62248108))) (node (node (lf 27824824975) (lf 26222862400) (lf 27824824975) (lf 27824824975)) (node (lf 6589012521) (lf 7472851201331224) (lf 6589012521) (lf 6589012521)) (node (lf 30119664784) (lf 16246162642992) (lf 30119664784) (lf 30119664784)) (node (lf 31247927) (lf 7330466055086116) (lf 31247927) (lf 31247927))) (node (node (lf 23343625) (lf 25007256622) (lf 23343625) (lf 23343625)) (node (lf 21448141328408) (lf 7895889108576286) (lf 21448141328408) (lf 21448141328408)) (node (lf 128733) (lf 12112897269768) (lf 128733) (lf 128733)) (node (lf 33880673) (lf 17614499772454) (lf 33880673) (lf 33880673))) (node (node (lf 7394316839) (lf 12802261546008) (lf 7394316839) (lf 7394316839)) (node (lf 8950050334534814) (lf 7050091661656108) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27576869) (lf 22295890956) (lf 27576869) (lf 27576869)) (node (lf 216365) (lf 7331842055243824) (lf 216365) (lf 216365)))) (node (node (node (lf 9291426234108932) (lf 216433) (lf 9023580025183294) (lf 9291426234108932)) (node (lf 14641550885) (lf 8947708622027800) (lf 14641550885) (lf 14641550885)) (node (lf 40523) (lf 17479744682042) (lf 40523) (lf 40523)) (node (lf 34154073294) (lf 12251141530638) (lf 34154073294) (lf 34154073294))) (node (node (lf 14317311564936) (lf 13424765463576) (lf 14317311564936) (lf 14317311564936)) (node (lf 13217941246096) (lf 6415121812836382) (lf 13217941246096) (lf 13217941246096)) (node (lf 8600134121530564) (lf 11288257239048) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17625267687640) (lf 16377276037156) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 95899) (lf 13426115510326) (lf 95899) (lf 95899)) (node (lf 33738815147) (lf 12804386479144) (lf 33738815147) (lf 33738815147)) (node (lf 64093) (lf 13074970474504) (lf 64093) (lf 64093)) (node (lf 206083) (lf 8315629286219818) (lf 206083) (lf 206083))) (node (node (lf 15829951136902) (lf 14589773260830) (lf 15829951136902) (lf 15829951136902)) (node (lf 17068593) (lf 14591647066156) (lf 17068593) (lf 17068593)) (node (lf 118375) (lf 13080339177484) (lf 118375) (lf 118375)) (node (lf 198969) (lf 14317562918962) (lf 198969) (lf 198969))))) (node (node (node (node (lf 99973) (lf 206151) (lf 16793084132408) (lf 99973)) (node (lf 14105727497) (lf 17477870353452) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336398889988) (lf 14182002491438) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61197993) (lf 31972685836) (lf 61197993) (lf 61197993))) (node (node (lf 7048439728771718) (lf 210303) (lf 9023586199198828) (lf 7048439728771718)) (node (lf 16241464267940) (lf 13764315339800) (lf 16241464267940) (lf 16241464267940)) (node (lf 6020685853485730830) (lf 17481623730248) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 27566641) (lf 8319473818849294) (lf 27566641) (lf 27566641))) (node (node (lf 40184453) (lf 14594742986782) (lf 40184453) (lf 40184453)) (node (lf 64054420) (lf 14589757512734) (lf 64054420) (lf 64054420)) (node (lf 8670640303869078) (lf 11288262494216) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17346902589) (lf 6204154091426854) (lf 17346902589) (lf 17346902589))) (node (node (lf 15281266961550) (lf 15419385626688) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740695583) (lf 8950047231737896) (lf 8740695583) (lf 8740695583)) (node (lf 17622443339984) (lf 8389841758244872) (lf 17622443339984) (lf 17622443339984)) (node (lf 202005) (lf 8317828309491754) (lf 202005) (lf 202005)))) (node (node (node (lf 18094597) (lf 214357) (lf 17617720998972) (lf 18094597)) (node (lf 15965644998792) (lf 15418165084218) (lf 15965644998792) (lf 15965644998792)) (node (lf 102985) (lf 7471893155181622) (lf 102985) (lf 102985)) (node (lf 65918635) (lf 17623358165004) (lf 65918635) (lf 65918635))) (node (node (lf 73231) (lf 22591381544) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 7260782894543896) (lf 14910510631) (lf 14910510631)) (node (lf 21274185) (lf 58488844) (lf 21274185) (lf 21274185)) (node (lf 16807938645) (lf 8174203796737060) (lf 16807938645) (lf 16807938645))) (node (node (lf 41758355) (lf 13425307579436) (lf 41758355) (lf 41758355)) (node (lf 13081309170838) (lf 7050089782607902) (lf 13081309170838) (lf 13081309170838)) (node (lf 56988313) (lf 8174200038640648) (lf 56988313) (lf 56988313)) (node (lf 9024756340350174) (lf 13491315437606) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 10276865685341188) (lf 17483252431956) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 25954186935) (lf 17477865593900) (lf 25954186935) (lf 25954186935)) (node (lf 118467) (lf 11704333781004) (lf 118467) (lf 118467)) (node (lf 208165) (lf 13080339183664) (lf 208165) (lf 208165)))) (node (node (node (lf 37556871) (lf 202083) (lf 17624163474492) (lf 37556871)) (node (lf 12804953031818) (lf 34129116284) (lf 12804953031818) (lf 12804953031818)) (node (lf 31329718981) (lf 17479207811126) (lf 31329718981) (lf 31329718981)) (node (lf 33349227) (lf 8314938333350926) (lf 33349227) (lf 33349227))) (node (node (lf 14175577117830) (lf 30102569027) (lf 14175577117830) (lf 14175577117830)) (node (lf 17064495) (lf 7473263518194712) (lf 17064495) (lf 17064495)) (node (lf 42515) (lf 32002333752) (lf 42515) (lf 42515)) (node (lf 126647) (lf 12254094320676) (lf 126647) (lf 126647))) (node (node (lf 20574709896) (lf 27700010030) (lf 20574709896) (lf 20574709896)) (node (lf 8471737899) (lf 17475986585630) (lf 8471737899) (lf 8471737899)) (node (lf 128723) (lf 8315624722817032) (lf 128723) (lf 128723)) (node (lf 67501793) (lf 9020278269049894) (lf 67501793) (lf 67501793))) (node (node (lf 5298136284355380230) (lf 14588967954456) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 98881) (lf 13217257521196) (lf 98881) (lf 98881)) (node (lf 30722597) (lf 16240104983564) (lf 30722597) (lf 30722597)) (node (lf 198961) (lf 8177091625394224) (lf 198961) (lf 198961)))) (node (node (node (lf 20573393543) (lf 199029) (lf 8390124689217604) (lf 20573393543)) (node (lf 8200149541) (lf 6766964731039768) (lf 8200149541) (lf 8200149541)) (node (lf 21272133) (lf 13769697693760) (lf 21272133) (lf 21272133)) (node (lf 29153873) (lf 16236883767310) (lf 29153873) (lf 29153873))) (node (node (lf 13383187) (lf 13770107686936) (lf 13383187) (lf 13383187)) (node (lf 10770410849977362) (lf 8948396622106654) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 45639) (lf 13487288883208) (lf 45639) (lf 45639)) (node (lf 34424344792) (lf 8175853064191012) (lf 34424344792) (lf 34424344792))) (node (node (lf 49100435) (lf 26220230710) (lf 49100435) (lf 49100435)) (node (lf 17205419664538) (lf 22581107752) (lf 17205419664538) (lf 17205419664538)) (node (lf 49759) (lf 16236078462984) (lf 49759) (lf 49759)) (node (lf 222127) (lf 22832771114) (lf 222127) (lf 222127))) (node (node (lf 5513169417) (lf 11842336348200) (lf 5513169417) (lf 5513169417)) (node (lf 34544647857) (lf 17477865633836) (lf 34544647857) (lf 34544647857)) (node (lf 31247911) (lf 16241447165964) (lf 31247911) (lf 31247911)) (node (lf 217403) (lf 8316592432643122) (lf 217403) (lf 217403))))) (node (node (node (node (lf 99975) (lf 211277) (lf 17620136927288) (lf 99975)) (node (lf 22726658697) (lf 28491950126) (lf 22726658697) (lf 22726658697)) (node (lf 8036632260609156) (lf 15420031537198) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16042568028328) (lf 16243326221324) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 7084555) (lf 217471) (lf 7084555) (lf 7084555)) (node (lf 6589011495) (lf 20433624088) (lf 6589011495) (lf 6589011495)) (node (lf 32132931215) (lf 8952251355283534) (lf 32132931215) (lf 32132931215)) (node (lf 12955422593949744) (lf 11702189970452) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 55913093) (lf 17480961031198) (lf 55913093) (lf 55913093)) (node (lf 7664854567) (lf 6556821374921758) (lf 7664854567) (lf 7664854567)) (node (lf 23374361) (lf 7329637663262728) (lf 23374361) (lf 23374361)) (node (lf 6849983639568037948) (lf 6274935152992294) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 25461279) (lf 14595423774792) (lf 25461279) (lf 25461279)) (node (lf 17062723103) (lf 8951009304419368) (lf 17062723103) (lf 17062723103)) (node (lf 54887) (lf 9023572777425928) (lf 54887) (lf 54887)) (node (lf 214297) (lf 12255704933424) (lf 214297) (lf 214297)))) (node (node (node (lf 39129733) (lf 210263) (lf 17618526308412) (lf 39129733)) (node (lf 7931189803) (lf 14594336663616) (lf 7931189803) (lf 7931189803)) (node (lf 14114132489) (lf 7261199237939254) (lf 14114132489) (lf 14114132489)) (node (lf 32823909) (lf 10189557213198) (lf 32823909) (lf 32823909))) (node (node (lf 9505146761122822) (lf 51191854) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8468057615) (lf 8949632767390744) (lf 8468057615) (lf 8468057615)) (node (lf 49745) (lf 28362962980) (lf 49745) (lf 49745)) (node (lf 25580319066196) (lf 6204153822991396) (lf 25580319066196) (lf 25580319066196))) (node (node (lf 48049799) (lf 15416291016748) (lf 48049799) (lf 48049799)) (node (lf 16930540702870) (lf 13215378472990) (lf 16930540702870) (lf 16930540702870)) (node (lf 42571) (lf 9018624975064072) (lf 42571) (lf 42571)) (node (lf 8989227831901374) (lf 16377544470566) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10280714512909316) (lf 17484844941379) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34276212407) (lf 7471616935095340) (lf 34276212407) (lf 34276212407)) (node (lf 120483) (lf 13491046991884) (lf 120483) (lf 120483)) (node (lf 207143) (lf 16241447172144) (lf 207143) (lf 207143)))) (node (node (node (lf 39657095) (lf 201065) (lf 8387375104821310) (lf 39657095)) (node (lf 16105366963338) (lf 6414433812757528) (lf 16105366963338) (lf 16105366963338)) (node (lf 31327621769) (lf 7894518477127738) (lf 31327621769) (lf 31327621769)) (node (lf 14926257711) (lf 8385581955961870) (lf 14926257711) (lf 14926257711))) (node (node (lf 23794622089) (lf 34129116227) (lf 23794622089) (lf 23794622089)) (node (lf 25950509737) (lf 7895888303269912) (lf 25950509737) (lf 25950509737)) (node (lf 108179) (lf 31733897276) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 15964957601828) (lf 66973367) (lf 66973367))) (node (node (lf 29031214216) (lf 30107549742) (lf 29031214216) (lf 29031214216)) (node (lf 8202769947) (lf 6767241756432424) (lf 8202769947) (lf 8202769947)) (node (lf 128667) (lf 18269368328) (lf 128667) (lf 128667)) (node (lf 34560655552) (lf 8390120662685734) (lf 34560655552) (lf 34560655552))) (node (node (lf 5299825684776764422) (lf 11566116261918) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740696625) (lf 7895066353897516) (lf 8740696625) (lf 8740696625)) (node (lf 61196997) (lf 22831715340) (lf 61196997) (lf 61196997)) (node (lf 197939) (lf 9021516561817648) (lf 197939) (lf 197939)))) (node (node (node (lf 20573393541) (lf 207221) (lf 8389851421921360) (lf 20573393541)) (node (lf 14645748269) (lf 6415395885439000) (lf 14645748269) (lf 14645748269)) (node (lf 28615181) (lf 14182014557248) (lf 28615181) (lf 28615181)) (node (lf 29151793) (lf 15962004813838) (lf 29151793) (lf 29151793))) (node (node (lf 47000211) (lf 26212366360) (lf 47000211) (lf 47000211)) (node (lf 49114803) (lf 6767240414255134) (lf 49114803) (lf 49114803)) (node (lf 60999) (lf 5780013451320328) (lf 60999) (lf 60999)) (node (lf 32831035) (lf 7331840444631076) (lf 32831035) (lf 32831035))) (node (node (lf 57750676) (lf 14182433463354) (lf 57750676) (lf 57750676)) (node (lf 16794286651) (lf 7260510164118568) (lf 16794286651) (lf 16794286651)) (node (lf 115423) (lf 7331424369671176) (lf 115423) (lf 115423)) (node (lf 206089) (lf 17615036641322) (lf 206089) (lf 206089))) (node (node (lf 14105727527) (lf 14178798574632) (lf 14105727527) (lf 14105727527)) (node (lf 34410429616) (lf 14180660309038) (lf 34410429616) (lf 34410429616)) (node (lf 61198023) (lf 15757324) (lf 61198023) (lf 61198023)) (node (lf 203069) (lf 25517652024) (lf 203069) (lf 203069)))))) (node (node (node (node (node (lf 9735) (lf 211265) (lf 31972685880) (lf 9735)) (node (lf 6587435529) (lf 12530067991596) (lf 6587435529) (lf 6587435529)) (node (lf 101059) (lf 13219120837678) (lf 101059) (lf 101059)) (node (lf 60657319) (lf 31972683788) (lf 60657319) (lf 60657319))) (node (node (lf 27017945737) (lf 211325) (lf 9023994757965904) (lf 27017945737)) (node (lf 14645746189) (lf 7470927055968280) (lf 14645746189) (lf 14645746189)) (node (lf 11688645606017036) (lf 15418965147712) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 28627537) (lf 8386956345506830) (lf 28627537) (lf 28627537))) (node (node (lf 11415071237) (lf 26213899294) (lf 11415071237) (lf 11415071237)) (node (lf 8527424342803602) (lf 11840988928030) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126681) (lf 9016975707610120) (lf 126681) (lf 126681)) (node (lf 65922747) (lf 8388196248887332) (lf 65922747) (lf 65922747))) (node (node (lf 8140303) (lf 13769707917376) (lf 8140303) (lf 8140303)) (node (lf 21732014455340) (lf 7894103744345128) (lf 21732014455340) (lf 21732014455340)) (node (lf 33866321) (lf 8316999112361992) (lf 33866321) (lf 33866321)) (node (lf 197903) (lf 16378081343530) (lf 197903) (lf 197903)))) (node (node (node (lf 99987) (lf 213327) (lf 17623895038008) (lf 99987)) (node (lf 23800924809) (lf 14592994486326) (lf 23800924809) (lf 23800924809)) (node (lf 5876288089845695494) (lf 15421642156078) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62773995) (lf 16793889441804) (lf 62773995) (lf 62773995))) (node (node (lf 40705675) (lf 42763822) (lf 40705675) (lf 40705675)) (node (lf 6589009423) (lf 7260508016634904) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252630158) (lf 17484844955744) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30729779) (lf 16237689075732) (lf 30729779) (lf 30729779))) (node (node (lf 14429715) (lf 15419379335208) (lf 14429715) (lf 14429715)) (node (lf 5588619561984085014) (lf 6768202486936606) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56994505) (lf 5992768952880136) (lf 56994505) (lf 56994505)) (node (lf 6886012573489609790) (lf 8174891259944998) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 22051) (lf 17481641819208) (lf 22051) (lf 22051)) (node (lf 17062196783) (lf 12530044394540) (lf 17062196783) (lf 17062196783)) (node (lf 118501) (lf 13075775757324) (lf 118501) (lf 118501)) (node (lf 218399) (lf 13492657614896) (lf 218399) (lf 218399)))) (node (node (node (lf 51726981) (lf 207763) (lf 17620136927292) (lf 51726981)) (node (lf 5372023466279846922) (lf 17481628449864) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5912387943877871624) (lf 7895067696074806) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248164) (lf 6907426000357390) (lf 62248164) (lf 62248164))) (node (node (lf 27821153931) (lf 25807585315) (lf 27821153931) (lf 27821153931)) (node (lf 5444222897855679502) (lf 13214573166616) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 30253879953) (lf 23644108848) (lf 30253879953) (lf 30253879953)) (node (lf 126583) (lf 12116654317604) (lf 126583) (lf 126583))) (node (node (lf 14955029) (lf 17480964701228) (lf 14955029) (lf 14955029)) (node (lf 8739115545) (lf 8950595645378590) (lf 8739115545) (lf 8739115545)) (node (lf 114397) (lf 7330049980126216) (lf 114397) (lf 114397)) (node (lf 33881697) (lf 15965226039334) (lf 33881697) (lf 33881697))) (node (node (lf 60119717) (lf 11840188864536) (lf 60119717) (lf 60119717)) (node (lf 34275683999) (lf 7894104281216044) (lf 34275683999) (lf 34275683999)) (node (lf 117349) (lf 17614231324684) (lf 117349) (lf 117349)) (node (lf 199979) (lf 8316592164207664) (lf 199979) (lf 199979)))) (node (node (node (lf 6977933276680327) (lf 205711) (lf 8390123883911230) (lf 6977933276680327)) (node (lf 14642600491) (lf 7469964983286808) (lf 14642600491) (lf 14642600491)) (node (lf 8177645701663880) (lf 7895892866672698) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34154075366) (lf 8315625528123406) (lf 34154075366) (lf 34154075366))) (node (node (lf 27955371144) (lf 21917359128) (lf 27955371144) (lf 27955371144)) (node (lf 23801712784) (lf 17475181279256) (lf 23801712784) (lf 23801712784)) (node (lf 6128983214411523092) (lf 17620560576592) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 67496681) (lf 14315683870756) (lf 67496681) (lf 67496681))) (node (node (lf 81563) (lf 34142485550) (lf 81563) (lf 81563)) (node (lf 5660817893911712794) (lf 11842331105320) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 32817757) (lf 16236078460936) (lf 32817757) (lf 32817757)) (node (lf 203659) (lf 12117460672554) (lf 203659) (lf 203659))) (node (node (lf 15829951401634) (lf 13215383715870) (lf 15829951401634) (lf 15829951401634)) (node (lf 17331157561) (lf 14179330202668) (lf 17331157561) (lf 17331157561)) (node (lf 64342725) (lf 17615036634124) (lf 64342725) (lf 64342725)) (node (lf 214327) (lf 9023578146135088) (lf 214327) (lf 214327))))) (node (node (node (node (lf 71301) (lf 200005) (lf 15968447265848) (lf 71301)) (node (lf 14103628297) (lf 14179335445548) (lf 14103628297) (lf 14103628297)) (node (lf 22319685) (lf 24997033006) (lf 22319685) (lf 22319685)) (node (lf 27562537) (lf 27938289676) (lf 27562537) (lf 27562537))) (node (node (lf 7047339141565572) (lf 217469) (lf 8601373194116200) (lf 7047339141565572)) (node (lf 31855040165) (lf 12527360039960) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 7895894745720904) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 28615217) (lf 9020687364687886) (lf 28615217) (lf 28615217))) (node (node (lf 40184467) (lf 13426109218846) (lf 40184467) (lf 40184467)) (node (lf 64309909) (lf 13215362735134) (lf 64309909) (lf 64309909)) (node (lf 126663) (lf 8313700577454088) (lf 126663) (lf 126663)) (node (lf 17346914925) (lf 8390120394250276) (lf 17346914925) (lf 17346914925))) (node (node (lf 15277104901262) (lf 14594341644352) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740697631) (lf 7472303592996904) (lf 8740697631) (lf 8740697631)) (node (lf 15491736383696) (lf 8388192490790920) (lf 15491736383696) (lf 15491736383696)) (node (lf 214291) (lf 9020278805920810) (lf 214291) (lf 214291)))) (node (node (node (lf 18092549) (lf 221519) (lf 15968447265852) (lf 18092549)) (node (lf 12117354301576) (lf 13219141812282) (lf 12117354301576) (lf 12117354301576)) (node (lf 60661447) (lf 17484844941358) (lf 60661447) (lf 60661447)) (node (lf 65920747) (lf 16795500060684) (lf 65920747) (lf 65920747))) (node (node (lf 13904191757451) (lf 21918982174) (lf 13904191757451) (lf 13904191757451)) (node (lf 14911036943) (lf 8949357889481752) (lf 14911036943) (lf 14911036943)) (node (lf 25469519) (lf 15352396292104) (lf 25469519) (lf 25469519)) (node (lf 8813030826419378) (lf 11429460593700) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41759383) (lf 23128202284) (lf 41759383) (lf 41759383)) (node (lf 33201942195) (lf 7894102402167838) (lf 33201942195) (lf 33201942195)) (node (lf 115417) (lf 11425702497288) (lf 115417) (lf 115417)) (node (lf 34560925375) (lf 8386134933005350) (lf 34560925375) (lf 34560925375))) (node (node (lf 87715) (lf 17482447125582) (lf 87715) (lf 87715)) (node (lf 17062194719) (lf 14591636560940) (lf 17062194719) (lf 17062194719)) (node (lf 117411) (lf 16374323223564) (lf 117411) (lf 117411)) (node (lf 202021) (lf 16378886647856) (lf 202021) (lf 202021)))) (node (node (node (lf 18616839) (lf 217441) (lf 16386939738172) (lf 18616839)) (node (lf 31590275755) (lf 17483239062612) (lf 31590275755) (lf 31590275755)) (node (lf 29180138181) (lf 14592989243446) (lf 29180138181) (lf 29180138181)) (node (lf 31871060140) (lf 9018488341415950) (lf 31871060140) (lf 31871060140))) (node (node (lf 27824823947) (lf 27686640707) (lf 27824823947) (lf 27824823947)) (node (lf 12869165) (lf 7895063669542936) (lf 12869165) (lf 12869165)) (node (lf 30119661712) (lf 31703737912) (lf 30119661712) (lf 30119661712)) (node (lf 126707) (lf 8174890991509540) (lf 126707) (lf 126707))) (node (node (lf 23360025) (lf 26221245486) (lf 23360025) (lf 23360025)) (node (lf 21449081638936) (lf 8951420279105566) (lf 21449081638936) (lf 21449081638936)) (node (lf 113307) (lf 6908249828777992) (lf 113307) (lf 113307)) (node (lf 33880641) (lf 8175853332626470) (lf 33880641) (lf 33880641))) (node (node (lf 7392742919) (lf 13214578409496) (lf 7392742919) (lf 7392742919)) (node (lf 17480567059614) (lf 7261197895761964) (lf 17480567059614) (lf 17480567059614)) (node (lf 30726757) (lf 13078996995084) (lf 30726757) (lf 30726757)) (node (lf 210223) (lf 8317004481071152) (lf 210223) (lf 210223)))) (node (node (node (lf 9293627404848132) (lf 218023) (lf 8317831799152708) (lf 9293627404848132)) (node (lf 8199099917) (lf 6063277284020248) (lf 8199099917) (lf 8199099917)) (node (lf 54859) (lf 7261750335934528) (lf 54859) (lf 54859)) (node (lf 17486886587598) (lf 7330600541250574) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27963499144) (lf 13425302336536) (lf 27963499144) (lf 27963499144)) (node (lf 91699) (lf 6766965536346142) (lf 91699) (lf 91699)) (node (lf 7755433910044820) (lf 12112894105608) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34424350952) (lf 17614231336996) (lf 34424350952) (lf 34424350952))) (node (node (lf 41760403) (lf 14182432414774) (lf 41760403) (lf 41760403)) (node (lf 33737762475) (lf 13216704912424) (lf 33737762475) (lf 33737762475)) (node (lf 59095765) (lf 13487288907784) (lf 59095765) (lf 59095765)) (node (lf 207763) (lf 9019316733239338) (lf 207763) (lf 207763))) (node (node (lf 86569) (lf 15414406987806) (lf 86569) (lf 86569)) (node (lf 17331155505) (lf 8951422158153772) (lf 17331155505) (lf 17331155505)) (node (lf 29151847) (lf 13492657610764) (lf 29151847) (lf 29151847)) (node (lf 201017) (lf 15966836652082) (lf 201017) (lf 201017))))) (node (node (node (node (lf 71303) (lf 211273) (lf 14319978842168) (lf 71303)) (node (lf 14107824649) (lf 24465402926) (lf 14107824649) (lf 14107824649)) (node (lf 15696547384002) (lf 15418957791278) (lf 15696547384002) (lf 15696547384002)) (node (lf 61197001) (lf 34393323532) (lf 61197001) (lf 61197001))) (node (node (lf 7048439728771716) (lf 211867) (lf 9023998516062316) (lf 7048439728771716)) (node (lf 31721609898) (lf 14176633773080) (lf 31721609898) (lf 31721609898)) (node (lf 32132931275) (lf 7895895551027278) (lf 32132931275) (lf 32132931275)) (node (lf 33858097) (lf 9023161265868814) (lf 33858097) (lf 33858097))) (node (node (lf 78485) (lf 15419376713758) (lf 78485) (lf 78485)) (node (lf 64047252) (lf 15414394379294) (lf 64047252) (lf 64047252)) (node (lf 111193) (lf 11288263542792) (lf 111193) (lf 111193)) (node (lf 16807942717) (lf 11704606938150) (lf 16807942717) (lf 16807942717))) (node (node (lf 7824008685366414) (lf 25812596800) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062723127) (lf 7895065817026600) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 9023160460562440) (lf 52837) (lf 52837)) (node (lf 205077) (lf 9021515756511274) (lf 205077) (lf 205077)))) (node (node (node (lf 9710085) (lf 217429) (lf 14319978842172) (lf 9710085)) (node (lf 15966585310344) (lf 17479749401658) (lf 15966585310344) (lf 15966585310344)) (node (lf 14114132549) (lf 7894105623393334) (lf 14114132549) (lf 14114132549)) (node (lf 61707947) (lf 16386939738124) (lf 61707947) (lf 61707947))) (node (node (lf 10615537167) (lf 26216570920) (lf 10615537167) (lf 10615537167)) (node (lf 8468059663) (lf 7471889128649752) (lf 8468059663) (lf 8468059663)) (node (lf 25469519) (lf 31730751500) (lf 25469519) (lf 25469519)) (node (lf 25580319073380) (lf 8314941286140964) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 48049811) (lf 13217267744812) (lf 48049811) (lf 48049811)) (node (lf 16930540709030) (lf 7261196016713758) (lf 16930540709030) (lf 16930540709030)) (node (lf 111257) (lf 8314937528044552) (lf 111257) (lf 111257)) (node (lf 9024756340341950) (lf 14315952304166) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 10280714513697314) (lf 30107564128) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25954186911) (lf 6556823253969964) (lf 25954186911) (lf 25954186911)) (node (lf 118435) (lf 12116652214284) (lf 118435) (lf 118435)) (node (lf 197927) (lf 13492657616944) (lf 197927) (lf 197927)))) (node (node (node (lf 39654023) (lf 204131) (lf 7331843934292030) (lf 39654023)) (node (lf 16105367230114) (lf 5921852599843864) (lf 16105367230114) (lf 16105367230114)) (node (lf 31325522569) (lf 7050093540704314) (lf 31325522569) (lf 31325522569)) (node (lf 33349199) (lf 8385307078052878) (lf 33349199) (lf 33349199))) (node (node (lf 14177456430730) (lf 30115962976) (lf 14177456430730) (lf 14177456430730)) (node (lf 17064493) (lf 7895475986406424) (lf 17064493) (lf 17064493)) (node (lf 109267) (lf 28374507580) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 22027464740) (lf 66973427) (lf 66973427))) (node (node (lf 14863981684872) (lf 28496930862) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202774059) (lf 11842310658088) (lf 8202774059) (lf 8202774059)) (node (lf 108187) (lf 8597099701624840) (lf 108187) (lf 108187)) (node (lf 67501761) (lf 8317003138893862) (lf 67501761) (lf 67501761))) (node (node (lf 5299825684777029154) (lf 15413601681432) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740698681) (lf 8950047768608812) (lf 8740698681) (lf 8740698681)) (node (lf 26511909) (lf 16377544461324) (lf 26511909) (lf 26511909)) (node (lf 201009) (lf 8317829114798128) (lf 201009) (lf 201009)))) (node (node (node (lf 22720877191) (lf 200053) (lf 8601230923323460) (lf 22720877191)) (node (lf 6588484109) (lf 7892864646271000) (lf 6588484109) (lf 6588484109)) (node (lf 19696141) (lf 8950600208781376) (lf 19696141) (lf 19696141)) (node (lf 29153841) (lf 16374323245070) (lf 29153841) (lf 29153841))) (node (node (lf 4938833749578622995) (lf 14182424550424) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 10774259678340642) (lf 11840968480798) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 61017) (lf 14311925749768) (lf 61017) (lf 61017)) (node (lf 34423820504) (lf 8316590553594916) (lf 34423820504) (lf 34423820504))) (node (node (lf 49100427) (lf 17480967322678) (lf 49100427) (lf 49100427)) (node (lf 17205419660442) (lf 17477328722984) (lf 17205419660442) (lf 17205419660442)) (node (lf 48719) (lf 16373517940744) (lf 48719) (lf 48719)) (node (lf 198921) (lf 14316489175082) (lf 198921) (lf 198921))) (node (node (lf 14103629349) (lf 12529531120680) (lf 14103629349) (lf 14103629349)) (node (lf 50691248) (lf 12806265531438) (lf 50691248) (lf 50691248)) (node (lf 27037223) (lf 16378886643724) (lf 27037223) (lf 27037223)) (node (lf 220475) (lf 8386961177345074) (lf 220475) (lf 220475))))) (node (node (node (node (lf 75403) (lf 212301) (lf 16248963387448) (lf 75403)) (node (lf 31317118629) (lf 30102569006) (lf 31317118629) (lf 31317118629)) (node (lf 15696546595972) (lf 17481623703598) (lf 15696546595972) (lf 15696546595972)) (node (lf 120427) (lf 16380765699084) (lf 120427) (lf 120427))) (node (node (lf 11278859) (lf 219519) (lf 11278859) (lf 11278859)) (node (lf 8468586027) (lf 17475181239320) (lf 8468586027) (lf 8468586027)) (node (lf 32132402831) (lf 17482429036622) (lf 32132402831) (lf 32132402831)) (node (lf 12956659814015024) (lf 7330463907602452) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 109205) (lf 11842341328936) (lf 109205) (lf 109205)) (node (lf 8470687271) (lf 6767927609027614) (lf 8470687271) (lf 8470687271)) (node (lf 25473609) (lf 8174062599686152) (lf 25473609) (lf 25473609)) (node (lf 130687) (lf 12116922753062) (lf 130687) (lf 130687))) (node (node (lf 25461273) (lf 15420049113160) (lf 25461273) (lf 25461273)) (node (lf 8471211567) (lf 7895890450753576) (lf 8471211567) (lf 8471211567)) (node (lf 58983) (lf 11289062546444) (lf 58983) (lf 58983)) (node (lf 220441) (lf 7330605104653360) (lf 220441) (lf 220441)))) (node (node (node (lf 43324037) (lf 214359) (lf 15970863194172) (lf 43324037)) (node (lf 7930664459) (lf 15418970390592) (lf 7930664459) (lf 7930664459)) (node (lf 5912387943877872708) (lf 7472305472045110) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64109) (lf 7328538956933134) (lf 64109) (lf 64109))) (node (node (lf 9505146765057546) (lf 24465409590) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 14914706983) (lf 7050088977301528) (lf 14914706983) (lf 14914706983)) (node (lf 25469513) (lf 29973575716) (lf 25469513) (lf 25469513)) (node (lf 64349909) (lf 11704337454116) (lf 64349909) (lf 64349909))) (node (node (lf 6414433838244998) (lf 15419380383788) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668436843023510) (lf 8950045889560606) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 63059) (lf 6204150064894984) (lf 63059) (lf 63059)) (node (lf 131713) (lf 16789862903846) (lf 131713) (lf 131713))) (node (node (lf 45437605) (lf 17484863044704) (lf 45437605) (lf 45437605)) (node (lf 34276212383) (lf 7893829403307052) (lf 34276212383) (lf 34276212383)) (node (lf 124611) (lf 14315683858444) (lf 124611) (lf 124611)) (node (lf 208167) (lf 16378886649904) (lf 208167) (lf 208167)))) (node (node (node (lf 43851399) (lf 204137) (lf 8177093504442430) (lf 43851399)) (node (lf 88621) (lf 6555171302161432) (lf 88621) (lf 88621)) (node (lf 8177645701663940) (lf 13219136569402) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074789935) (lf 6274931931766798) (lf 17074789935) (lf 17074789935))) (node (node (lf 28089589385) (lf 34142494846) (lf 28089589385) (lf 28089589385)) (node (lf 23801975441) (lf 14588962711576) (lf 23801975441) (lf 23801975441)) (node (lf 109141) (lf 32002333756) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 16239836557348) (lf 64868023) (lf 64868023))) (node (node (lf 29031213192) (lf 30089971246) (lf 29031213192) (lf 29031213192)) (node (lf 16524801579) (lf 7048716735240232) (lf 16524801579) (lf 16524801579)) (node (lf 8811378329097370) (lf 13074970472456) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199555) (lf 8601226896791590) (lf 199555) (lf 199555))) (node (node (lf 24606232199) (lf 11840994170910) (lf 24606232199) (lf 24606232199)) (node (lf 17071673) (lf 13767013339180) (lf 17071673) (lf 17071673)) (node (lf 61196965) (lf 22832763916) (lf 61196965) (lf 61196965)) (node (lf 199987) (lf 8319478382252080) (lf 199987) (lf 199987)))) (node (node (node (lf 22720877189) (lf 203659) (lf 9023170124238928) (lf 22720877189)) (node (lf 14642600461) (lf 6556133374842904) (lf 14642600461) (lf 14642600461)) (node (lf 28609037) (lf 8951012525644864) (lf 28609037) (lf 28609037)) (node (lf 33873489) (lf 16236883769358) (lf 33873489) (lf 33873489))) (node (node (lf 47003283) (lf 17480959458328) (lf 47003283) (lf 47003283)) (node (lf 48064147) (lf 7048715393062942) (lf 48064147) (lf 48064147)) (node (lf 36375) (lf 9776433994760) (lf 36375) (lf 36375)) (node (lf 33355323) (lf 8317002870458404) (lf 33355323) (lf 33355323))) (node (node (lf 112794) (lf 15419384053818) (lf 112794) (lf 112794)) (node (lf 16793237037) (lf 7471616398224424) (lf 16793237037) (lf 16793237037)) (node (lf 114383) (lf 8175849306094600) (lf 114383) (lf 114383)) (node (lf 198925) (lf 13079533877290) (lf 198925) (lf 198925))) (node (node (lf 7661178377) (lf 15415749165096) (lf 7661178377) (lf 7661178377)) (node (lf 67207856) (lf 14592978742318) (lf 67207856) (lf 67207856)) (node (lf 61197991) (lf 25517649932) (lf 61197991) (lf 61197991)) (node (lf 205117) (lf 26324531256) (lf 205117) (lf 205117)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c962176a380726a8a1aa150a21602f9a05885da8e01c9aa20d5a1aa15183d23019b1d884cefe059620f4418f6d882db1a6a88d123469b163739b253ddcece3dd493f20480c224f8c0221962033498cce3979b2587dcc523158abd865c0728659aa187bda8e6a8a1aa14f86566be61d72e280520f18b8a0148dbe873c27a19e619767b813e13284856a2cf7243ad10a3e34edf10d835632883922d38b528754ca3006801e0f48b6212c4073873807210da1c6328a1c92d1cc5a12c407301c9ae117ac1e617a48d3158a1f66a340732d19afa01c9b2223486a63b748d38738b466a29a8e01c9b228659a668739ac62d19afa18f80726c88bd20d2a1ee686835600781520e49a060f7845218580a26c59ab623481e643a61970d584aa86586160b686e987dc57e15ea1256a2dac62d19afa1eb9a660d285621aa90fb3c999ed43ae1f617a4f2704f84de1c184868818ff12d1c0726c88f266b89b1a2d19a8e1388c42699834a87b9a1a6b186166ad81e618e86ae17a8fc23b38f923b0e1c21244b4701c9b223c98bd2699834a87b9a1a8739ac60d590ea0e483de11486166c59ab6079863a43e81320549a0667b80a201888d23dc8ec63b08fbe0058b4617c50fb6869ab60798be20d2995665784b212a8b7631b8c661a886d66c785ea3ef8ec63dc83ae23485820249a060148202288831a25081b543adb1a023a1e267b4f273c99ae142ee1420844f2701c9b222f4a1ce3c9a1fa6a384de67b4f2787380726c88bd287f80726c89a6687ba1ce6b18f2685082aa1859ab618e86ae53e876a53f4f2787ba1ce3c94edf1859ab501cda6687b9a1a8739ac601c863e6be8ede6c584522efa1c66c289c267ba2021fa85c942dc1661238f338818efd3b7e1ce6b1863e6be9ae287b8ede38b8e226c69b262f287ea3248c5a6a38f276b199ee85082aa13787ca5404edf6b18b9287b9a1a1008be23c98c2221a90b635e90fa3b78f3242e50bf203808e2f5883542ee1ee68699ee018a14208650b726f89c26c2901f203808e2f588393c9cb9287b9a1a42e8ec643b8d7a26f89c26c2869b203808e2f5883d01cda6687b9a1a88283de1149b162e48be201c89be2709b0a203808e2f5883a21a8c2242f8ed63f8869901cda6688284526c58be22e483de87b9a1a01c9b0a203808e2f58f26308886a20d4f270d290b642e8ebe3b18f6e3c988d2000800e085407387b9a1a01c881a201a20a1149b162f8a1ce2e483de0d290ea3af8f6e0eb869a3f78ec640790ee20a9a8a35e469b1a69ac56a2e1ce6a29b1a38b9ae16a2cbca3248c4e3169a8943acb9243aa211882e1ee686a1ce6b1a1c66c28ba6270a20a6c5a20e884cd7a31f8c9a6c6620f10090ee3b18fde1a587aa1724ca32f2a1ce328620b873a1c62ef8ca2872d9ee8729b09881d1063e262036b88ba66c9a11e3888d7a43c8ece3fe870e14384de6c6a1ff6a3a1fb3168c951a6e1421a661ef8739ac60d5808687b9b1a2f283920f7843611486121879a666c59ae26ad9b220d28be218e8d4e3248c4e3169b1e6a3856a1ab83ae17ba1f73dca1f34428fbd87bd9ee8739ac6184861e6b89ab66c88e2e0d48d4e2e7a1e287183de10d84526999b1618e8d6e43a8ebe3db8fba234a1eb00385f1878c8fe6c261d70f4a1d300b84b1873e1ce6c28bd61489b1a6b899ee1459a8e0e2813e31084be8749a1a8759ab6185995687861e74238f09878c80e20d883e877ca4e876cae627861d7018880e04f834e1ab81e61248f8a3af8f2208589be20f61d3310834e184861e6ad9b221ab8b9e38b8d4e1248f8a3af90ea35b61cf67b8522872c8fe6c6502343f9021871c3560238bd60e461c304f99ed86fd0fe3d761bb31b815a12d50ab3b390aa2d261276819b1e0548c6612c61232b78a4a2c74c9b3268b523284f430d380a215983b106cd12e3d041af06b802e06c611f6b89b261f39ac5845e11e849a116339a121847e12684761333429b1984bc09a2f883b1849e1263428ce284c61278498cf284b61b70e2823618b61b30568abd86bc15231684b986ada666a8853a6a361a72be8a5a2638b1d6c4c1928595a8b6a2856a6c7886e6c45a8b6a3886e6a261a30fe83e268f61670b3831d22acafe859489322a889228a619f3198cd1866c6d21838b7212e619731a84b1864c6f2384ce123838b89854e1520cba18f0b88051234cbe20ed48c72348a0a231618b20389d62f3883d861cc623178abd860c2d20b5805185fd116419617b0b8815d85dd116425617331f98a185bc8e6254616b0d5835a11a505b32b913e2478ee73b99059859c85225361633828e71857c77258d615b6949a961009aa5336cc6612e4cd73368b62335615736e879d1b9ca6e0ae42bf12a84b20b68c6a31b8abd0aac2be28482a91b8c6e62ae86e1854c26a0b7832d853c2e60c8614b33d8cea82461470b38321850da1a0a39ac584fdb1e6c68cee6a8613b0d385721aa848984dc3460dc5b7b6de806601699e96dedb7a0159a35) (ReplayFast.packedGroup 6 0x1c3627f0d183e615f83ad878c08a878627b0189a3a0d18ba20199ac60de8f5e43f8ffa1a886d26be87ae1c1627705484b10eecf6e3e283b91d9c3121d962738818f5589bc06268e85026b859533238b4e2f08cce6c88e5e654626b0189a3a0198165899cbb23234f0b4238f0a059624b2ea9b21891e20e3d5623b0d1837987ac15e862ca960bf61872f88c2184ec06268e850267b43bb15886aa12284862ce800a0ee61270d8806268e834612e803e054860e681863202883b56adcce26c7595b2168051654ce226c950fb6c58bfe0f34ff31228f9243f8f5e0db4fdb334830a24481853efc3622d88b720f680321834f3f6c79afa3c0cc4684e4ee30d88ee11afc3621af8ee300b803e0f68b6618346bf0d88ee20f6803202f860e6818b7215086bd3b8cb6230184ba6c785466a34ecf0189a3a01999ed3b1c3462ea836d3afc1360594def3e28f6e12284862ce800a0ec4ddf1ec8705371cf5e43f8beb3fe87051afc4ba6a3463704f806268e80660d18f5618d848e2cc837918dcf560189a3a01983463e48ece3f08636699836a0f99ac518dcf560189a3a0199afa1af9b1618d86626ad4b432ed8c39198cbfe0d6806268e8346655995e0de836a2e38baa2eb83de6c89b0a30e8dc6224866203183d518dcf560189a3a01983461b0837a2cd85ee18d9ac51afcf560189a3a01983462e683790e2c08a86240630e2837e01840733778a0e37b40630e2838601c9aa2018843e6c58cfa3449b1e6c682eb3138c91052c2ee0ba8051018e12601ca1aa6999a8e0d38f3e0e283de6b1814a0189ab618e83ae3dc8ec63e38fbe6b886ae88e8b42122406301c9ac66a8a24a052a12601ca1aa6999a8e3cf838a0f79ae21859b220189b1a3108e2e3b88609018c38a01c846e2ef8062313a24632440636c78072849a1aa0e28f3e0f79a8e699814a3118062182c34e3db8f8a0ec800a12341ff4428f01052c38a0df9ae2052838a01c9a662ce9ac6849a1aa6a3834e3cf83de6a887c607f848e002a2160ea41ff01c9aa26b187c6052838a699a12686a9a8e0d383de3e28f8e3af8ec63f68f721a483aa002a1ea6ad8612850414b0d5838a01c846e2ef9a662f99b1e2fa8bda2ce9ac6849a1aa6a3834e3cf9aa2655995e18e863e6ad86166b89b221f190fa1af86ba899804e18281fe2e28c4e8619b1a2b08e2e346814a1238f8a3b8cebe3fc870d052dafa6c79b26397a1266a38f3e65699520528a8a4228ee25da91323936267849807286a9ac60e2846e6998be66c7835618e9ab66b890fa1a89aa21f1863e6be86323cf860e2dca23e1ff975543ec0726a887c68499a8e0d390f9898cb7232440633af8efe184806268661eb849807286a9a666a3834e3cf838a0f78b3a2cf848e3e38f923b18ece6b18f723f0863a87a83a9897cf923dd8f41895e1421a4612701c9aa26b1a126892c7c66b861278918f3e01c9aa20d5a1266bea24a699a25600b81520749a0650294161579b1e3198c0612b876a0f66257892a25e699624b8499afa8919ac60d5a24a18e9ab61b484aa8499afa6b1a24a18e9ab61b48632891835600f860e2dc84ad892e2463cf80726a8a24a05481d2681854e502624b8499afa8918f3e01c9aa20d584aa12c8c666c785525d5876a5d361278919ac60e283de01c9aa20d5a24a3af8f6e8959a660d2854a18f83ae0ea8be6028a125895e25e054a255897c38a10f9b1689180726a883563448b466c6625b02f84b22d883d9895e2463cf80726a89a06074855650262533b18f02059624b3eaa24a3cf838a0f780726a88152681a24f15585b5892c072892a24e319a13d893cff28918f3e0d584b61a887066b8624b0e2838687ea2470df8389890c6a21c1623f2fca23588ec34a18e85ed885cf6e4418faa16d61ff2f28c91865d0fe3fe4fbb0c681a53cfc0726a88fba01c9aa23cf99ee12f80726a884ca87f438b01c9aa20e290b767b84f66b84fbb2f28f3f6c684fe67b438b0e29ac53c9d1063ee4eeb1aa870517aceea3cf406367b813e01881650e2cf2617a838a3264f276b885ea01c9aa21f18f261479a8e885834e42d86126ad86ae8658f8a3af8ff21c161cb2ff83d603180ca3758dca28a50b767b85ea3c9851e6a3813e0d3a216686806287290b5884cf8a3afa21188cc9be270a20b20f9b09872c5ea2f28c3e32350f3203883d2e7c0ca28a45eb872808e20380726a89ae21f185ea6c89b1a38ba20a0e38b9e20f90be26f8a4e88c86126ad8d4e43c8d7588dce5e3336233655a1d988bcbf230e4ed73b590f635b622b43390f5882e1c687250f343c8ece3fe870d3c9c0726a883560e48bbe2f29b163449b1917adae23c9807217a851e882622702f83d1888d10a3eb621f6c79a060548cd9886c3ca0f3802e2d884b9328cbfe6c545eb3c98bd201c9aa20d5839218786160079a1a6b19ab61f1835288687063fc8ebe3288fba699863a17a621b0d586a212a4f2701c9aa26a3834e88586166b19ab66b899ee1f186ae)) (q (ReplayFast.packedGroup 6 0x189a3a0d19ac62e880660de8f5e43f8ffa1f38e261c3418712f9ae26b1806268e818669983e61988f5a4428fde1f884760018282125856a6c786366c9860a197cc4e14c46371f3869d125c4be6b1806268e83e61988f564418f8a0d18496870848d125c06268e83466b183e612f86623d5910637b86a23d6910a3f78f6e1f88b3a31183ae6c7863212587961ea869d125c4be6b186623d6910a3f78e5e847869d061dac60189a3a6b884be0d8834619781861069b162ff8d6e35d9a066be814615b8635061c0060a084be1988f563d691064428f8a3f781860d8806268e83463cf83ce00c80be2d98c061839a066c786a20518c4615d8495197c06268e9ae212f83460f786623d591063e2865e3018ec26c79a06328cc4615d8146123465f00182826b883de12f806268e86623d6910a3f781863d591063c38f8a16e83620d183da00c809202f9a06051865e6be8ca215d9b1e35286a21248c3e3108cce6c68e5e3b39b25352c0620d8860e1e58d52397862e3529b25328c1460189a3a0d1848612386a230f8c461e48fda6c7465f051871215b8d79061dac618c86561a487ae6be40070d88006699818602f8ca21979a8e12f9ac66b886623d790fe3fe8ec20f686566be87ae3ba4ec302f8f3e32886623d890ce3cb8f564418f8a2d983c23019b1e31190ba0d8806268e834618386a23b04f3f32886623d591063e283620f483ca30186563cf4d6f2ff84468894ca36b183620189a3a0f7841a32883d1061c0066998d6e1979a8e681818615b85766be9b1e3018d760f784463339b163979ae26c9a1323b3c4be6b186623d790fe3fe87ce654870d061c65e6a381460019a6635b84be0d8806268e83466b88ece35e86561988f564418f8a3c3848e1218c461a89b1e3018cd235d83da24485ba02481860c28791198c06268e83461984d7b12f806268e834635e4ecf6b1806268e9ae20019a661979a8e12f83460f7841a6c58bfe35d8d7b6be86371aa84863e2910618d99ed001c65e6a384be6b1806268e83e61f880066818b2f02885660d18d7a0ec8b2e2ce836e89ca1e135ec3463db8f72441910a3d58f8e0db8b3287847e30189a3a0f984be0d19afa18f9ae20ee91063d586633b38369001dac60189a3a0f987e21979a8e0019b1e35b860a847806268e9ac667b80668828661182ce5e3338b4e3238531001dac60189a3a0f984be0d18c4615a8be618283ae4418f723d5910a3e3848e00186611f8e27a0e58d6e01886321f88ffe88c9b1e88f8e5e11a8cd60668d7988cdac60189a3a0f9865e6a384be311856a18291063d5a23254987ca6b862330189a3a0d1a1420db861a8924fff89e9ac60189a3a0f9865e6a387a23979ae26c787ca15a96de16f94351f8db2689e86326b1806268e83e612f87e28a0a14235286a26b8a2323b18e223d8870a3b5d0ce3ff4d4b07e83620189a3a1838d4a3549b226b88baa3b18e223b58f618a0dac61f8806268e83e653a85be4e7627b1fa85ba170a2826c99ac60189a3a0f98ae289e62836b1806268e9b260f9995e2c9a27b4ff8e9a50062572fc8ccd88cc61a6c8620b1a58f5a4428fdd35bcd6e67b61e3051856612361276c88e2e1c350f76b187ca1c1460b15a860942ec1e207e90b9182cbe618250bb0189a3a686806e42e4d7b1fa85d535dc36219583cd35bcc3e1979a8e12f806268e8346019813e35b9b1a3139ae26c786623d591063e284921238f021a8856a6be9a661958fbd198c4be6b1806268e83460de836a2e683e66c586626994d6f018865e31d8531274cdaa20fca6630d8de5197c4be0d8806268e83461469ae26c699ee2e880660de8f624338f2e89e8d6e686865e003860e00f802201381e212e82162d489be23fa209197c06268e83462e880660de8f6243390f60d88b562dc8b7e3528d5212e9b220078e2e88c8d75003c63267b806268e834612f851a6c68ba20199ac60de8f564418f6e0d89956657800e0078046128862e23f9b0a2f3883e20d8b8a2748bda36f88562338a2a2ff8bf21969a666c7a27e6be400f18c99ee6b89ac60189a3a0d184be1469b1a2e880660de8f564418f6e3d890ce3cb8f5a4428fde0d884ba3368b522dd9b1e1978e2e3899b226c9800e6be87ae35e841a3739b1535ee2566b1400f18c9a1a0189a3a0199ac60d1865669983e62f983b600390b9197c06268e83462e880666b19ae20de8f6243390f63d790fe3fe9956657870e33887ae84788fe6c59afa6c2865a197889220b89be3738d7a6c84d6f6b1806268e834612f851a6c68ba267b80666b8837a3d591063dba27a3d890ce43d836207e861a6c88e2e878a2826bea28669983e635b8632180a12612e8cda2dd9b1e0148be602483b5849dac60189a3a0f9834612f851a6c68ba267b80660de8f564418f6e0d88046128a1262f68be22e29b1623f8bba6c24d6f07e83621838d4a35b62870d88656183a19a2d9802e0f6628338b806268e83462e880666b1837a3d790fe3fe87ae) (ReplayFast.packedGroup 6 0x39b4b2f09782b1234e17644447e309982b11f3d0a63d347bb44b900d1ebce8a37d8e351d9c25e853470f2bea1211c2cd8a1afca52378437301d83711a7ce7e3aa96ce5b48cae37d8e491a4c0de198cf6e4418eed196cc0e3028a2918fcc66333455b38283d736e8e6d0eacb7a2d880b20f44377146a1f9061c3460dd40076b1806268e80066a8840a061845e19883aa86a85265ab43ab0ea863e68143ab0619a6619883aa3d591063db9ac60189a3a0019aa210283461538b2e0289a8e0ec855a2f98be26be9b1e6c58c6688f9b2667b87de196418706186620ea8f564418f8a0019aa20d8806268e83460f59afa19586be3ef8ee21a484ba6819a8e0518ca21239b1e3108c066c683ce89984711a4c0be12484720f2466300190b66a8465b6b1806268e80066a8840a19643d70019aa21569a8e14f9ac61ee806268e84c210283d5156dac60019aa21ee806268e840a15699ee196c4ee0f5463f06180060d8815286b8cda84f460b8888f59156c1860019aa20d8855a155a21d061dac60189a3a0019aa21a881866be87ba6b884ea37183a915bc63e2f9a27d124cbfe18243d70ea8f5a4428fae16d43ab6b1806268e80066a8840a19841871a89ac60189a3a0019aa210283461b49a8e13086623d591063e281866c785463118489061dac60189a3a0019aa26a384c210286623d591063e283aa14981850eac0066a8806268e9a8e13083620d18492122814686aa1ee19641870019aa230f8c426c68c922d38bb28809b15001c06268e99ee01983d606180060d183aa1a886d289b9a8e0da813e3d58f5e44190fe3e28ffa1248c3e3108c466c69b1e6b89952325870a2d3a23684743ab6b8a13a0f586623d591063db83aa15b9a8d0eac3d606180060d8806268e834612a84ae00f81522dc8c66183a2866819b1e18c9a6616080a20ea456f67b813e0f59ae284e86623d790fe3c1a269125c1562af43d70619ac60189a3a0f9841a699800e6c541871a4818617e83d61ea81861a884960f7856d18de1963d744970f587aa06186a2125856f6b88dc619844976b183620189a3a0f98495121ca6628a43d76be80066b183620189a3a0f584866b887ae5dc96ba18f849710690fa699448717e81850f5c1861a89afa00183620189a3a0d183de0f59a8e1219a66234849637b44870f784460189a3a6c58b9a0f59a8e061800617e86a26be83620189a3a0d184860f68c066c78c4615c8ff1121dafa6b180be681856e5d587ae6b843d70619afa0019ac60d8995e1b79ae21eb85fa5dc863e69997561d697ae0849b1e39e85863028635084cc06319a1d20f641876be81866b883de0d8a13a1988f5e43f8ffa6b187ae00182126c683ba3ba9a8d084c3de84e86623d790fe3fe82126a386aa43d42130849b16001836212b8c666ad43bb31684ad084c3de1119a666b8836200188d26b1863e0189a3a0d1a13a1988f564418f6e0ee83ae6a38be66c78c6612b41870619afa0019ac60d8806268e83460f583e610682126999b166a38d6e681856e0519ae21eba13a1aa94fe121868a3e3910a40187650f5dafa00183d66a39ae284e86aa5ad43d76be83d61a4e13a6b843d700183620f544974418f5619843d75ab84aa12b88d200b8b620f49a65061dafa6b8a13a06183d66a38496084c0066b18362018821268e43d70d8a13a6b187ae001806268e8346655995e1aa96b60f9841a6999b162ff8d6e681856e05184863e3910a40183d618c87650f5c3620f5803203280c61838a6e3558a29061c3626b8a13a6b19afa1eb828200183de1988f563d691064428f8a3f78692061863218f9a8e69986aa3c097526c7856e196cc0618dda06182c0be0f644971988f5a4428fde06142130f984ae6998b62084437b29b82b73688de5084c4aa00b83d1061c2826be80066b1836265784aa12b802e007803e01181522dc8c661839a066c7863209985861a4a1525d4871e57b400f0d886562ff84460f3400700184be0189a3a0d19ae20619a8e1469b1a67b8ba2019837a3d790fe3fe84966c7800e6c88e2e3389b1633988fe6c99b0a08486a21c39ac6655995e1ea87ae6be8dca0ad825e19687910adcbba203889220b8836295808a0ad42130189a3a0619a8e1469b1a2e8834612f9ac66b899ee019837a3d790fe0039b2238b8ffa1f28709003cd520189a3a0d184be6b19ae20619a8e1469b1a2e899ee019837a3d890ce3cb80060a08362084860a1eb9afa1b4800d084cd520189a3a0d184be0619a8e1469b1a2e899ee019837a3d890ce3cb80060a083621a8800f1869a1a0038212078860d182c1866a3806268e834612f9ae21469b1a2e899ee0198dc60de44970619a8e3199ac60189a3a0d184be6b8851a6c68ba267b80660de8f5e43f8ffa65784966c9860a6be87ae84984be6b881866a3851a6c699ee0189a3a0d18ba2019837a3d790fe3fea24235481866a3836212e803e183861a003460b31983621b48e5e12e8cce33581520568c022514497))) (q (q (ReplayFast.packedGroup 6 0x2bc912a3914fc343f8fc188ccdfe2bc87463658e45888cdaa37a5a8f2c188522619a8d887c5a65d5620b2c1926e03a83220c7878e397819206697725d585ca0f2979e1698cb60e69e550f5cb061e383d540bd04a40b49cb26889c9880cafa2c84fa34378fa216361ef0d58625877cda237861c3189a1c218a4edb005908e3b6455b2c08559876c42e69261d3268820627361c3021839141cd0a641c504b44b90496c1c0d66c14b470d78b4584ec75a84e61ab42e90d1865ca665ee50db43790d985dca122898de11d9c78a2c08765856cb061d9614f2c1a14d84fde4e10ba1593e9d01a3e9613b0e6864d84cd0de3e85b233cf901119bc22608d805119ac66a289866d5b4ca9a2a786e938dcb0638d455b1e185595aec2665ae56cf26ba1dd3f9d1163f956cb2b882fd5afcdf63fc4fcb44b8fc93ffcae63ff507b44b907a28156b736b8db62e256b32b890f95abc9ae87650174069015574c2060be54df44e905743790551a7cb061e2a14d03ac0ea5b28f361a74def2bc876237b4f5f1da87ed03acf5e03a96b204b95d20cd94de4fac22e3db412f0b387ad03ac0ea5b38ace04b96d237d8e7e2bc93ea57496ae5ad912a299912e5af90925b053eb03a96ce2b3812e5b48df639f8af20cd8ff253793ea44a912e42496c25af9b1304396c708b82a95b0ca3e25f8b115adc0ea5b38ace04b96d237d8e7e2bc96ae44a912e424a1325378a4225e8b1148fcbfe30e4d8f86082fd03acd8e574923e3cd96ca03a8336537924329b8de228996b9363d3ea48f8f365b29b125378a4204b96d20b387ae5ac8d962c192422bc80ea3638de22848a52299a11e859a1465b196be5ad819a1c48ac637f96c239189666c84d8f48f8f365b29b125378a422c1924204b96d22bc8a26363a16644a819a44b96c242496ce2b3896e2c4613309796bb08b82b1490d23e3cd96ca04b8e8e5b4523f3d796ca3d3cafa2978f4d3d7d6ba48f92420ce833e5748f5e537612736a8de1848cfe22d290ce42b56af2bc8d965ab8e45363c12e5b48af23638daa28696b25ad8dfe1d18e45847cb068474a1b2868a26847c76e8534f534068f516c8d0f62c456af1d696ad3f3d1023f35a074268f3b4408f39416cda63678b891a7d6ba41695d204b96d21ce83320ce94de5b293ea29b8afa2b88b221a78b1d416d6ba04b96d22c19a068479b225b28ae22c7a12285182765ac872e41661231c4905b4fa869f255812e5b48af2262a1a65b096be1a7884623690591eec7ba44a611f2c19b223d396c96c8d6ba6c4833e5375b1348f92423d7d3ea0b38b06097831e4198f5d04bc0ea368812e5ae8eae3788a1229b8a5e53796ca6c49b1b2c0877e39b8aba0c85b172c0877e8515b130cd95d16c2ce063808b896b1c9b63808d5d6adc5767df5aa32c08e0a1e28e796a3c19a251412f04b8eaa5b293ea1ea8b0248f92420ce833e57494de419825e29ba1468598e5e062819a5ab85ca3e296c216a82ae25b8cb606f9fb1699cbb232449db26b89d9686d0a6428412f04b9a0729b8a5e537833e5b2412f36880ea378412b04a801a04b595f2ec8c3903ecd823618b8903ac0fa5b48b0203a96ca2978eaa3d34f8f17e86e103ac0ea574995e3e396b9657c0fa5b499573ab91131df87f13e3c0fa5b48b0248f92420cf94de4fa825e41982ce8598f5f0628f8a0bc40fb03e96cd37bccb239247af2c1877609d832103ecf5e5ad8d8a5b18ad635887ae5ae8f365b28e8637f8dee31f8e3103ad23e490833653793ea08b82aa0bc80ea03ea18137bcd623d796b636296c61eb96ba3cd96ca3a18a322b589a237f8af2444912244590a6425913241c8b1227389c60818dee5748ff20cd96b25378f6f29b87e137bc9562c182ce0be8a96207895e4fa96be5b0819a21489451ebcad626887221be87ae37b912227b90a641c89ce0818ad63e396b23db96ca0ce95d20cf8276537995329b82b143ec2ce0bf506709c9b113f6c2e2062831d3d7cf5e57490665ae90fa53782da08b8fda2b882f943ed0665ae8f5e0cc95d13f5d01a3f550673cd96ca0b68f5e5748336537822e0bc4d7b35e90653cdcafa2978f3543dd09242ed12e44a50b717e8671401caf2365872e3914f5f5b38f5e0b982fd3d7cd8a5b18f5e2b896ca3a182e62688d6228c9006425911641989ce41ac2060bc500728c8a9a37d89a22bc8d622c4906a401912a44b906244389c623c8e3141ac2e61ba861a0bc50072bc87121e08e4636596b13ffc2320be4ff32bc8d961d78e453f6c33a5b24f8f365872e37b4f8b08a821e0144f6f3d78afa2b88a5e2c78b223aa96ce5b48f6e1c4872e1ce96b257482768514f6f3aa96d21eb91224299072444911644c8af22688dee1a789ee5b089c6260881e5af4f5f2b596cd3d3cae22c84f3f44591113cdcae23ad8b213c0c88e3bad06644590313b3ca6e2cb4ec3440906938dc78209da14d37bcaf237d8e8a1eb8e464448d7b4459131352d0664458f35303ce0a3688b023ab8772) (ReplayFast.packedGroup 6 0x9ba28931ecc7a38c61a32148945248c84624857af020883143fcbc2324484343f884225d979a5e7cae286950c709e90c543fd7a625e8841222c1122998c368a0484343f8842262979e263979a22297a9540d4de247506b20789ca2409047411906d222cc7e2b68a5e23688462b8a20239f8eaa5eb8df632b891e413903e3cf890238c881a2078d6227697a1210d50243f8842222811241a97a629097aa27897a289d8991854c92a57ed4de392484341a95025e9833657e8a4243f888a5eaa1a25e9a2765e788da5e98ace2648e9a2998c362c49092425904a40fa27e2888842854a16589dcace261a2765e6629f8a789c941ad5025e9833657e82ce41a629f85fa29b4258b1121fcad2207887e2724ee73b990e18a5c26a0144e4737d8e4589bca6630d910a23250ff88695025e990fe89b62933058de58a2c5fe08061432f3883543fe1425e99502290888a43f81125e697aa2b1a277896a17e4258e9a2c4625b20789c943fcac643fa2962c46143850828e5406143886a14188dccb624a621b297a1e32b88b1d873c8da2486143850a1a327897a1857c26a08061435e9a15e540a1425ea8ace2908e9a2c4909a3ce82a28a28eba80e614326f888a540820685080fe044979a20c881e80b615f03495025e98a42222828a0cda15e57e619b30183d9857c2ce5e997aa2b3a2962c490fe89097a143fd09685f90fe272615305a89211adc6b62a24edb3b6902984ec3be873612f236891d44bc61210f8675445c5fa19a510b2878de5441ccb21d68e4d43fc81a20790fe5e6510332b891d43fcc3623150ef37d8ded437cbba20b50cf02d8a29432cbc22f18dda28788bd431c26e01450b32588c7e240891e412903940bca6e40b50af2c1a1510afc35e0af50a7365a139423c36286643732eb8371422c35e88650870d7a2590eec35e0ee50830d2a1e1084c35e084501b0fda1a117dc40684b45f31dba15d0d4c35217c45ef0d485ed123c35217d43b30d283b10ebc34a0eb434f0d3848d122c34e122482b20188290dbc3460db49232bb8921273c9a227349c726889c52c4caea2c44e472bc8e450c5caf60c54e4b2bc8e49390caf23904e532bc8e5124acaee24a491f2bb891d249caee249436b0d183693fbd01a3fb4f874068f853c7d0a63c7484f43f884d3b2d0fe3b24f2b43f8f293bdd0fe3bd507f44290ed3fdd10a3fd4f5b4428f59411d0de4114f9b4378f993e0d0de3e04a074408a0507bd10207b5027445902540fd11640f4c4b44b8c492a2d12e2a24f9f44b8f9d402d00a4314ed34238ed13c6d08e3c64efb4238ef93f8d0ce3f84f2f4338f2d3c3d1063c34c4b4328c492d2d0ae2d2502b42c8b492a2d0862a250274228a89281d07e2814f1f4208a05213d0262134ed340a884d07bcf1e07b40173b480153b2ceca00543b70d283b55b0caea5b062270b3a2230978321393caf2393621f29ba221882ca6a88d44930d68491328c34e32861cb0d7a27586ec35a88950672c19065859cb0685961af0d7a1ad85bcc0686761632c0a1616b1cafe85b4cdb0d78cd920bc80e20b483b2038839357c9b6357420326e82010e4c3560e443db0d683d912ac35e12a4b272be8b252c7cafa2c743d30d683d10f3c35a0f343cb0d683c9279c9ae27949df26b89dd20cc80e20c48372038835251cafe2514b2b2be8b29219c81221944bb0d784b912bc35e12b44b70d784b512cc35e12c494b2bf8949250cafe250494f2bf894d254cafe2544e7b2c08e7939acb0239a4e732c08e7168ec06268e460f0d8860d668c2661b9432b2c183290c7cb060c743232c1832139bcb0239b4e772c08e7536bcdae6b14d6f0d68d6d428c35e86e4edf1458edd0abc0523e2825a0ab488b22290a15dccae22c8cafa2968b215d5ce7e3d3526f2be8a5e2c8488b2978ae22be950203a8b223aa97ae5058af22be8b1e255a1a6262979a5e78a460358c1e22250a35e9a29654097a60cd95fa2c1941603a90a21a2977289282763aea16606697561728cd65e785a632d9fcd428d50203a90a25e680d649b50a38a480ea428926f50597aa5e9897a3268c7e80d9ace071a21e7d650a35e994160cd95fa25e8a422ba8aca2c490964289116429903e43897aa5e980d22b28a6625e82ce2c180ea49b8c7e3ae8c9a668a24a8828a2289f8c168728c9a31f8d460fd9e750cbcb060cb62973a697a9851cb0685149e329489e18a4c0ea172a21e7d949e32b989ae08f89e18a3ca9a0be628b091824a57ea24a5dc48572158a298a1c97a31fa10589fe2825e788ca206a27d8a0c85226188cd89fcc7e2368901278cd8a278627b0b382f589ccfda01443272c18325892cb02892626f5e8833657ea26b0b3a241892c2761e3a145890cae60bf51232bf885228a502f0ac82aa28980d23798c16223488b21188da32b888a40b891d3f6cb063f647831e0827619c507341c91213bacbbe30e487f3ba887d88fc18a06480511eec7ba1f95037440903588dc25e04382ad44ad12e)) (q (ReplayFast.packedGroup 6 0x576656b17087ed959c86a2646563891a5351adc6b21ad655f28f98e1956c73a1cb872258e65578ee8165954c75e1d1964d953c09a949654b1d098c1951cc060f465433a98e923a7994d94fc09a0ed653b311834d94dc0a2160a52594cc0b2014652f3138cc994ac29603665272f983b1948cbe20ec651f0548cd93dfd00a3df651b4ee93fe0cd93898dec146150a37a16d651708b82f1944c61e0be650f301a1b9942c0660da4aa32a88a8e0bf650702f81b5191ca6e37a46431918a0219065032998a6e04964ff0a9a3a593ec05a84d64f7316851a87264f33138c0624e8cd193bc06684d64eb22990bd8dee37a0d364e704f853a0d364e332f8e49937ccb625b8925936c3360ce9585935ca2639a8e6e30186660f664d33138c8d933c942254a4cb06f899d8a1ce9a8a164c702b82a691c64c3067a17992fc8ae2ee808220e64bb2ec8bc237641f728f89662c4414f07d814e01464b728fa4b32b38b118d3cdfe8d364af02fa42592ac2761dd8329929c96e32ba4a39278e4227b89fa2c4a2ee247649f44e913e4159a1a24789ea2c462d732b9102365a2d5926ca3e25f9129925dbd6764850a7de649314d84ad923cc32379648b0208bba22b8835921cc5a2f2a4831478c9591fc2322775a3f91f9dba75a83fe68f647f91f83e61059a6991fdaca0fa9e7191ed0da427644391084120fe842a6886443910841e0fb9a51910e442689647776985026fc647301e812591bc946334646b91a9dce1359c1d91ac4de1349b7d761df026f18502761644f18b81fa18344db91aa44e6ef84da6dd644f139a44d91adc2677584d67c2646791984de1409d89919dbca1349b85918c3ee0fe9d91917e45e9189f161379c39918c4e21439bc1917e0627bf84e6705403700d803a5ad645b25e934225a9355915d46a4e683364f264537739c1e13b9f71913c50a760644b31984ad911c39a7a064431019d555e6cc065e64e732b78a4a8804db739c8e7636d9b0990fcaca2c4643b1dfa23d90dcaca25e8b1190cc1a2067805190bcb6a2dd8cd190acb5233464270f68db63018e79908cae6276641f0b682fd906ca8224764172a68a9e1bb64132888272251950323980510c1c75a540423b2b9823a0c1550332f88462369502394623f8faa23d903e182890623f88fa18f8fa832a0c98272863640b5ad8e75901c0fe03b80510bcc2f22a78305027ca7a23688de41e902a0278ed1900c19a07563ff25b91298fecdfe44a63f70b983258fcca1228888c98fbc86206589458fac2de09a83218f9cd96192615f0b7a15d286ce0a2868e6d8f8c93a26663df23689258a5c2728a5510325d88da21191018f6c5ba1fd4b272628b258f5ceb28f5593364c8cb661563d78afa2028f4ca0e2849b198f3c53686b85258afca9e2a6877e8afa3cb1df8e6d8f1ca5a2638b298f0cdfa31f8e398d7e35e0c563bf3818e798eee1be3c163b73228e398eae3aa8eea3b67b385026ed63bb13084ee13a9bbd8edc4d21359bd58eae3aa7649b6e1379d798eae3aa6da84f676063b313084f213a9f098ebc4d21369f798eac4ca1319b758e9c1f209f63a302290f18e7cd968e6ce4e43d8b118e5cad227348b322c889628a4bfb2fe8bf628a63932b189cd8e3c9763c0638b28c8a3a28d959d18dc6360db638725e912b44a8b118e0cb062c087a58dfc49e2e24fd73f591418a3caba8a3637b43a8fad8ddc76a17e96d144ad12a42463732ff83d98dbc01e047506b28d90698dac8ee2a2636732c8e4d8d8c152014508705490858d1c76a36aa34617e8de619a862a18980862ef843e0e4635f8a889298d6c8162af635730c80718d4cdea39b8e763618bf26c2634f1d3a2898d2db0a39a63472848a0e1da90b58d0c386118633f3aba1dd8cec2da8ce632f36e8cc68cb633b17ea33738286e98cccc3637a632f1de9b0a39b632b298a2dd8c9ccc63308b898c8cbc620d631f0b8819e0c748672198a298b7cae288048438b788418c6cdfa2a248432108ae20c1631709496be8c4cd968c3ca0644d4fef2f3882d271cfee449484327188428c2c2322b983058c1ce0a39e630321489418bfcd9e35757ab211a12d5e9cac628c8972207a29d5e8c196014579b02f83d9505c25e3f690663e2502f3688e69271d7a6505979a25f97aa3a697a22b196c2425a17e28c909a40d881e21089ca2718206358902d8becd9639162f730c8b898bcc25e85962ef415909d8b8c95e84b54178b894150abc2620ab62eb21489998b9d0ba4128df632b8e4227e89298b8c84204382aa8b7c22e21062db1e383218b5d05644e8e4d3c0c81e2b48f0227262d308f82f58b3c23e27762cb271907341c8e313c7caf20928d963c7913e390484321094158b1c91e5378e418b0c1a285962bf28983218aecda23ae62b702a811d8acc78a8abce0a39b62ab44d824a28162a726f881e5eba0f18a8d0563d261d3358a1d18a2ccb2392628337d8e4136cca1e37a460336c8602357627f2a08e4189dc07a047426f) (ReplayFast.packedGroup 6 0x31684b529cc0ee0ef845d243c3560d78525241c90629c890d687da1e75167832838a1219d66ab1698d451b3c2c637e86cd447e6aa447677f2b8a41d9dec2da38286ed9ddc6a691567732f18c56323676f16e87fd9dacc5a32367672d88c8d9d8cc5a12e675f02a81195c4cdfa37d971180fe03e76f841e6b35a1f0a38296687675b1488c999d5cdba39d67532d58b723235d47751828a6b3674f1bf95718c6caf68c6674b236895e32fa7479278e4d9d0cd628e557a3257a43d076c196076418f06397a15b3d6ce1d4876260656cf635874a61749e72b996ce279673f21889512afcae62af673b37ea73909bc2d209b673b1bfa3b59cdc16a9b2620b505a2099ccc19a85962eb232a2ea231672f05a89519cacdf644a56bb29a96b99c9cbc68e86723214a62d9c7c4429c6c0b204867172528952214899d9c4e4d28ef8c8d86ccb02382a1b21bb49e742f89e59c3c956077670b9b389c99c1c47a1b267031718f5d9aec6c220c58731ca871e61c655b956a6ba5994ee732da3de3b98d3d8f7ccb68f766ff006801e06966d776884c27b65fd78029ef21ab9fd57c5c22e9b546c308d82f11aac2d60bf46a71a99f167fa86ae81846a71aa9f0a1a99ee11aac6c21aa9fe19bec81226c8a299b4cc8634f61432b296c1295e47e295a1429b442af28482ad9bdc2d6239815d9bcc3620d686757d9df661f287da7e05f677d987d28055f4b7d287ca1ef87da7da5f4b9bc9f4a1f49ff99bcc7c21ed9f459aec71e9ae66ef23388c29bacbba43c66e74f6833a52566e325e896252440e72688ad240940e3038800203954df32b8e4e537a3dd8c6c2c68c666df18b8622354860d485d212485805148cd23248d80519b6e1aa34f66d704582a99b4c2325ab66cf08182f18b4cae60b6a2d19b2c98686866c729689822c766c332b896234f66bf2628b1e2828a122518ab60c7625b2b4a25907cc27207c80519aec7161c896499a7d386960c33a4eb64a73a3a4a58f0cada8f0638f28da38d8b9ce828b94f0328d8f0121fca3621f50cb2ec90c9954c72e95464e71d8a5818ebc4ca9395107365910543bc26a0c74a1b1e28a19130c4c28eb49ab3a090ed07bc9aa07b4ed32028ed1213c80a21366272c0a69d2c9cae22c94bcf2b1a625275cbce275500737d9005935c0c693564ff02ba4fd930c8e6930633b1e1a3398b6c2768b643730d183719adc51a0ee66b3097a11d36bc60636b641b32ba41a3925503253894a21895019abd6c225f909e9aad0da35166a7259884624750b32368ada42c66a30b9831d9a7c9b22048a6e9a6cda228a669737fa4a59a4c5c214b668f1bea3c17ffe00a6fe88fe7ff668b07581ca0448991482d1ca0cd92099a1df2a7eb84c682066832908a3a4d8667f31f8c864a16423294a42191fcae691f667b2928ade27666632058b762048b6a262a6618b3ca4a2b7a2cd99dc5c21ff66733688eae191666f3858abd999e6660bc666b29ba33d999c22e91a60fb37f8df64c060f74368d3133be0f67ea8cee83e66633338941997ccce254665b113839191ad1ae0cd91596c6ccb632b92cd406e4426c6901a75a840e69a5d87203881229a88c91b1e46a76146b33f28a8a193864a1ac86c60fa9d81995c366136850691966531b58abd993e49214a647f295a47d992c80e204810e29a88c16c6e4426a99d9e0fa9e4d4dace7e2e2936a3a68ea63a39b19991c45287066432ae82fd6c6d3324e08da29908a1229b91fa0cd9b1a48d66432c08da226c804e204803a28a91121fc877a945827d98fca6e26c881236a826628a536b2e2936a4ca8e9e4dc663b303877a183536b2e2a63a303936998ee6162e292fe01192c212ea63a49f85c246b663b11e84be4dc8c921bf8c827c2536b4df8e824dc534f4d3881e4da66371429bf998cc37e189662f06388e6251662b9348c8e3148e69989ca322c450732b5907227349d72758839401ce8a40162f730aa2f5988cc8234f661f054a61b31984b1985ce7e1ff66130cd938d968e5a2487660f1bfa455982c3365606607006801e06d46eb18486e9980d90e978d67a0cd958d661c4aa12b801e9785973577972265ac33653a5967661996a659850665c65ff0d8835e1bc45f731c8b890d2c34a17d65fb17e87a197dc0b204665f30cc94ed97bc33e52b65eb55a833259565e72f48391978cb520e465df96c8185976c33a55565d70cf94b1974c3320ce9511973c8ba04965cb2ff83cd971cd4e12365c3019a5a596fcbbe115a5bb01f8391661d986142850266e65b7037a5b33be8f6596bcb62325598765f850e66163bb2c08afa3ae4ffb8ee8ebd3f0cf3232845ef3fe8fc217b65ab0198136969e55688e65a30cd91e1967d6722079669952e54a59f659b1d498652cdcb360d4659761696320cd9539964ccae612658f30183cd962c0be0f265871d898c1960c73a1d797f195fc0b20f4657b02c83c995dc0b295ccbfe0f456e332c8cae5b8656f02580d9576d5da57a87565c255db1d8875a)))) (q (q (q (ReplayFast.packedGroup 6 0x945a951a59c8d290f6953a5493a9a58c3364f669530cd812e4f6694b9b9947a0cda9499c1cdfa1bfa7058a2cdf68a2649f32f88da927a4e10f5c3d62aea2d99b9e9529b9695f0dfa2f611850b736a90b5a56c2e65b2695703283d1a54e5164ea83325ac93d99b9d4969b9833ea53d9524ea694b3cd9495298ca628785953097822e65469472499091a21c27685165633618bb201c646737d8e82390625f89790816dacda239d4f2f3978cd526dcbfe86e45f726c89b62a98aaa17d4ba7a2199123a0990d215cb6230e48070998a6a21544db95881850d1c02e0078121085c02e0078119058c4da919850e1389b69005c9c20d18ba62018f2e88e816208580153cbc9c23d882173cb82150d4cd4e0d4690b017a90a03741470518ca205e8f1a3e569432e681852cfc63a2cf693f0ec800a0d3693b3a2a35da4dc75e8b54e4f44e8e4d906d0ba4128cae2498312906693331f85aa3b966bf262a6bd537c962537692f4e383324ef5e5b0fa840e796692b210833e5086927a47a2ea267669f9a7939da48daf221da079a47ca66297899da46c8e2254691716c9435a44ccae249690f31f95e59a5c8da9a5690b96c8371076c986076690732ca8c5a40c15212e68ff11c8462a3ec0b20f661631e282e68aba162289a61e0cb4b3f8838f2694f8b3e0d468f705484a9574d5d23ef68f30b182521d08315a3bc0966dbc05603744f313c9b6d92bc2e63829aa298786ed909e42692b82720cb627b2b8a279a3acc6a12d68e72c182ce8d6492741290ba24968e37eea03a1029e112caca5e2ca68df250894a21881a593bc41293b68db028854e0ec649702c843a0495d8f7639dba0fe9d596ddc2ce0c944f313c9b7613a84ee7095b7713c9bea140a49513cc50614284f26f55b6fa369b766db850e9255b7713e9b75a36dda26e184f677548671968865a35cd9619368d331a84ada33cd963a591298d9c7368d9492b36e8e79249c92a24989fa89f68cb1568dba12e8c6a39a66bf066a6be2a58a9e2518a220c768c71d6839a7a968c33828e69668ca6e09999a23db8daa887a126186845a95d8675a2ecf3621097665da96ca0b382da57b97521e7873a1bea8b9a2fca5e3aaa201a2ecc9a31fa06131bcc6e12c68b7945833653d68b302c84420f468af0669759a2aca5e3aaa2dda29c27a19c68933a698319e1ce9a621673b0998daa9bc668f30b8c266c258c332b98c1956e8923a18ea263b63a702ea3a58f7cace3a6a7398e4c9628f7587361ca559896ce9e9a350cb29990c943bca328e44fbf28da2590b7c2de43b4ee331ba78529dc6561b48ee23ef84b9027ca7602762a721aa2a5926ce8e92643073658305903c23a903641309aa4118c5caf28c566973a3a6959a3cada9a368a338b9aad36cca0a36c4fa3301863d3d2cfa23d2689f11185d5a26c72a1cc9809a25cea6641689363a8e9664a66af307a6ad6ddc4fe6dd688f8bd84718d7cdf638e4e4f3928e4e2a18a0227ea35d906ce4e27ea419a22cdf639268873a38e9a64568833a38e9a57350a71a290a5a18c97ea18512f36a862601c8de22ef8a12299867644b923da1fc9aa547502b3598d6a40a430308d83019c8c9869c858671d298658d6c9b28d6687b2b38e39a1dc9ba26d860da1cca1e033686f424a43d09bc22609b686b36e877a39d68678bb81f5a18c96e637674b2b2a749a17d8f68a8982d08cc2320aa685b1778651414d05240da82da15cc1634c4a7f25d910232b88da21190528b18a7e28167430d883561888626081a741a14cbc643c684f0cd957da12c2da97f684720795b9275c08a275680f1caa80d8b8d04a8b868430d8835a19f58731ce9871a0fe47a350683b0d8835e1b868370cc959da0cc98a878682f211895a220682b25898f5a09cbc62f089d9a05c96a211816ea0568230df85be14d681f2358a89a06c74a60d46cb0b18dfa1b249c72ad82fd1b2c74a11e86fe32086ca2718e39a05c74a32da35d88dc84688d68130168185a03c7325fb680b2eba239a01c0be06967db240a7da38c57ab25697a9a00c5aa4e4672f2b68e3a2a08901873c95e873659b1d7a59936fc81e626485736f885506cc1b209482c61d0a31a0c588d69cb67ff36e87868c1482f2f1882d9fec39a6165b236c887e59fdc852261a6ed8edcada1c0a3b59fccf763c167ef17ea6319fae06e23f9c1d9f9cc7e3219425656c81265667e307f8ef19f7e32639a63ef262a3ed9f6c81a358a6799f5c08a8c867d323680e59f3cada9ce434b0d2809a1a467cb16a85ae5d867c716a85b25b967c31ce873261765fb1bca5fa1bb67bf1d8982d9eec7321ca98019edc98622a67b3258816e8f762a3258816e0c5a2a28f767af16f85259eac33255c67a7077893a07267a31d2982d9e7c3da2178c0625467672d3a76599bcb7e2dd881699b4493117849211c665f2da88122dd8816997679b629875661767971468c999e4c0aa069644f91386259e3c5a678f678b0f283ce03186599e1c15a12e5d47) (ReplayFast.packedGroup 6 0x5fa8f4e3ad88421ce872e5838e365e0541f22e8de51b9c1161b9541b2588c7e37da93a32b8e424434b239458b223cd88422c28f4a5ef8c7e506a7e657fa6be5ec89622fd8cb616a941e34f90d2435904a42e8f3e84ba25a27e978a919a3f61e297c19f9cb225418f36a6a541b2c89419507c9623d2816a3b98bf52c8cf362968ae22c789569b18b225e788423d294269f9941e2b68eaa50a8df632b8e42434910e9b087d2a4e69d331fa129a72ca0e39a4f4b5d58f49219cb9e219664736a8a293d2cf4a9918e9a3a397e9a69c24a42966473d297e23a097e5984c75a1d197518f4e64618963530cd950d78ec76a1fc5abf98493bd3d2dabe3d29e3a4a0928639f8da2a69960e1dfa3d28d4a1dda69c33694595156afd7e23d2ce9a3d250ff00e804e09fa6f93d2ce7e5088f4aa6990fe2104f4b39f8f4a8778a665ee8da285d807294595122fd80ea035a9a62108c0e8f4978e582874a6af868a5df9e7f1de87f16afc0ea79f8bfe0f383d21de80b26af5e7f2fd9e7e0e6977e1de867979fde7e3889e61a3cc68a78f4f4b3d294217f5cda2299a68e37a4f4b3d29e3967fdad26a0857667f4f4b39f87f239f8f4a03a90ff17187fd3d2c77a5df8f4a2d88c0e12b978e94595122fd8e7e1a2839a43fa8f240b8a9a2ae82fa1868c7e7f568f32fc8c0679c8d0a79d4f4b2fd927e49e8da239fa9ca03a8d863609b0aa69902e39b88421698ca68c987121df877a30397ca582977e5e3816e0e68f4aa3c69cf79c841278f69cb78e85c698569c77be9a5da70de4273085667b369bf2c0a58e9e2a9bb2aa902d78ee9a62105e2b78a9e421ab9e39481d1c60cd9205a6dc33658169b30cf88418f2c33653e432b0ca83262898aba8f269af0f3a58a0f28b6a006a18d094d4fa09494b1352cd4a0a869ab0cc8841a69ce9e3a997e1a37cc4e43f4b3fa3781ad079c1e62cf69a30268be210183b5a67c44648f699b26f8d71996c07e9966997020a321376ca1e37649e708f89e5a64c10a1b95b1f6c78876838698f2998daa8cc48e7239a6c9a62e98a3ef69478a58a299a9cdaa29ba21e2d08de1854ccbe854505fa518bcd3e9cfa641741f707d8cbe424904a42ea27f89fa6a5a62d06241297a9a61ceaa8abcda28ab62b3368a2b1a60c5961fb697f368883da5ec712a2269773688eaa8ac69733ad926da5bc4fe6ba696b3a587369d256af08f96ad9f7ca66368a33e37a8d86360a68e9f76963a478945a54ca6637a694f1b0a23da52ca66448649f2b2895e92742af0ab82b9394c74e32f8dfe394693f24e8cd5905e41690768bb5018e8250068130d8835a19a680f3a38e825d066e70b98e0a1e286ed420cbe6311856aa4f4f43883a2063d08b3a42066a37c19e8e1599cf96dec05e6de666b82a9f1215a9e9996bc5a632d858d8b0c2628b065a74288c5a12584b57e4c25e0c75f8f2dc860d58ee5a67e3963a1c696157e3c7161c996197e2df8a7e48ce27e365a71c7a80d804c136668c50a2e8a5a55d8cb4e96b549f2eaa811526d80e58787425fc4bf75d8a8aaa2e4893156a8d29128e6920ecbf62fe88922948839121cc3a36a8485354cd52362e14a81f8ce28204d53821a096343a09d130cd528ec84c27b34d537649dd61339d81003cd52003981a1dc985e1fa84be6168d8a3268e82320a04d362c00e606876a52696e6600868a9a8400f80498021de985e525800e9b99762527a012600877a6178dfe1fa99a254d8d62805828e0a78d8a616984e3209071804e6a299a985a80486fe354601300387ea805a6e66169762320a00a2f0a0119a8e51654d400f1fa800e01c4e1f008860d003c00e11492ba50f85c238760531db87761834e1f2efa1c2355c6120bc400f355800e3878d539b99761003c7ea01c8d56189862e1fa800e3549dde7a683e65b9845a6bc829608b9535354c626354862e07ea6a17bec4160ff9d5d490de8a0f99dcd355e6e649087ea8058d567bea0062eca0136168c923a08c52313902e6174d57355a011490e05218987ea9b997624908e226165efb3058071490ddc613485067be924281366e7170943d814c626354862e07e87ea814a6a398e985e525ce8261652431b483b9387d85a1fa86fe606876a600924299a9535355e00a3879859354cd523558b662d587ea3788a66525666b1a2949a5b9549f1bf9859525d496526c5c650f54971fa8c3a01c547b1148c39519c6462eda66950ec25e9a84e4341290ba84b832327e8e4107cc2e60c89b7608d81f20bf815290553db12680514eacede1fb4783519a6e651e943a1da85fa36a90b61e082664f6a94a4ea543b9b9947a519a94e525a5164ea943aa58944f1db87f150ed466a539496513a5164ea8a429b9947a303949e3658e7e5268df62b3943a1d6a385519d466525a94f9b98f3651e54679b9947a519949ea548eaea536953519949e9b9947a1dfa969a53e6e61fc9479519ce8e519a952513a23244f9a1aa5aa436290a94da5ad3da0cda5164ea69539b9947a)) (q (ReplayFast.packedGroup 6 0x4df92ee09d8881410c332410833ea2a922d410d042a2a833e89292e5410c80e2dd8b5a1a190421be8c8e7ff5043a2a8edb0cf93711acc6b24d7a8aa3b64d4b3828a1b2be8ae20b6a3591acc6b24d6488336a8a191acceda94591ee1ac931a352910e42e90064b78daa2978881352c6b24c68eda35286fa9df92f9352cd4a4d48ad61ac931a31fa939352c80e8b38ed9220c8823524edb94591ee1ac8eda4c650372948daa9be4edb0cf9355352c332489479b0b6879928dcb060b9a359286cafa297a6f9200cb6a00e8a191acd35a3cd935620086b2489480320092fa303935e27893523cd93562b18a3238d92de3658a361d692a928dce8637da385200c9e24d48f364d58ac628c8dfa200922604b92de655935e36587463a1a385200cf3620047fb2da803a36a82761dd867a1fe8a1b17183d1239cdaa220cb0609da6f9200d3561acc33694591ed193d85e1c698d5192d8fe32d983517aca3a31f8ada2368962211881e41a890241090360a28881179c84620790b10d0c5169964027009877650b876e00994321df80265118026365834265493910d0c5e60d08e8637e8ace1c48a428e145e75ac802650f43430099441012ca363528fbd009c0261db96b26068776600877e617804a3a0a23244c8f3e85f8dfe00392c24ae906690386c26138c7e2b68e3235882f208182263ef805217a9839012c0263cd9859009c342945876e1df802654e981e6188a423a3848288c402794582ce012834200987fe39f8342179802717185c200945e71db877e19285e6608464b1b0a26a4198ace1df8dfa17992ca4b3985690d8c7e4258f3e38c8d620bc820608997a6014983e17acfda0628a6628981d650781c9179c3421c4858f8be848344f9a1a90d447f87ba1c10d0c7761df980a3a387766018ace94587765478a421b083424a592922c497a22558a1a5fe43431dda26a5ff86c2419877e602876e5fb8dfe4a592921c4909242e8e4a0bc820608997a60148cae5fd818a23997f9027c25e9cc404b2908a328909531009c76e1df871211f858e2d7802645392464b2929a2bc8d9637fa51689a91ce4ab90f22b48a3a268868a092835e0d5834201286329d0a6de41890760818fca17a864a19382a217983a203586b20fa809e2089db111fc63241983ca1628b5a00a924a0e4876e4a7a516474804e2dfa05289a92b211f86fe4b1447f1a2804612a929e452880e2009fd217885e64a09d5e7609dca0e8839e120847e20988223b652831a28b762d6a636327a009163e5161b0858e1db981e163928241982ce1dba26a6148ad20bc822601482fe3f6818a2a58ae2288a17a616a44a6b1a69661252831df9861163c76e1df86c21638df637e9821163c77e1638e9a3a08f36617458f0b39066890876e1df8712162858e1bf95225b69822605824a1a28c8a2b68d963918a3a44c913644f8f3e3f39a1a38c864a3cd8d62177981a18a86265e8822666198129308051163d066163818a01482260bc525f28c91292adcab675082966854ab70a3828a6ae458f18c90660f282ce1db858a859826a8a582fe2a5a17a12b99860ee8b7213ca0521fa9e9a7f9863a805458b3d2a516497858a16387121df876e5da8bf649894f65d48d962908dfe1b08ffe2b3912a255895e5d68a1b9cc819a904458f162925e498a94d162d25e94580ea18c839a162a9ae1639e66286858a497875a3ab928ea534a1b03a858a18c925ea6b839a3d29eaa1cf875a28697968fd819a5f48cb63359ec5286ca1a49aa94d163c68a1fc8eb63ab95124a0951a2b38cb237d8d961d6a49aa319506335819a6a38ab60c9458b03a839a9458f4a1c4877e1db978a5e0868a5468d9688c913644e8fce84c858a194824227c97b21ff859632c858e05aa1655eccf4a1df951a88c913e6868eb61fa95124a08ace2c4895625ba402542458b3d280ea94587121df876e5e297821a2951a88c913a84c839a18c85de5ec87ea1698cb216284761ab9e2a9639f7d5ecc77e54687fe1c48f4a1658cb216286ae5e4de9a963a0a95e2cf4a53f979609290a63f391368be8ffd5e0c0ea0e68f4a18c97827a087ea9e3578341983c9497c0ea945978a471868a5e0839a497578b2de835a2db8eae4a2978a1db925e333a9055e2d1c60928f4a499a23244d8fce429925d5e0c35a3d29e815d9c45e8dc8471583c25ea6455d353797c9545ccae39054270f99f554a1c77a36e8eae7f58e6d3ffd2825e0a51654592865838ffe5f8833e04b88414a1e5164a195154a0e516545928258392870cd92854a0d2824a1cffe5f8528394595164a192820cf884250995d25fa86c290e55d35d9a516545824a3d28d961d695d25e4a23244d913e3f39a1a42980ea171a26a5f68bce9d2895690097cd574d7663d2876e8fd819a9d297cd3ffd4262c88a5e3d28f362b8a1e2210a8be26297ea5f3978a32b91028b5904e415978285f913a3928dfe5e48e360b6960e57497da0cc8ffe545578b5e287225e4578b1c4a986) (ReplayFast.packedGroup 6 0x2b289ee27e8b128bba12d013c04e03990a62d68b76045804e3238c0e1ac804600e81b690b90360ce933140dcc7e0ce92a205b8cb674c4f534248bcd045c04e045833645041171ac8f460cd91ed013c0e61ac921a45c86b2487804e32d920d013e42e013802a00e80463d492161ac895e2c28b762da8b5a323903648383da8409eba264833e0e691c204592013d4cb762da86b2039921a460921e3d48cca2c091b53d4e7fe3d451b798f833e47051831ac80e648691733038f51450e51647f50a70cda516477505f2b288da928503731f92353d4d23a3d19235322ca6623247fb1ac80e646291b63d191be303919a039918a32287f93d1caca2368df69294e731da826642d4c8b011803a3228ace1ac8a02456919a2908c0e1db91be8fd8e8605a896e2c4a2e64244e533658cae89f4e17368a42e6a84c8b06a9439280c33e45649f339c934d259c33245947fb0ce91651aec71288946b70b1a8150a1ca668cc40e703982861ad91be4a4a516456804600e86ba459877e06a9b751aec33646b46b703982861ad86ba1a88b760118b5a32384ba9a446bb4e086a22dd80462d684b64a38c9e1bf8c8a7c2847a4b346b73aba6762dd86a201184ba2dd8b5a3278da23ab8b0294592922df804e65587f21dea63a99f90fe299a45a2649f2a82086ae7fd40e70398e164cc86b24c5a51647885ea164c9e24c840e79458e1647892924ca8a421a886b22bb8b762df804e2e180462da8b5a299936a25b933237e8ace2c490924258f3e32388da8f08c7e0cd89e2487932223989a2039860e1ad86ba12e9ee10a1e5164a48e161ac8dfe0a1932a4788a42164921e1fe92da36587464ca86b22dd8b7e2e18b6a2d68aca27c48031e5a1451fed32a37f8b762df8b862da8b5a09d88e629993162118966851a1661c4816a4a8936a85445939458e160a191e24a483364ca42870a187fa164920e04b9295164c2861fe859220087463658a4237f92921ac8b762df8b862da8b5a28080266dd816a4da896e32b905e27892b1280cb762df8b862da8b5a27c8ace4aa49f34daa3fd200c2864a492c11fec5920a192920cd92c1164c28694591d10a1ce3e94592921ac8b762da874e32f8cde45c828647d88022c189f205a859209d88e61fe90362998e7e47c91ea259905d164ccbe1d386a22df804e2da803a18391da0f68d96394913a84c859211e91ca1708a0279786ae7a54a0314e9f4218e9f5d164cb761a8804612e85922809ee527ccb761a8804612e8b7e0138b6a00ea4aa18391da0f692de27c9ee678c8a0318e9ef527cc47a159854247285c279548032da8b7633786a201184ba94586b200e91c206d816e2009d0e72e847a47285c2734853a72b865673886ae740428738f8b6a2dd8cde01186b24a4803a42981b60a148032dd804612e8b6a00e83da1e99d0e7a985667c6428732f8b761a8804612e82860a39cee7bd85661509e7a2009f5d0a1c28642989e29a0874e37f802a013804600e89f20cd918248c49f332f874e37f922e4dc93620b1816e2b583167408f463d4a17e45089ce388a4e10a1d0a632f874e37f802a013804600e824227c8a02091824a48b921636a922240d828666a522348a8ac62a89222299a6f9429c12e429824a4ba50a74ba8d9639491363f390a63658e5244c8f3e2dd86a201184ba2d692fa493937217187fe39fa7ce323a69249f52fb1d38dfe2dd8b7e2e18b6a2d6936a92752eb4b9874e37f92ea460ce869275173460917245951834a4a66545cd29246b86b21d38dfe04b917239fa49d45cd29246ba51645686b2460824a3658e5244c91363cf8fce429916e9db91728f791b54b7dce273b863a72b416399581614b2dfea808863a7a841170458c3676152af3ab9b694aac02a013804600e9231488c02a013804600e922248c89663a191294a4ce164a48f361a89282487529338586b23cd88da0b18aee4cc919a4a4904e2b8979ea2f931644093354a4cdfa20380e642ce2ce4c84e1742c8e1647be51647e50b342c929247b8e161aca5163a786fa2dd8b5a2368ada323941a8968c7e47f910e3aa99d68c650b342c8e164a6e51647d529342c8e161a8995247d92832978b0626c8ae20b3a2de3aaa66d491ce923a7938147bce1694591c142ce51642c51cf43d8bcd42cd0b2385833a47050b338586b242c91ce45391fa45389e247c91ee42592273cfa25947bc96e2f351cf42c8e161ac91ce37e995247f872292791d1473d0b22c18e164e091fa98f92ea88c913e68686b225b880e2f3a47e4d950b33a88e1642c91fa453c25e98950b33a58b0638587aa1a891fe98f90531e5a225410c9e24d84e172df8b862d68e162dd8b6a5d593693b6c81e28ea98a5ea828a4144e171ac90423b686fa38590b22b6941942cc33248e4e172df90421a88b76385a8e62b890b21ac90422df86a22dd8eda385a8e62b086fa5064edb41086a22dd8b7e0cc9236385a8e62b88ed9452c24a8c4a23142cc33e4df507737f8cae3924883))) (q (q (ReplayFast.packedGroup 6 0x3a69465526c73e58b546725ea9668f053574d59a5d19fc86619f48d32348e3150ec02204854271968b9d4e0c5264d9e3aa3d253574d59e8d4d7d79a7a64bfb15985767a54aab79085827df42673808e062aa8b020998a6e8879fd68bd8bfa9a9535b6a684067dd53571079d5d447cc7e447a2594d4d7c632b97dd4d3d6ee1d795d50ebc5520eb533722997ad4c8c4fe66d52fb15492f94bac3fa4ba4ffb3fe83694c6c3fa9fc92e94c1c93a3cb4bab2eaa2394c0c7d21c152ff10ea57d4bec3f218e83af2f983ad4bde2124bcc54694e52ef2ab8a9294452eb2f8a8d94b7c082a1452db849a5c94b4c0de4b3c00a05952c73d6a9414b0cc4e33452b30a592014aac09603752a72ab8a920bf49af26b88314a8c9164a7e5364a6cf7a3c681794a5c4c670952934a492966ed84e26f5529714384e67b352936fa9eda1379f794a0c61e058526f2d38b5233352630e385312afc9ae2af525b00e8046069524b25e9489399ca1e3998941491c15206952377019236702523b63a881e641523723c9c01197ccce18f865d48cc86a8c8522f855879148acc4615aa54e6a2834d488c6da994520f1108e15474c5aa50f517b0b9a335027d17aa2a809d45ec09e45c9179027d2c245e92224a8804e0cf833a474809e483522345e92c2013922a4839222261a64a0cd91d1488cb6a2dd92c2013917a20488164888cce250918206f922a48b920d488d2a648a920e4b0804e2058812488a4ce48bc3365b191d1488cca62da8b5a2dd8b862df936a4b0a14242790da4258f3e25f92c69348c7e34c8d3e30785964928c0e488522b45e804e06680266dd52234b08046336929e8f792620df8529051c576051406f58e9499005c06e005521f01999a1486c06680452171e2a4ad480c05695b432b1df8329224cdba22451ef3689465076c0f207651eb13ba4ed477ce928d951db105949d470cc4e69951b70349b79462c07e9255183997804d45ce6620134c6f0568c6d453e1ba2d8a1c9450e8128754a7f2bc8a7d3b9c9623b950ff8cba86926cc9b299b42ef0bba1b141acad241a50b31cea599429cd4291e8bcd2e7e3820f680c62e7505f3698bfe19150372b990f1385c0b29514df376e84067564d4b3528df284f84261089a6937ccd4a6969e3e10a9e71352cd4a37c83f60fe9ac937ccd4a6a584067d54d4b0fc84020ff9aa5337cd4a3379d8e0fc84027674d4b352a9ce102841a7934d4b7569d561099d69337c3e20fb94252e8c97a4eb4a370d7801e011815286342e3a3d84aa0b88325286cba293e49f350193fa4ff8f4650049df2779eba1579ca9277c5521539d31276c4fe27685521539b5d276dbae1579b41249db926fb85826d148e77949fc61609ccd220c1d697381c91fed4064ff8e86500472b3c38efd1accbf21df863d1a7c76e066a3f517ace9e1cda2890c1c05265680cd07dc9da18789dd039daa2289869d013c1f6039804e0c19219013c04e1ca87fa17a86b235293351accf3601345eb0138ae21ca804e1ac88822398e7e4cc919a2be85ea98fa1a64b6a9364c545eb20390b2478979e17a9315239d26e0134883a5c804d1fec72a01380e63cd92f11cac04e039872a2bea63e0cca77e477472b01380e61caa77e4b4472b01381f603986b20c187fa4c093061ca8a5e3a28ae22c7918a263a2d64bd47fb2978afa3688eaa8ca90fd0c1e77e013c1f601380e64bf87fa4df922e30383064ca47fb1fe8b7638f8b6a332888201381f648b86b2011803a4b081b605b88e51fecb7e2e18b5a2dd8b6a013936a1fe932a07d922e03992fe1ac87121da92c24b9816e36594dd239c762743488332b86b11fec04e07d922e0c1c3324a641f701381f646b81f6039a95a46241f701380e61ac8b762da803a07d83064bf932a0b9876e30387ae4df92e64b08cde0f68cbea31924e17187ed0c1c0e60c187fa4cda9764bc47fb2d68b7632386b22038b6a8f58eb633293828f189f26c68c7e83a43071ac8a5e2398f364a08a1a5e7a1e24b68df24c589560c192a107dc1f69df928107dc6b201381f638f8b762da92c23378cbe38f87aa2dd8b5a4dc8e8a3238ebaa7441f701380e607d8e164a092fd07dc04e03986b22dd8b6a2d6803a4df9306220863233283da25892464e08c8e4b39b1a31f85aa1c9a12a8408ee67aea0ce2c5856628d86da7cc404f1fe804e07d8926385903624986b22dd8b6a3329b1a4b38b6a00e8e364bb83da0cf91fe583925a1a0839a79e503724982e61ac88da2c28b762df8b862da8b5a38593364daa6b21db832647f92ce05a8a42937a2ee90d4927039930624992f21df8eae90b9b69249d14e0cf91dd07dc1f61ac89262578cae83e905d07dc04e1ac81f6249cb7e2e18b5a2c28b762da936907dc95e2b288da24981f63658cae9d141f707d8e364a549271c481f62578aca8fda15a474816a2908b12a44909107dc95e2b28cbe4178df6045a74a07d87121d6a3f605a892642493465e88a6629088e685691d9045c95e) (ReplayFast.packedGroup 6 0x2f19c2e23ba079870e0a620ba07985acada8d7615b31f9679854cf4e854a15a85aa1b399d8c9985ad4a61ffa766326a75a4a4865e81aa0aa32c800d856e1528299e5e99da15731f94a14bdcc9a12fa4862f29f12934813e4bda0a9854c79e4a4a06984fcb5689843232368cae25883212bbcdfe2bb913241d43232bc902641391320c8891d84cdbfa76b84d67ba612f6fe9dae142a009848c3f675d60fb32b9845804c4be80460531d6a2f980eddda70a84d67c3601313ca3aaa09a1f9630ccb232b9829384d8c262c46ef38486ed7fdc74e1d6986d76ecc8e9934a7b25a8a463658a79390c9623904a7b32b884629e49ef27b9dba4435da39f09da25a9535f82a935e7425feb013819a4605fd305aa1cd7d5e32214d45ff09d8fda17f5f431cd87225865f332f2a4d1477c5aa47787361ee46ef8df86ed7b9c9627b9541b2b69419540d6ce5405ef7361a48d5f3c1c28f84ba79508ba5383c05a5f34d5f3838d5d47bceae47b51eb2e691e920ecb4e20e41f3a0e81f174edd3aa235ee73a7a931394ce8e394541b3a29419212ceae9f7464f212864d079c3fe0795ee30d6a9ad7b6c056059493724d8a29248e86623689216a9c8122059aa57b1e00e7ba85767395ebb16f81c90efc27a0ef86757aac18e9ed5d9f7639d9e58d5e2b52f871a52d4923256892172bde2a72b5ea7373a16979cc18e9b25e5f3218c7e3ff4cbf2229935045ccbe045a969795cdaa3795e4f0588f4978dc39a5d05e33251804d78ac6861a3970164ccc7e64c5dcb87d8c9176ed0ba3915db3207a07975edd7a1895da31cd873a58b5d8f1cd9d8d3b2d8a65d1839a6174a0781f9dce0fb9e89212c7361c89819095ceca42a82562128a05662d98a9e29e3d767c7321c99649763c7aa1cba4e65855d8b75a8675761c37e98c9d7b874862175aca2a196a955755e2923515d4335e8fbd2d0cde22d08de974ec35a0d5845d73bcc1e8e35acb211895a21f467325a9ac917fe84219c85fe11c5ce306ea3f5734c4b2007839172ed7fe7e05ab77309ab67b34aab2aa9cc172bdcae5554a0328091ad72bc68253b5bbf2d99bbd16cc5aa16c95d5700db0a40b5bef16c93fd6f2de8e3429e916efcb723345bb73a98e9e6285baf16a897a35056235e9962164cc97a34f4d3731f8d35068e31e0688051610d93232b8cb26105b7b3689b4792ea6296d0e7162665b1b0e5a85917fc5fe9015b1733d9f756b2c16e88d5aa7254804d6a2c12a6b55a833688e7969ace9aa255a176859a6a774850e6e05a6b141850a7085a177199e16140a091684c3ee69659d714d8526a09a7693c7c77688f41f742f81f529ee2c629e8f1d390ccae37d8ada31f88da390903a443a7d941dc75241d593f675993e32d9861675ccb296459ab2de8b5e32459a36bc9dde107a099656dc2e82984e67c4586723e9235615d72a3a19721614ca9e1bc584b962a57a072583f2828a0e304581f7c3855e72d58172a58a9e05758131b083915ffd7fe7c484f66f357ff13284c670b453f5ff9eaa14f9e355ffc53a1529f1d5b3c812205894201344c313096ce5ff84c613e9d895ffdda21389d795b3c4c28ec85069b552974a596ce6f484fa70256cf14384f67d652977d19bfa13fa009376ca0a37644ef13ba47613a84f66e344ef70b9dde13b9f814a4d7fe5b3962e1d396a52bbcaee9f444cf4a484ce60484ca4a558131339f0a13d9bc9133c4fa13f84ce6ef58071539e2d5ffd6ce59753f725d881e241538b4e2828a0a39a814e2da120a59d39473c4aaa3d81560c7516f313a25545ac8da41a49f306787ed1accda2a5442b3a72a789096c2b2096a6dd163e1221a54273473a34d067d8065ff85c227c899e067822e604419f5ff980617089f2266899e04b86c289a85ba45b916a09c81a206780528a5a3ea6c58712163938909cc8520b385c216e9b760c7877e09ca2960469ac693082f249b86b28e8a3f127cd7fe0b386c260185c216e93f66dd831e1df916e45aa41227c53f794593f5604ca6a2cb53f75ff93f61fc877e1b0980617085ba9d793fea2e938a25e980b80e82966c953f75ff82ce1b0a26a60185c216e8e7e1faa222851a75e2848a229bb82f208193fe1e097a64fd58075ac97ff3cd85c216ea51694657fb28c8481579d5e65ba87625d256d75b995e21d89745500c3ce0f48dbaa2947fb3688e6d163c7fa4fb93fe5009406290858d576ce9a5d2534f576934e5b557f72ac8e622544d5f1818d5d0bdc2ce4198fda19b82f55fbca5e2c7576700685c60e097655fac11289b563b1cba8cd01bd63a01b97ea1cf875659357eb619963d0bbc4ae0bb84b15f8e2f601c57db9a797da0cf83324f757db51f83364f3517b1e291795f4c15206a4663036866295357cf2e6841e84d57bf02683ea03757b3311856a0d3579b2c08afe335434b01583495e2c33a5e0c33e52d576b5b6982e3a7985934ed0da34e575318782f151ecbbe51e4fbb02e8fb95bbca6623056db3a9a891583d0322235467)) (q (ReplayFast.packedGroup 6 0x344a0993bacbf21158ee920bd00e81e882e6bc823a7e0900e81e90be777840e13b9c2e01599c6672a0a614d8a1a3d9a1e6059813204f9f129ae8ae60af500f70b823a7e09af240388fe829a08e015825e2c2899224492ba9219f125ff813e0598efe8818f0e4bca0aa24e9d0a025854205e52bb2069c2e6bc80567e09dde13b840e2eba1363d9a1e63be8166002813e0379f12a488c5a899a099403d00e08ea70d403c25e2c2897a87549c72a589c508ec23a0978b0a1c9897a8234727071899d08edaf270b825e2c2900e4aea09a08ea08e26781c20bc9d0a02587269f5a0791c9e75a6bc88766bc9dde1c9a90a29cc4be326423b70b900e23d8a7208ea07924fc13e04d893e7c452bb6bc80560978b0a2ec8376a679f127a6813e0268b6e823899e26481c22449d0a159817a3c481fe3af84be135976251e9ddd20bc82e08ec23a8c8500f70ba0a60bc88fe81e823e9ae4dbf343a0992dbc97a097492f23ea0a51fdc8fa23da0a6a65a0791cac8fa23fa08e229a0791c9daf277799a20fa8bb2a679e99086c292086429b2ff8ee9097c29a9df825d1b9dd8ea269d9d193d88260b839a5c843a70629815097c7260a68e360a6a1d212f87260c2825e419a2b29079c2e8a28a962b989120669a8e9ae9d0a9e7a07a04d9e9a19387f601a83a61ca425f5138b6e36f825e1b9892d36fcdbe80594521a193ad36fd44e51f4b6f17592ba7e04a7323e88f6870493f93d9d091fdcdbe62347272db900e1c99f821fd99c20a69c2e0b682fe2b9a152a639f6629c893d1c9d00e2db87f60a687261e89b6a0a68e0a7e087f687482da0bf82f26fb8ae64d79f1240b9f8270ba1525e48536823a76672bc93a8675bef7d9982d6dac29a7e087f667082da7429f820bf81d60728a962b9811203b97ae264a79e81e9e9a153864d670e7c65c885a660b47f77e0829a8749c2e0b682f21fd82fe1dc876a2b9a28a9db984a7a69792854a08e777853626183e220b973e76c972d403cb6e0a69c2e0b6900e07082fe0bca08e2b9979323d88fa81ea726829500f0a68b6e87485c21c982da4039792156a28a94582fe2a58ae69b2a6ba81ea2560cc97f7640881e639579387485c21c99d0a40387a2382a5165e485c21e885be40ba58e7a685667c4851a829a17231f9e355e4e1d2170982e509c33254d500f1c485be170859658b9676578942615696a694594d21a387e640390ba17a96a1509d5e258b99c667287a2590839a7a6a58e9e28a0ea304b6f2db82994aedbee51f4b6f2db92ba7e091d251f472781a8726509855a768a7be64454279eea4e68ab99111c9d62e59d9da21c9855a59052bb2db85d65f69f1624b4b6f87487fe16e819e1fc87721da800e529945232c839a5e4492f2678f8a823464f60e881e61345db12f85d90a6d9c20b396ca0a643d731aa9010a6d9c287d83d60a6a26e2dba08e0b3864e419804ea0a8b2e24b818a448c66e0bc4b6f2db835a0d78b7a4ae8cd299a492f859a2f22848a2624b4b2f2588976646492f2cba0150a6d9c20b383d60a6864f8b6a2890a6c3d68a283d6670a26e0b3829a0709c2e0bf9f822b9a1d2854a3cd0a6c3d689b99c226482ce859a2f20c98a12289871224b8b2e193829a7e0a7c69f281127ae429b284859607187e670b82f20bf9af240482062b08ae66de829a85fa0a631f88fe2729941193c64e571492f87d990e193cc7e6dea0a50f5d9c20b383d69cc819a288a18a25199c20f5819a0b383269cc827687d830a24b864d24fd3264ca98e6903a6ba888492f2619d0a2898a2224499ca5fda4d639a9e9a24b80a22afa6ba874a07a12f9c2e01a81361cac1661ca81750f5c93e8238f8a0f5a1f651f91d27e0a98e17543d70f5a1f61934f8b25d92492cbe33272b493f0f5a1f60b3864e09d831e89a943d193c79681a864e89f9ff660b43d787d893e2cba08e2e883d651f94521a1a0152cbcda226799c6a47912250f8b2e6dda3e26da4b2f0c6899e21482ce742831e5fda4d67a6854e1599f827c4a6b6855a0a524fd9c6672a226097a2f28b0878e8c78a6e36894264488a2a24f943e8bca66a0d7a9022dd8f8a2cb628b335a0aa83ee28a32ca0f98a2d93a32d985d87de1f644494a651a943e8d391323cfa3c2528627f63598a61cf985d89bc99a9b8a08d89ae3e282a8cb252962634e4816e4e96257a11959d88dca9a990622376c99014d7c53a15085464d761fb3168ee212584b9670e51667061cf29b9b79854c69a81e806a23f92f682959c387399c23cda1f64f759c3873a1523cd99c287de676874cc9a797a0a5670e45652899c22b68c7e8f0a0a6443a1d28c661d7267a08d6d1cda2a479b45874cda298aa4ba2f1a91e81e88ea82361cf854a1cea2a9c2e0bc82065a88c7e8298da298a8bc22f1a4ba81ea42229988f623b969a41a9685873e1d285499c20cc8f4e55c95c6368a25a31f8ada443a1ce82961d38748f4e59d61d38548f4e670990e62e8c7e2b6a3c2829910e368a1cf8c6a62a) (ReplayFast.packedGroup 6 0x7749ae60fa9e8d39dce766729e961589f0d39ddefe819856a7a14a0fa6e8b029d58e76283a7896dade8e757841a79859cb15f857278b59a323da0755f4db9a1429d5d069cc6ea3d815206980ba030894284781ad4aec5327934c438209dce1429c1d23ee7ea23e88f270641a75f481a62508a228474bfb2fe9e9678b85767294bfb3108bfa15a9d01310df0e1609cb51f7ce823a4958d07dca4a07d44ef07987de7de92ba07987de3109bd613b9f795b6e55a64852bb3429f7535fc02e00781251afcd7e1af4d1b89192e92dbcb6e0f883fa7744b6f75784127a347df672a8aa6728b6e07987fe1f799c25b68ea63a685a65c947dfa2a87fe4ae8c423468d2e668a0822fc843e72ba00a7a49cfe1f7854e5b6982d6c2c4be12b59cb2db99ca0795af35218e8252059cb4ae99a2671cbf218f59a3346981f349a091601d3b64ec8e864eb57ff27886992c1cb06a5157cf8a5a16506dc1520c681b5356c02e12c4543224821114ec54272d853a729454315098051b7c462301a8fd183c6de356860d5efc07e97d4b6f2db9f7a0798ce67df5793431867513bc8fe23e9f6e13b9f715dcce0a3819b0a90283c21e456af40ba28e18780714bde23640b52df95698e53eec1523ee52d36799aea23f9add4aec52e1338f492dbcb6e07949332bf8932488a901408e32a5dc8129403c42a0fd9e8d3cae2064204f233c89ae6108a0053c8c42a1099ab93c2c2da864454760785461509d01385ce1668b842a7744e17104840e6b94dbf2f78be67a34d8f21a8835310c4f214d8f492dbcd1a2cccd028274a570dca075293c52287f4a1b31084e6897407701da1bea0249e71429c2d24fc45a95d492f11289b520bc0aa4bd472722e8ee9196c05a29544ef22890bd097e5de037423b91ea435086c8ba1c941e708e865a81e821a2f181e6229a48a823a09a0978f0a13b425f196a07a079a48a826823a229a08e0868bc6777825e12f82ea33da0a9097c65a81e81e6922a09a08e88a6823821a4b78ae6020880e09784ef34a9f81097cb9a70b806624f81663c1a1be84d83ee7a6835a02c8d8d079c65a81e821a2f1825e0799f8213b97fe70b823a086865a81e8bc609784ee7c4813e6bc81e67e0805621a8b6e82388a282681662cc8f0513bcc5a92041e7196a07a097869a0239c2e6bc80560868bc614883922798436079425f70b9af2015865a81e821a08e886a777825e7e084ee1038e16777a50a70b482b015882d1fdc056199cebe9f892a9097dc2e6bc8bc621a825e77784d60dd9f11097dc2e24f9dde01581663c1a1be3bd8e0e826825e7428d6e5ef9e99097ddde70b87f6a3b421b196a07a08ea0a608688a69228dbe823421b829865a81e823a0869f82097a08e228900d097c92e70b421b08e865a81e9c2e20a869a2938bd60239af2015825e12f839210d96ae079c23e0869e9a80586167548f220799fe5097c65a81e9c2e08e882a6bc825e2c28f2a82388a28268a1a19942bf14581520af4a1b196a07a1a69c2e0158a1a3af4f2b23e9c2d286cf063ca821b26f823e805821a754482b6bc805621a9dde142882a7e0840e2868e173d9882f8798efa4b4482b777850a6bc80560978b0a23ea08e228a09a3838f668798ebe199dd0a5f3882d196dc2e19692ba23fa0a6408823a20a865a4ae9c2e7e088fe829979222ea09a0978b0a9219f12199813e01a8ebe3c18efe3dda2064ba92f27a6a0aa10e8e155e4d79270b52bb4ae86594d7cbca3c2c5229964c472f480711cac516987465b20a9c2e01a823a0978b0a777865a7e084ee23da08e22ea09a47a8f668798ebe199ccfa742a0aa06fa3e1196dc2e08e882a1caa0a6777865a135a7967c4465b70b823a20a872a829893e777806a0978b0a23da08e22e88b6826a7967c48f0a82a865a742a212328465b196841a805465b31199c667283723d5a20e88190820d39e9a15c844286ea58a81a86661964f0b5f3920e7429e9a0fb8f423d5837120bcce282a482b08e886a70b9af220b8f0a23fa0a620a90239219cb920adc2e08e886a20b9f826bc88fe8298f0a01a979220aa09a2cc8f063af8166742813e7c4851e9878cfa82a4b3310a8ef633e80de4aaa0aa0269d0a93c9e9920adc2e08e882e7e0886a6bc8f0a5e4895623fa0a601a825e305a4867c4813e0598f063bf9022881935e4bc8b3220a8bce83d909d5e4c8f6823535f04fa3ae0d39e9a1508bfe10fa1ba7424f0b70b9f8201a9dde13b840e0dca90a3d9800a3c2482f20b92bb9d692b948fc4526044baf02182f120bdaf270b806a7778bae23fa0a629c882d295e556383482f24f81663c1a1be93e87f7105a01508edc2e08e9f8220b923e81e90be5eb80829229dde13b8a56826806647a8f668798ebe1fd9d0a82381be8ad529b04d92ea02892994bdc1be048523f4ae9c2e01a882e08e9f824bd9c2e01a9f820978b0a77784ee48f8f668798ebe74287f6932a08d48fc37247a83de0f8a09a7a68bb248f52bb70b88fe829500f))))) (q (q (q (ReplayFast.packedGroup 6 0x191daba3c88b0d086d382086905e19185c23d296ea2fe81c21b14647417821a19144d733c9dd270884d67c1421b4e0821a6154cff3a68e8e52a421b44b9a2e0868cfe490512f7a59dda0f9a00d433d4a63a094a12dbcb6e790a4627dd505f41785264d9905f41785d65da81c206e9aba7c58cfe6bb4b0f2c3947d417cbfa5da46c71b18cfe80e4f233a78ea65284f0b51f8e9a5204e772ef850b142a5c9151c5466ad4e6f3c89f767d1842e6a64e173859d926a6841e7dd4213084876a9124e0710f88ba01fa719142cbfe95c80ca1424d9f95ca5ca00ba8ca2e94d5b7c3863d342cb4e2d48d5a0f4480701f80b25ef88060484c639408de90f6e21e41783d9317ca26a1c4c4794d8f7a2c1cefa4ac4aa72fc9cad02bc0ae433453b14ea9c10fed35a0fe83f66b948e302d8b05225c09a6db464706785cd17de65a96f8c4513bc2aa79343470ffa0090c1cc6e335863e9879d8d068c4ee07981a20c1844610d9b6a78b92ba301863e368854237a85bea47430706881e613b83064ae834617d8c069638c5e0f4979a36a801a03280c61918a6651e899e01c85c297946474b692ee28a45f707983064ae81a20d684ee78b96da66f8bbe2ff947a17d889695ca5ca142c0c6121434707983064ae81a22e98da239b4307068830676c8fa213b81e606883063179e2e66f8d6e95ca5ca00b80c636a83461709e3a12a434726788b22a99b410c1dfe6068c4ee0d19cb60d184ee06885167be41a30d1850a1919daa191834614284ee49b88e20d181e61af81a26f29dae10097fe8249c2223fa071068c50a0d1864649b8cd62fca22e3338b76068a3e21c9a6f60bc8356021861e85d82260c141a32fc8cce2dd8cd649ba22e2998c621fc83560bc8086187a17684981a1191c34614281e613b9e2e5b68b42267864629982f2187a1dd2d0cbbe238c5c260446470799e2e5b683462678c262998bbe0d59752378a1768498d9e4da864639d94423a09445191cb760d582f2021899a238a716068c22618481a23c287a50d1c50a07984ee4ae834616e85c62d08c66912a61a00b801e1918c0e33346473698bf20a1864604784692d0de2e5b688fb30d899d0d1c1e64ae850a13b88fa3428c0e336a44a170834699c82167574347303a44a1708cda9478ee23688bf28678b4275788ba0d14b432518a0a2148b41342c8fa07992ba18f86be2fc985523ec1e64ae850a13b88fa1af819e7a348fb07996da78b84ee0869d091afe80e5769745142c1e613b850a1af84526f29dae01c8ba63688dea284861619d97ae18e9fe23429fdd1afc50a07984ee17585ca145976a44b850a0798ba64bd8da22c08bbe88b8a661af88960bc92a628a861e85d46bf5ff88f9142c1e613b92ba0d786be2e98b0238192d216f8f4a31ba44a22497d20b6a2ae38286d22af850a5eb863a76b8c364379ffd5ebdbb69e198814b4c1e62e98da24b49b6aa478de94b4c1e64ae835e1af8ba63818c663688bf230c936a2df97ad381c1e678b902e30a8c323818e024da46bf07984ee1759f161af93560719b691afc1e64ae84ee1759f162e992f62fca19e1af81c6261a22e2ee92d17a6e41e7a65f177c58e9e3a997417c5d7223a697251afc1e64ae8ba64bd8bf23198da20d788fa2ee936a1afa3a20bc5db37c39f1544bdb6a0709db139be23640b8e6e301a58e35d82f2187912d7f9c1e62e992f67c3cc069639f0e0f452db4b680717c5cb02a6ea2360ac5f1337a8a6604a5f0f00b855a3365efb0bc808618783927aecbbe01c5dab0bc861e8cf80722998bbe88b5cb71149cb56fdd6d2907450b7f89bf61429da95ebc1e64ae835e7ae846a37a8a52a478a665eb88f97aee2f630d86be26790de23e5e9b1aa8cd97a3cda26a15e4f2ad9e3576cddb26f25e37a2095c63a095c978bcdba78b59bf66e8ce666f5e2f8248ce68255db39a88d0a7c2856673f5daf8028d0a8014dbb33c8d0a82742b3a1a82b1317d6da6da8d6e1118c62301a50e96383d21de8dba0328e6e2ac8c5e91b5da3754819d767c3e68025243490a0015bad6e63a696e9318cbf23358cce49b8c62868a22d763cc022515d5f68b819d6aede8a7c0856a821536f6ae8e9e3a9936d6aed3263a6932d68bda2ea719e6168bda2e0fa9efa76b5a2f68b83e66ae5d0b6bb8ce67759e920fa9ae96bbde9677683ea6bb5b6b6daa082342a07d6dacd16348a0915b6d6da8218ce682056db33f8d1682752df5b692dd615db6a742a0060f99dd15d2d74a81c887a6b7574b21b88726b94ea35d298563a88e8a5d15d0b7429b69754dd527749a2e10b9dad754dd52105841a6b95d53801841e6ae5cfb8259f0615d9cf94b4d2d27be9ffd742c4020fb9dad72ec3ce0f28b4e006839172dd75201c48fb23e9ca782099cb6689c2500dd08a0f283ce127a8c22d380354d5d9ca4d55bef73f9b4a1429c856a1ce6aa30a8d15f4d7d27a459cb67283ee1019a2d5b6e55a5b68e8a649574b5d0974a3a59725680da866bb857668059cb) (ReplayFast.packedGroup 5 0xf38a9a2ae8b4e77242670998ba50f1ddda7218576760426700d85c229382f608681a29588bfa09986c61af8c927b18b620ea83d2680801a03280c6105842e0e4997a65f8486774426700d85c23d28a4e0bd821a9729cba135403729382f61ff976a151853a0868d9e2838a760688d5a6a9835a7a3902e2db86b200d9f1609983c6754a4721884d5b316851e2f29cd1293c1a20bd8a4e45b81a208685ca148920e3139f168999d51293c21a0bd81a22939f324e04a4f3018d59135c4d680e42f73c28a4e6a9853a086835a06887fe368902e9588b6e2a697722ff8dea28482f52dbe5627004a4f0688a07958a4d114ec7fe2e943fb3228991086d05e26b90ce0fe821a4179f16068976a172851a148935607181ba4ac8a050feca4e4178da20869f160688b6e0fea48631880aa14e9769196c136196421b417821a26b8f0b06885be32649af3c88f09086c1a20868c4e26b905e4db81a20868c4e323a7522d6a95d432e2523bc505f06887fe49092ba1738a4e0868c4e4b48522323a1ce89990ca04a905d4b4c1a24909b4629352bb06887fe16e821a3138c9284f8b5aa378b5e5f852b3348a6a1490e1b2068516f1708c9944bcbca3234a4f2e987fe2938ba6068821a49b8c4e16e8c91293d12e293821a068916ea4f8d2d48fe07e6b8887681b4d2f48f8d2e3489f7548fdf72349a07d2cbc97a2cb512f068912e293a48614e86c544bd0ce2938b6e1af50cf068821a313a265417d3560674a4f068821a4178c4e29398561af505f068916e086500f1329c1d1e6c2ce1e64e67204881678c421b4bd82190ddcc5a0d796b6a30a1ad086c376340821a068851a2fecc5a26be562324483b00ba36d13bc8ae0208c3a26ba4c620e43772e983761ff44af1da84ad0ddc1a22ec8376086c21a06884ee4d787fe2fe44ef13b81a20868bfa39987fd13bd00e13b83fa11b86bd13bcbfa068821a2f2852241785c60e4808613b505f086900e01c861e2ad82aa601500f2fe87fe068821a2f2852248f4b0f2c38e8e4334c1330480f9318c07e3184bfb068821a2f28ba6368a6290fec3fa2fe9e41399c5222f28b02a6e902e2a68aba7724d033409f7e33c9f75340cd02349a0952fec3fa4039a5d191c942399885e8d2421b4e0821a068864617185be4178ba5191c21a0688bfa19185ba41746472fe81a25da9b46191505f40ba5623148c912fec21a2e985ba3d2a03a1b18cb22c3d4aa3a690cd1b1c6c63a394951b1d85e3a69861)) (q (ReplayFast.packedGroup 4 0xd803a06885ba3d2a4f635b8072a3784d50ddc21a00e81a22f2852210d981100ec21a00d81a200e83c686e83aa2d38b6a1ff83d694383750f5e1ba30280be95c8c610f1c21a00d803a02f87fe95c83c63859f150f1c21a00d803a94380be95c96ae086803600e80be95c87fe39b8ea1099d74a48f403b0868036068803a10e83c61ff8ba60998da240ba8c20f593810f1c21a00e844a00d81be34b43772e98c920dd852500ec486068803600e849214e855a86b938100ec21a10f81a20868036340a4f2077403700e821a151844200d82f795f8c0a02ca5720f69f11099c43a1128c4e30186de333855a1b7a21ea63883a12e938100ec54600e9aa60f1803608681a217585ce1488b0e40b8266768403b0f1821a30183d200ea58e0688c4e0d68cd233382f695890fd0f1c21a15181a295886226a980360d683c62db8b6215d43c7188821a151843611181a21b18ba616e8f4a2fe83c673e46230688c4e1518036958857732485ba26b454700d84871ff89ad0f1ccf280e42f700d89ad0acdd521af42670d68bfe2eca68e30e403729382f608681a200d82660ac85ca5da851a14883c67c5902e6a9835a7b19fd6958841aa679cf90ace9ba2c085c2a1a82b2) (ReplayFast.packedGroup 1 0x88583b100dc21a00d803a06881ba11082f5068c2b22e98da20688377958a6290acc376086803600e8d6e0eaa50e962a86a0ac43ab0dd821a))) (ReplayFast.packedGroup 0 0x21b016841e21ea5b638341e73bea529068c036079403b)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317711826952),(3,7894587888943150),(5,2110114892727458310),(9,25954172462),(13,34418524732),(14,941938596465038347782),(18,1533796184120371208),(19,105667),(24,14315832778760),(27,13219151821887),(28,67234024),(29,53302548517),(39,99886),(43,8670640303837831),(56,18151616032777),(57,34288006815),(58,23129511976),(62,16867739141282),(69,4512340040778287),(74,13766483845257),(75,50687647),(81,3910831337905670),(82,6838640511356036),(83,3500503850672786564),(88,31720032301),(97,20079519484420),(99,3735817411837107844),(103,25950509608),(104,67223612),(105,4294758480640549007),(107,27690344591),(108,999698563033873587408498207),(109,7261129061244550),(118,14251955659399),(121,14253593077222404),(123,14816060118673427),(124,13357128957589),(125,15491466104997),(127,201485),(128,12252775786643),(132,8422353469003431),(133,11565311006345),(134,3699931262226950),(140,55915144),(142,49559945816),(148,3284683118814965783),(149,35880720423296479511119624025877120553988),(150,7612630664557204),(151,1803975879486082052),(153,8177094318133820),(155,93843),(156,2310318101687727663),(161,34424328873),(166,16038525750949),(170,40183944),(171,3897946999360131204),(173,34289602776),(175,4006951485856107151),(183,41756302),(184,13081710253727),(186,32140282028),(187,4601919909507193003),(188,148),(192,57750661),(193,17486879742123),(197,10066995192540174),(199,21381065870),(200,2310319820614704666),(201,25543128206),(202,17626462240398),(203,13078081645710),(208,15691842144905),(209,8310941580283401),(210,1894048284760873481),(211,10492233332577802),(212,21043877537298),(218,20072003291652),(219,20079520534565),(220,20075359784997),(221,34426711277),(222,34289602713),(226,64326293),(228,15691170269828),(233,15209863127691),(235,10351840516657191),(236,10351220965264902),(237,10351222039006726),(238,31858448555),(239,16929599869575),(242,24471752326),(243,30917873831),(244,30914203270),(254,4187236143619213448),(287,16798200715432),(288,51438994008),(290,10492234943715371),(291,21043475932690),(293,4511425704497862283),(298,25009673866),(299,8246431611443371),(300,31452124810),(301,16105367230090),(302,31455794826),(304,16241463478317),(307,31721608237),(310,2003119425784651268),(315,4205392171754400393),(316,31721605165),(322,8213656588865703),(335,4618382753749033519),(336,9024754844522151),(342,34426681015),(347,10351841726713381),(354,3482842190580051500),(355,276136600307033818629951522),(356,26222831680),(364,11566095557150),(374,13217940185133),(377,8604720864841),(378,26267918565935),(379,21799390178355),(380,6803734364970014),(381,17615987755657),(383,595888885037785035719130769),(384,33618519735),(386,156453),(387,17273063298706),(397,21797507452965),(399,34154073259),(400,10911423485731878),(401,620176422372982130066685602),(402,8951012525661760),(403,4041993195083563047),(406,3697387696298505),(407,17486885509796),(408,1024624368480483019780),(409,1298587555850359300),(410,25549431974),(411,13353360888966),(412,22962927590943),(415,595841864648240012910748822),(420,10384342939601924),(422,55675557),(423,14250884808337),(425,8316592448919611),(426,112779),(428,34426704073),(429,2784589848002070),(430,41759295),(431,17484855968296),(432,133),(434,2310247385847847455),(435,5660923447027979295),(439,8425032321684132),(440,25550480554),(441,17479216169535),(442,8809174864835733),(443,1144938178544640932005018),(450,67235029),(451,59091664),(457,16455282543241),(458,16447756389007),(473,34274623129),(480,55648340),(486,17480567057563),(491,25952075418),(494,6904022703862214704),(499,219935),(503,13214574509592),(504,29039080084),(509,2536303820020233),(510,34426713278),(512,8950049662385814),(513,1092918035609064217845897),(522,14254624414374409),(523,7367300248048260),(524,28506688132),(525,30654171780),(526,13764334261897),(527,33081627305),(528,25814925356),(530,8986266843054754),(531,13975215593786886),(533,16180409634984),(537,2272956331818542517910),(543,3665026609351700),(544,2152222140164201843844),(546,27835847313),(548,17626459625643),(549,9293627412716041),(554,16383207117454),(556,4439755275993715350),(561,15970888681608),(564,6363594879814129756),(568,595813474819329260897242756),(569,2199420146695682416687),(574,16041757725328),(577,22829382797324),(579,46226083),(583,11759150178276422),(584,4510277785391630),(585,4293630721249009164),(586,17557083487415),(587,31316582025),(588,2162239627404446094991),(589,2272956331818946997391),(591,31319215753),(592,16383207118022),(593,14321487285390),(594,16383207117966),(595,16383207115918),(596,16383071587470),(601,13421542146585),(618,26267918556703),(619,30115176577),(620,8952115813512346),(621,31316856463),(625,203),(626,11969020535539732),(627,11970670340647444),(628,32801910441),(629,32935873173),(630,4293277223831756333),(631,4295741783590068783),(632,213),(633,9016009993247269),(635,13414058937332286),(636,25953917480),(640,15419375165505),(641,67231469),(646,1967161203803037197),(653,25546276491),(661,2697482936376529801253),(664,59089049),(668,121389),(669,25682597543),(670,2310319818867502617),(671,2310319545199137302),(674,7444245549811274778),(680,223),(681,16455282546319),(682,4293630721252155439),(685,19899906073),(687,17209721459866),(699,2310317276243181082),(705,14253593078798857),(707,34150097025),(708,12393708111573072),(711,30256771280),(712,30244114476),(713,34418826897),(714,67224272),(715,30118875217),(716,8390115696080945),(717,21041730053650),(719,4294759097229713034),(720,8211245356370577),(721,31854777994),(722,7173748923172946978),(743,2273100447004601445543),(744,15413601673752),(745,34150121601),(746,20081802234372),(747,84613),(755,24206461151824),(762,27221518742572),(765,23110638636),(771,66945723),(772,1163966176610920012795042),(784,8317827496835117),(785,2001606497779063305),(786,7444246651476939818),(791,16996028190855),(795,53303467),(798,6849983639570139740),(802,15969948371080),(806,121516),(808,20493313791503),(815,4042308957999513678),(821,66707150),(822,32126883466),(823,15966584522793),(827,4295746327951757392),(831,34129117793),(834,15759890534567),(838,20148912410127),(845,12956661827817520),(846,14960931803013168),(850,15966584508457),(852,16386971770940),(853,91813),(854,31854514341),(855,33081648827),(859,31319215759),(861,15831162245287),(862,196437),(863,13766483842697),(866,16248989605436),(867,30653352009),(875,34289608379),(876,67227847),(877,4620674419198098594),(878,16386944717372),(879,15965227896380),(881,20143412638764),(886,34423820487),(887,11122599109616172),(891,13449243308613151),(892,4185192337487710217),(897,8212343525023881),(899,20080191621641),(900,4582918421191884858),(903,16655125669509),(909,49114783),(912,7931138181757519),(913,13449243309435966),(914,13449243308645438),(915,2003466272061846793502222),(916,6893260551313199671),(921,54625934),(922,17626477227246),(924,25953136281),(925,8213242650381989),(926,17557085609150),(943,18422729284100),(944,215893),(945,20081802235941),(946,4583551050282745895),(947,41759380),(948,14256690570497542),(949,204605),(950,7570571694617),(951,23801450149),(952,53310635),(953,4511031946665486),(954,16455280183945),(957,203529),(958,207625),(960,3665026609326088),(963,199439),(966,207631),(967,3501596492101919364),(969,199475),(970,7017952859361398823),(971,34556714175),(972,153357),(973,115393),(974,215833),(975,213885),(976,13689750181400079),(977,17078469199),(978,45154860),(979,131297),(980,28329629755984),(982,201509),(983,25953136304),(987,48050836),(989,203559),(991,185127),(992,217897),(993,221993),(994,30117273681),(995,25550483114),(998,217901),(999,211759),(1000,34154043047),(1001,171823),(1006,13148410945679),(1007,45656347156),(1008,18500448966159),(1010,211767),(1011,215863),(1013,196407),(1014,21380014731),(1016,204601),(1017,213819),(1019,32939020485),(1020,13449243308617247),(1021,201533),(1022,1550866120972804),(1023,45152300),(1025,26267918565943),(1026,208745),(1027,7323855018547755),(1029,222017),(1030,8174891275718697),(1031,28506688165),(1032,17622429147273),(1033,7516303143849202714),(1034,3728498226572526126114),(1035,34426713326),(1037,30659676804),(1039,213837),(1040,30115938388),(1041,174925),(1042,211791),(1044,8950049662385817),(1045,217935),(1046,17005177570466),(1049,41755271),(1050,3805764097970708),(1052,1182847721010469317140),(1053,13449243297347103),(1054,7444104811786046486),(1055,201589),(1056,5378642594998538279),(1057,12530075127439),(1058,12806295212199),(1059,6732746083607690),(1064,27295045803),(1065,2309720450010488880),(1066,7155734524663464994),(1067,1792762621681473227908),(1068,6768205724679711),(1069,25550483094),(1070,211839),(1071,52529829),(1073,6838365632402564),(1074,18216570328068),(1078,217969),(1079,31328407749),(1082,201515),(1083,23380216818196),(1084,30657317508),(1085,196449),(1086,112799),(1088,44862053961),(1089,26268053302831),(1090,32810053831),(1092,34426684063),(1093,25550483110),(1095,2310248213304866352),(1096,26080777350),(1098,605636479971047367548990),(1099,62248101),(1104,1144975072032787807147140),(1106,605635974511324186832409),(1107,11842745355919),(1114,3805764099281428),(1116,34150385297),(1118,34274632863),(1120,66684558),(1122,13766353039497),(1133,26349670917),(1136,32140284588),(1139,12804953030294),(1140,15412515340849),(1142,20081805642249),(1143,2310319542107140143),(1146,20080192932365),(1147,34285650585),(1152,9291426235685385),(1153,6062934520283692),(1154,6872793553617452),(1155,32124522121),(1157,8988945017814671),(1158,14639439373),(1159,14639438346),(1160,4006951489216804523),(1161,56001593915),(1162,2001149307240846345),(1163,16999530722462),(1164,31861311561),(1165,16245765206028),(1166,7472856580524608),(1169,11772274744966),(1170,15420044124744),(1174,26213949583),(1175,605636479971047366762558),(1176,31735503530),(1179,66707173),(1184,16867991824941),(1185,8985853586402978),(1188,8952248679317567),(1189,31721549869),(1190,1894259597957144077),(1191,1025201040409753293830),(1192,1025255083605281739782),(1193,211),(1194,9293627406422532),(1195,34288009918),(1200,32140283086),(1201,27020857723396),(1202,4258095333309971511),(1203,18422728756740),(1207,8952250567295560),(1210,20217631886863),(1212,10492577332614666),(1213,67239662),(1214,10351840919839271),(1215,30913940105),(1216,21723557159468),(1217,17693038444175),(1222,18499644968463),(1224,8318019688487437),(1229,28509047433),(1235,8949360045358632),(1236,4583130487618054188),(1242,4367733418503521409),(1243,30115186305),(1250,11702210941977),(1258,13288405290661),(1270,1792708966340283141252),(1274,93849),(1277,22829384110604),(1280,8987845910417575),(1285,6836922121267857),(1286,8744171504188),(1287,8672152132096649),(1289,7891757610327071),(1294,7048439057683078),(1299,34410428063),(1305,8602976811067),(1310,16042560676517),(1318,4040791002454978078),(1319,20081801185801),(1335,4512342859349006),(1344,4294759441364491396),(1349,14539958843383887),(1396,542573163413134902472235022),(1401,8948396621594152),(1406,11795577820470334),(1411,7497655012712286216),(1416,1847525192612290509844),(1422,1173569424516829970999),(1452,115359),(1453,8989020060222626),(1454,52784793),(1455,13449243309403679),(1456,24206461155401),(1457,78472),(1458,115354),(1459,62496963),(1460,29712021170),(1461,4583550086860013096),(1464,14178794135080),(1467,14320680929416),(1476,8949634914645544),(1492,125605),(1493,115329),(1496,62246572),(1497,6803113478787205),(1498,30115168814),(1504,5569589186681886),(1506,10878103880238),(1508,2272450765371596149892),(1511,59085457),(1512,24206461153359),(1513,8809134461460),(1514,44857597513),(1515,15418980368950),(1516,10492576661261834),(1523,6836922118378628),(1526,15418974089360),(1530,16794581553809),(1531,59095248),(1533,4042698122697148992),(1534,51438994005),(1535,101029),(1538,9021511193108505),(1541,29706755211),(1543,8319472073996337),(1551,16386434642598),(1552,17483255307860),(1554,12530611211921),(1556,17209580414122),(1561,8317831799415352),(1564,8949636802314815),(1584,14182015360576),(1612,12956661827813936),(1615,34145368175),(1620,81561),(1621,66945695),(1622,9023439901849645),(1623,16317849112744),(1625,31733925933),(1626,3464685946727845919),(1628,4041992231683391528),(1633,12804953034917),(1634,2051486117932719693862),(1640,8316995347183629),(1642,62216355),(1648,15418976682033),(1649,34154074795),(1650,16244131537468),(1653,7755433901120164),(1663,4293417964945825288),(1665,181017),(1668,2995182450250107400),(1669,16248978067501),(1670,220001),(1671,16237696440345),(1675,11429480527913),(1678,14311925762056),(1679,8174203805159465),(1689,31871062700),(1690,14594332738132),(1696,34291178686),(1697,9024755801348267),(1698,2364792042575951327240),(1699,14252096437905),(1704,17556546614943),(1705,62490254),(1710,4294756899263379503),(1711,6062590115496492),(1713,16383070510219),(1714,7158254834196),(1724,17480554709568),(1729,2364610771032135455257),(1730,31455794733),(1732,52769425),(1733,8174883871946800),(1734,5590773032549903894),(1735,2198916445158978658377),(1736,6867993906843250736),(1744,8389301824462990),(1757,49888910),(1758,34426706648),(1771,6633809824243286575),(1775,63823566),(1787,8314800881818126),(1789,49903282),(1792,4620674419475448994),(1833,16245765232700),(1835,16454879893135),(1837,34406224549),(1848,6697905037320841),(1851,5850964174856),(1870,4367730937608620168),(1872,51427709460),(1873,16311525660298),(1876,15964965992489),(1877,3398641051443294937136),(1882,4439367835573112470),(1886,11974940612931669),(1889,6131170222632120405),(1890,2272956331815449743510),(1895,8310941580283429),(1902,8248836120205988),(1930,3356247707654831128),(1933,17484851773976),(1941,32810053815),(1942,4617889892538796553),(1943,88173),(1948,1912884005540003914372),(1951,34426684087),(1955,17626474043563),(1958,62765227),(1961,17693833250440),(1962,2198898610675049374340),(1966,34423818917),(1974,18422728758281),(1976,13081172332191),(1977,8600554855950),(1981,33077702825),(1989,15418976698920),(2000,6555167948570142),(2002,49897537),(2005,7050435822438532),(2009,34405941313),(2018,4295746325535816752),(2019,16174089332370),(2020,21381067406),(2036,22971523833414),(2037,9024756462748834),(2042,34142502545),(2047,31726794808),(2052,7755433901115437),(2063,4259572110838493225),(2068,13449243309403695),(2110,17484865920608),(2117,9023998812868724),(2119,25953123990),(2120,2364179410627099641865),(2123,16239823974445),(2124,11704338509869),(2125,10280714513697284),(2126,16930540704391),(2127,63822508),(2128,47278244425),(2129,49888918),(2130,16248964162108),(2131,25550470806),(2134,13215374540830),(2135,23932512403),(2136,9024747865200287),(2137,41757838),(2138,13378874565253180),(2139,32132126375),(2141,67233943),(2142,13904193068171),(2143,213845),(2144,13353362459780),(2145,12673602937704487),(2147,6838846670838916),(2149,7896234585002028),(2150,32125832838),(2151,32138435755),(2152,14321487286926),(2153,30256763537),(2154,196465),(2155,31858448015),(2157,64051845),(2158,30914203279),(2159,203557),(2161,26486067365),(2162,31452124815),(2166,2364142396675182580260),(2167,34426710232),(2168,59093200),(2169,207629),(2170,22857456779),(2171,64054435),(2172,201523),(2174,4511953608862430379),(2176,34418833624),(2177,199467),(2178,7085412153373329),(2179,199463),(2182,115408),(2185,49888921),(2186,204661),(2187,16455287541928),(2188,26268053304887),(2189,251),(2190,20079520532996),(2191,6838846670840452),(2192,109210),(2194,66940575),(2195,5478633282611466255),(2198,51035537979),(2200,7258445346254863),(2201,62248169),(2204,1792258112351080090756),(2205,7047339814490758),(2206,59063956),(2207,4583551327039701055),(2208,13449243309436014),(2209,17623916018273),(2213,6836922120737924),(2214,14645507925258320),(2215,1182342260393806694420),(2216,2783832318948374),(2217,4619998962016889417),(2218,3534680502528812543513),(2222,34558820544),(2223,17626469597855),(2226,605618033157360828066372),(2228,109243),(2231,67224280),(2232,28395933310534),(2234,4187236623983911048),(2236,41759374),(2237,8530729726726818),(2238,13449243309407287),(2239,33618519730),(2240,16383207118025),(2241,17556546616507),(2242,109209),(2243,6903672856501586966),(2245,1182883853432964804127),(2249,4602202692574348450),(2252,17625260331689),(2254,66942647),(2256,15973700686502),(2257,16793505459884),(2259,26268053304879),(2260,3825114654411085855),(2261,34423818921),(2264,3500820990655270020),(2266,3811453721503371375629),(2269,29712807607),(2270,1911781414990008335),(2271,2236207379969595496098),(2273,1182883749943451889726),(2274,15420046226005),(2275,7158253234184),(2276,44849454606),(2277,23380214458900),(2278,605636407631978352910398),(2279,605636263059049303538743),(2280,30657317525),(2281,6414433838246543),(2282,23666968621),(2285,13378874296009261),(2286,67485376),(2287,17556546639550),(2288,26130613827643),(2290,3284682699118762015),(2291,12805490428047),(2292,4403726886988241058),(2294,17618139962025),(2297,5588936221332890646),(2298,49888915),(2299,15489718362759),(2301,25550470798),(2302,605636407174237379394619),(2305,3500750621911618697),(2307,28639315078),(2308,1922197201079376878724),(2309,49903274),(2310,14539958832373279),(2311,112827),(2312,64072388),(2313,4602480794112179866),(2314,32138447566),(2316,3735817413582200452),(2317,47278244440),(2318,4600510672747176580),(2319,24206461153360),(2320,6203878968185385),(2321,4617535427817791017),(2322,32126884011),(2323,16800081865892),(2324,7330466055092269),(2325,7894102416891962),(2327,16243342474285),(2330,15419375165471),(2332,7048439730082438),(2337,62215845),(2338,61180553),(2339,16937800544425),(2340,8319617181243044),(2342,2292129226040578622),(2343,2310319821284998191),(2348,12393711870980176),(2349,12393711870976073),(2351,31328406153),(2355,4295322396700806281),(2356,62773988),(2358,7472301448931359),(2362,28103232137),(2364,16455819415183),(2367,12528190827145),(2368,14934711012484),(2369,14178668060298),(2370,20072003291661),(2371,32122162831),(2373,153),(2375,32126883471),(2376,10351427123695110),(2377,10351839440555526),(2378,9292596612697092),(2379,17486887374030),(2380,3500680253165605508),(2381,20218434833935),(2383,10351222039006729),(2385,32122162822),(2386,2346201817042747686455),(2388,6768202503454263),(2389,20140715676676),(2391,3826102565609973824),(2392,67230437),(2393,30119664713),(2394,25953917585),(2397,31316856457),(2398,24471752329),(2400,7891764052770328),(2401,2346201810574659575327),(2402,24471752335),(2403,32125833383),(2405,15414409099310),(2407,3826102573792002078),(2408,6874167943152192),(2409,2310120247737564354731),(2410,6877862960653),(2411,5443132182185135118),(2412,150281),(2414,15691170269833),(2415,31317904009),(2416,6877862959626),(2417,21043878585874),(2418,31320527015),(2420,7893139516053535),(2421,3104046132817582110),(2422,4041639275942919704),(2424,6766277552030272),(2426,3717521264260710970),(2427,3031988538779652126),(2428,4041146698897313823),(2430,4584466533713525914),(2431,33603536538),(2432,7894514733742144),(2433,27690344069),(2434,3717731950794407967),(2435,2069391583973744081453),(2436,6556130020716076),(2437,50684033),(2438,32123213450),(2439,32123213455),(2440,6633810855836278829),(2443,14321486209675),(2449,7825802248416918),(2450,14320680120977),(2454,15691842407049),(2462,32808217284),(2463,51206253),(2465,4258728515105497133),(2466,7895479226802830),(2470,8987299652668566),(2474,6633809686799867433),(2475,2309649599555723305),(2476,25953123993),(2478,55677125),(2480,12956662095715888),(2481,30256766665),(2482,14252096430734),(2483,21),(2484,12956659806658605),(2486,13484425395347504),(2488,30118846545),(2489,34274628767),(2490,31328406148),(2492,33065617046),(2495,21244223109),(2496,13288005784209),(2497,5660923447027194394),(2498,23376993233476),(2500,17556546373822),(2501,8389301556027534),(2503,7049060217328260),(2504,27835835019),(2505,31865277077),(2506,605636534014242895994942),(2507,3510866666514041309244),(2508,27824827537),(2509,14252096430607),(2510,48055961),(2511,16383071558791),(2515,2069391371005626440216),(2516,124653),(2518,62218917),(2519,5921439236297348),(2520,31858448010),(2521,121575),(2522,62245035),(2523,34410420905),(2524,62232261),(2525,571672552747907417949413484),(2526,34275423914),(2527,115387),(2528,29173310630),(2530,7825802244214951),(2532,10877042234505),(2533,62218923),(2534,4583551044637720095),(2536,4041987271241266719),(2537,16451784221320),(2538,4041780017594922015),(2539,11911330875537),(2540,44849454623),(2546,15416273437233),(2547,26130613827117),(2555,16792699099817),(2557,3898583416878469252),(2558,7889833462354471),(2559,34288006839),(2560,10464704881176),(2561,11497396838026),(2564,49901219),(2566,4582421288110028319),(2567,7447097408366879770),(2568,31720821393),(2570,7895481355117120),(2571,11546531981461512),(2572,30255718033),(2573,4042272598806004255),(2574,49903267),(2575,12428894231633968),(2578,65631907),(2579,3609645559735943199),(2580,31865277060),(2581,12963877775530064),(2583,1059713568949012528903190),(2584,7261750340919872),(2587,28329629757520),(2589,28368792755),(2590,6849983639568040508),(2591,3526612095375972515352),(2592,17475182051864),(2593,49901215),(2594,13449243309431870),(2599,16037454368400),(2600,2253678104809418547208),(2602,130785),(2603,3104080842330758188),(2604,30916562569),(2605,11832781199391),(2607,66962140),(2608,17626476174523),(2612,33737496747),(2613,5588936221332884502),(2616,4619016484495073321),(2618,17273598334602),(2619,9293627406424585),(2620,3176378529460014105),(2621,25009673871),(2622,30917873289),(2623,8178604278108836),(2624,31455794831),(2627,11566107086878),(2629,13213479754793),(2630,16386830994574),(2631,56992400),(2633,8178195590357128),(2634,7894516610652185),(2635,6062590115480108),(2638,6849948453312692796),(2642,16933231366806),(2647,2236278240056151723170),(2648,7649260838920334),(2651,4256187252598905352),(2654,13453572771215982),(2655,34289586857),(2656,50691121),(2658,7570571694612),(2662,25592264451172),(2664,20217633197577),(2665,10915890115400217),(2666,13217236532761),(2668,13217250433049),(2669,3825115066727946265),(2671,9024751760134311)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32372,get4 s32372 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32372 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0c9e21e08a3206783024fa93924ed939a120c4828d34303067874609b876a39c82da42da3763e3915a09ec27a0c093d91d1e73a454473f067877a3ab87f1067cf3606746539b38fbd067c19e514819e51586520678d9a3a6945a50b8df632c99524e58a4290d909242790ba4368e4a48f8712a604653067945206793c5117c3aa27b94650e5e7662e7419f1cf94a20e5873e1d18ba2366865225289f20098d962788ada09282822c387823f5910628e93fe067977244c91360dfa17e3f3845e75e9b1a11849f30a089f21fc8e7e61846535138e7e47745bb7a0a57a6b543971cf93de366873e1d194a65f889e22b68df6365824a50f8b0e1e089aa3f58c7e28e913244d93fe85f8f3e3f385ba0df8e3275e8d62177862e19482060e58fbe1188c365224ba31cf8d9a52947474d7873f1d18a421cf8d9a52a8d965108b0e1d68cb22b2897a8e64747444873f1cf8e86366908a4ee89e26548ba24778a423658ace1d1925d477c76e5ba89f23f5809d2e8cdf63a18ace2e88d961e093924f591dd4eed3ba46f47471d1897a8fe53bb2908df63658e862b393b946fe5164e1473f5ab8a4250c8ace36691be2c394465ba897a90d8c7e51b90964278dfa1cf8f3e4368e3235898a616585ba0678d461a2839a305979a1fa8071629cd9a46f96ea51199522a887ee1ff98a6501837e117a44e2d9a8fd629c3de1a285a60e69f52a4799895abd4326548d9a4ed54334228d9a4f9525f365943225e8cb21d6a399477d1de49753d71e08a3236593ba9ac93922e8875a44a53bb5aba385422c336422911394593b1422cd9a4448e864225113278878228c8ac64228d9637d875e8e1508b94593b5366cd9a5148d9a3ab91124f7935e3038eae444a51650f93ba52297720f7868a035839a04a9a5a422a58e96299fd4eed43e46991ae3ab8da22998286212a9be4ff81ae524868a0e6816e7284d9b3668eae44493c5366ceae444a5165268e9a6298eae94589e2444878263693c236693d25dca76e1a280d66a24d9b459915e3ab8da20a186b221293ba3058d9a4f558db0cd98a73a68ace3aba51644493921ff97729db85960e698a64e898ab31fa6ad629d15245693863ab8a66212a9be06ba26272c577306787fd576de8269e841675d53c74f1a5164e5535f94593ad234cc7e234a4352e7e8fe30c95d9238c81220388bd117cc3630a8dd63738dca0d8862e189a44ea1d8b7e2e7845e20ea2764d788e15abd7724f0875a5ab588b18b81fa189586361893ad61ce27e1d1874e60058635148fd650f58571d0965e1d0981a1d5986d604c3e66925807786a0421059b2d252e27e252874660657e35f8875a1d7962d5f8e79a5a94fa78e48fa696b57d33a098d55efce82629579b7b89e655dcc75e5ab42bb2828a220ae57673aba2bd3b0cace2908ec15b6d3b25b694a1526d6da4ec47431d096421d298011d0c742526473f1d1873e511494b1d6a27d217c946252885e18f410304081ca077898698144d702284d50f8c3e25d99e5a84843e35d99a4a0f89a795d9dab27969da55d2ca3a27356eb1db81f20bc56db0cd93e14f1c3364f156af50b87624f14fd7a69875a3f5a2f9496d25a4605617a5b9a99576c52614d849e323557f13f9f7150ec03250e551752f94b68d394d9535cd6238ba85637954973a398a94eace4a8be8cb258553833a68e8e5aa536717e876a4458f8e4ea9d794d7c07e01e862d31ecd6a31e535b361862d4d5cb6a2dd8cce5b352ef26481dd0d8c36287b497f5b0897e307a83d4b6cce27ec51df1d6873e55e50bf42785a6436923d135d0be7d540e71e280e6135a6e538ee16238e4e772589515399c43e39d4adf3a491dd0b2ce6690441ef0b281ed07dcade07d4b431718b411f8c0563af41b702e81b5096c7e209652d33a99bad447ce9e4474e433a08e410d2c4060d252bb357a2f637952b38ea9d4613c524317085c6162523f3a69931473ce8e636403700d9f8145bce7e00d514b25c9471446c3d219a50a70ce90a543fc0fe5d946230cf833659f45e31c8862107bc5e207b43d785983d66dd50cf4ec833e52050b30cf955942acd868d5443330780d610c50a70cf94bd366c5a63fb425742a8d9a095505f28ca55d3fbc96e32d90a53c8c68a9114e170b18e153c2c33659e4ec30a89a062c44ea30cf94d539bc9a22b5902538ee44a4738a266a14e171d2a705367c39a7944d2f3fb90de01c4d03207957d0eace820ea4cd31a29449302cc0a6bc4c630fb9a79302ce923a794a92ffce9e573449361c84912fec7de5644b6f64598be64198fa29396792bbe6f294c97912a0c73a7d04a4f0b18aed283cada3ef906a3b08a824468e391b1caf2452464b8a5a145188c7521d3961d15dd8c21924547054a50514ec0d60124493124a54a622449342c8491135e61e8fd4493954963d121cfbe41a8ec22a0911a8ed444b40f8f3e9cb43db0cc93e50f5c2761e543c786aa6210eacc7e85a42f74e583324f142b32bc8d968aa9005) (ReplayFast.packedGroup 6 0x128c4a26cf850e72544a314185026d643bf167953d0e8c50e7f2439f1379ed10e5d38a68784e22ad4303841850e823427318683bd067d94a5e99929012c19e170804a95a877e7fa82f21db827250589c641987761b0866e3f6818a85e8a122888a261288302a089ef632343030729fea612a4722209a8e3798cd630442a3290a4b109ccb5e0d58b7a76e404b0a8a51609c819e17087ee1c482f208187fe3ab8e7e3cd89e201296a2571994e61699426348af60918a4e8d389a22b482c637f993644c913e409a17e1f388d63ef83169cd9921012c2a206785c21ff8eae1fb87a618ca51609c87122438e7e0bc8f361ea8ada0128df60e586c2089839e633984e5a693620b189aa32c824631fa2a244c913a64b8fe63cf90da0638e320758d622558d3e16983025cf439f2b68226081890e0e884d60e7965e58b9686750a34d0e7c90e0e88a3a37d8af236a8632091839e0b18c7e29390723598d6a163913244e913e85f8f3e39b90da1f38fbe27283aa23588ea0c5983a646816a32c81ca5358d3e28285a6933972e49ba4d2a08458f37d89aa3918e4a4af92b660e89fa3648caa25d881e21f8b4a3078cfa3f886967d343030df83010e7d8c60e798190e8ca3a37d8a66163965e58b8c7e8d38cb241c913a35890da2749e560e895e1163ca6628e8df62bc8daa091858e0b18c7e293907217c913244e913e85f8f3e39b90da1f389ca0ea88d623a8316535816a9b2a0f917ccdf626a8e4a39c9845163ca6637d981a31f89aa32c907244e8d6243689d2795970e0e8cc161698d350e7cfbe35e89a90e5c20655c94d247d95ba2e88a4e44c95ae85f8fbe56781da9c8866d012c19e0bc820617087aa4df95ca635985e4de93765a9994637e82c631f824628e90728a88d6635a86c2089993a06381d6072895626180d2649a38e41a804a3078c1a237858d0a8c27206782f208185c21ff8eae39f8f369078f5e9458ae60a896a2571994e61698a2650910644c913644ea17e3f390563efa9a69ec992232f97410a8c19e9078ae62a5a5161708f5e1a882721fb87120bc820624387fe3ab8e7e3cd84be1ea85f21de8b9e44c913644ea17e3cf8f3a3f390561b082260e587460a8989a6138fd65cf42a32688a3a3ef83aa2fa82a260092e6623a7b279c98950a8c24631f8df68c589ee5b9868aa3582a20e8839e1018eca21349ef9ec8fd65cd924e79c972d0e5e8220df83951dec19e9078ae62b08a961708f5e0bc82063cd937e61796a66518c7e0918a3a1b082261de816a063a0fa64e8962179a2a29ec88da3b999262a1904e169907240f9746358890220697e91ded94607581ca27c933603c80ee02c89ed17cc20653495ca47d953656e8b9e44c913a85f90563efa7b21b082265679e7256b4273278877a94585f206785c21ff8eae39f827229083365aa9662120963109cd576573953a56f897a09c477b17c819e17087ee1c487fe3ab8e7e9078f5e9458ac22b9877a29083365aa9632591897a32ca39d1ded5ce54e955a42d95bd17cc19e17087ee0bc820624387fe3ab8e7e17ca5161b089e208987121e98d9a29083364228df63d1a43642490ba3928ca632c877a1cf9625422cdaa59996365a78dfa31f897a90d97a641c909e5a38d624368a6620f9e5657a8c169aa4d9b366908a54597fa533508b3d18f8e47c953256a89aa063913e0759a1a261a1425664f8f3d1897a37d97a62f3909242e89aa392952e54a8e73329873d366cace2ba957a57094da37e82c62688a3290d8f8ea07909117ccace06785c21fb87120bc820624387fe3ab8e7e9078f5e2a38a922a58ae6945908a4448a423668a4206785c217c964a5a7a4365e990965a3a17e29990ee2728d6220697ea9e28e71366cdf6366a435444d4da52e94b653390b73658cb225e8a328e6508b06782f208183361b082263e38df62b3897a3d1908a55491f256a8d96063a49a9b29599422cdf62b38a322f3912a4248d9642ea87d3e3d53e57091fe28c97a690d95a6424904a9ec9e7256d4ecb2588e7632b90d234c49f3460805205289f139cd5ea0e685a6a3c4d9b43d93a92e8e34e54d4b9f37da2fa3928cb260049ef61799263b2974620785a67914747590962e3f595e11cfdeaa1b3c04e26196cd0c0c626177852611d86cd09ec656189419f3cd819e04b83024f88302067812e4f78e9a0c0819e04b93de1cf87460c08a42067812e4f093e690d909242ea34e09e93c91d1c3021d1477b58896291d1c19e04b91bd0c0c3022c3819e0c08e7e79f43030c094a20c08b9e51a89ee1de94a6091819e36a943e2b687520b18df62bda34e31fa2a244c913a44f94923cf90da1f3a3c238c831605a89e21e08e6e2358746255897686892492e7c9ee1de827927cc49a057477b0a0830246b91a6067877a3038eae4a1946a50fa3da522874a4ff812a6c149ef0c0935d09ec19e1daa81209e43031cf83360c047479c58ca65358a0aa58427b067826e04b876a0b690b68dd8f8e4968279)) (q (ReplayFast.packedGroup 6 0x1659e7e6558c0e3ff825a27881da2b189a23d285c603a81b297282520cd95f23c895ed094ceae79f87fe17189e207689a20968ac63ff8c0e655859606ca5ca2d08c1603a8f4a53e94f60e68fee576950a92f884a7ac881e54141b303a825a3d28db21ac85ba0cd94fe09494fa53d95065b0897e1ad909232981b254245bb03a8f4a52c95f257b95fe1a2839a03585b9120c2ca4a3928a50a831658442cb21f82f208d87ce1d48e369458482210825a28c8f4a0cf91ca47194fa4e3872e36590663ff866e23a8fda062895625782ca54247539458752120884297582591f3c752120884238f825a0cf87ce57d926a49994fe50490525058f6d1f3cdfe945825a12088420cf875228c8ac638f91ca47194b24e386c20c594fa200963a288a296257895698b95091d4c482210833a096469f0e19359120c7ce1a78482096833624644831d496ba12047af28c8ac623447539b38ffe1a7825a1d48d6243b90620cd90ba26a94f51d4c4823ffa3460d8848209b869e0968f4a1eb94fe1d4938e1b08f8d1a7c48204b93be1a7913e68689d11a7cffe120825a28c869e04b825a3d28cb28d395f69c080ea42fa4351a7c48204b95ed120cf4a120897236589d242490ba27b8ffe5afa0528a0869e32b97591a7c69e57b49ef3ff89723d289d242490ba8149409274cf4a096897a2f3497350384820968a323d28ffe90d8f46424977642e869e25c491b9459505120c91a5db825a28c8f4a120974d246cffe37d8d960968a322b18f4a984a3851f3c91a1f3825a2b18f4a5b0909242e940a3d29106503497325c974d246c91a0968a322b18f4a5b089d2425491b0968ac63d296c242487ce50290ba3d2a34e50447cf0968ac63d296c242490ba3ff87ce04b891a27b89aa8d395f527bc12e096a8b657b491b0968f4a3d7a70216598aa03a47cf3ff825a2b18f4a5b0909242e904a24689721f396be57b47cf57ca5161f349733d289aa44195f1246c25a3d2891a8d391065db869e3d19775246c25a5d38026394a8ae6dd488b6af82591f3e3ca09647af0cd825b09687ae3cd88411ebc7ae1f3825a297888a8788b22262a5160cc8972542488b222a5164e3488b0cc87cf09687ae2b8a51643e8b222b88a5e2c7a92e262897258047af1eb87ce94595191f3c25a1eb8ae20cc90fa58447afa2a82590c5c6c2419827609ba271096e5160968842974960a3ff951227e888a5e386fa7978c9a9f29f79096d4229459512222978e3ff8dfa27881da2b58f4a096960a0b387ae655977e5f98bf62528b9e79792423658cb244c913a3cf90da8f08e320c5816a06695d10c5e1660758a122898956535425b50886c29459512222978e3ff8dfa27881da28e89a23d28af609182c609697e61d489f25df86c688c913244fa17e39b87ce235831605a891a5f2a6ca5ee9e5e32688322d2488b27b888a58249ef49e927e27b86c288f878a1db89fa3ae8a8527be92a49f96e9222cf4a0a0a5d22108c0e5f989ee5df8ffe37d8ff244e905644ca17e27881da5089e5e3268bf63f5a7b203a97ca22297ba9ae8b4b2078fbe0a3a0312adcc328d04a872108f4a7d949fba4a884249e927e3d288821b08a860768ffe88f8a1228982768a5831a2b6977e0bc89c685e82062fd89fa5f987964018fd6129913203a92ba85f8d625d249fb27e88412a1d0663f69121096cf4a3ab825a544942279f87fe171977e2fd80ea1a2839a16e9e82035a196a6f425b3038eae08b96c629b91ee1ffa65a09649fb65495121ea927a49f85d289286c25dfa23e7978c9a1a1878a80286fa5e349f3544a9aa27bc9e207695120918af23d289ee5e382c637f87522fda34e44c913e85f87ce0c5816a05b94225f28ffe39b88d69b286525ee49ef27895120768a3a3ff8ad62fd89aa44c89d385f936525ccffe3908cae17981d9248cd6238b9d5523acace9ca4883419a40d21fc9e2076c78221f888207697d63ff8ae223a96065fb8b225f7873a37d8f4a26297c64d495fa5ea48eb07696b25f5487f21081da21f4883076a8aa5f541db220960649d92721e081da892977a23a884290e90fe16248eb23a833e54341db23a950ea6c878207688eb1e08882581a2f205a927649c8f4a882819a5ed8aca24897c5220e5168d4487f3cd97d5076d50e5f781da5ed8a461b0927649c8f4a2b289722c4909242e8336581a23e3ff8f1e1c4a2fa5de41db1b0927649c8f4a5e797d66c4950e29081da5f197a2424904a3ff8f465f7a43a581a7b25d741db0769b12543979e5f586c29fd8a129cca9b5076d79e5f59b125438a4221f888207697c5220d79e5f59b12543927249d8ffe1b08f465f7a43aa6d487f5e797d63d281ba271a4369b297c65d78cb625e85963d2909e4369e5e34f41db9c8927649c81da44845c316585c217c484f62ea7a259d47a70d7a37d1dedb2e0fa9eb51ddc7467ea9fbe33a9fc11d1c7463438cf67f147474b69fad17cccee3418d1e84445c333e8d2a840458f67d9b8e1079c69) (ReplayFast.packedGroup 6 0x185a15d30cc3fe790481744d8fce30c40eb9eb80e912fc4be205409f12f809d039c4be03942eb12f82e9416c4be66a505312f92b11e9c7a603a44d713580e9410e3ce03a404b01280e938ec4be38e4fff12f97610c1c4be0c14d0b12f8d0917dc4be17d4fe712f9a853e3c4be7a344af12f84ad3dbc4be96e421312f8211069c4be069454312f85413d7c4be7974f4b12fa13d1bbc6ee03a4f3b9fb80e92d1c4be2d142ef12f82ed3cac4be9694f2312f9a65197c65e03a4f1f49880e939cc4be45342e312f82e1394c4be4704e4712fa3d1387e82203a489312f88912bdcaf603a4db712f9215366c4bea3a4d9312fa8d135ec4bea3d4c6f12f8c6d0eec4be0ee4d6b12fa5bd350c4be6614d1f12fa44933bc4be9864ceb12fa61d32fc4be4214cab12fa1c9327c4be8714c9b12f90a1325e1b603a452314880e9147c51e03a451714580e9146c51a03a449f12780e90dfc37e03a439312f8391172c4be17245cf12f85cd12ac4be12a45d312f85d112dc4be12d44b312f84b114dc53603a438f0e380e9149c52603a45bf16f80e9126c49a03a4c9376180e9310e01267580e930cc72e8f94c1b2d68de517ec5fa1894c139c59b429b89c36816850e8304bf72828a222879d892fae20e3ca4ba345ba0a519ecc6625a431736a8a3e19e402b00a8315220c02a22047a700a87a52e7c02a90c4b8b00a92b92bbc02a2bb464700a86452e1c02a36d4b7f00a97912ddc02a5f34b6b00a9c0117fc02a17f46ef00a86ed2d6c02a4164b4b00aa4052d0c02a7f5418f00a818d2c8c02a8a54af700aa95d07cc02a07c4a8700a9d3928fc02a4314a0300aa2f5053c02a053414b00a814927ec02a90349f300aa23d27bc02a86349e700a9415274c02a8c940fb00a80f926fc02a5ad49b300a914125fc02a860497300a90ad25ac02a2e2405300a8051194e17e194496718486e1246c50e76f9d6e0ff9a41141c5062469ace0f99a6d246c4160fa9e75243c90e14199f21059c09243d9da6d983fe6dc46cf31086ce141850e6df48fb60188fa106841e6b548fb8769dc5222df5a2229fbd238dfbe7dd850e6f948d3397926d222c402794484b012884921fd87a3fb97f1212c4f203a4843141850e6dc48179868161204c86a30e45e3178a81a59f480f65a95dd16cc33a16c4803a1898e625a98f51f3ca6e379464b00a86491cdc7363a691cd1eed5da1ee83fe60447bb6b583ea77147531bf94991cee74e57147375f498d11c6c71a7779b8e1439e211c6c71a279a0a51c6c5061409c711b3de0a1409c591acc8760d2466f5ef98a116ec44614245934e08336a20458b3688daa1e5457316a87361ee85e914cce0aa12452b0d78356243a3aa03a44c314a84c203a44cf2d3a42911fc02a0d7a3610abc02a29a810e0ab428769c9e7a1059d7108ec02a5b282f208aa181027e44e11f8e1e0e4404f08e923d011dede7f385727e5402b2dd8b7e2e18b6a2d682864da89e2133802a011933a28f809d011c532011804e203881620489869b281ba5bb44cf00a8286410402b19b85ba329853216584ce0a1880e2dd8b5a26f802a162934225d881e323937231f8d3e83c90d63ae844a39787b682d458b28c809d00ac532011804e00a8816164409f19b85ba3298532165804690d897a42790da9b4923e35080ea16f809e1629346307925119bc5ba329853216584ce0a18b762df8b862da8b5a4ca936a94591e2290a43642790da48f933116ec53201196ce0709aa5164ca669b281ba9fd458b011804e29989861b388e23298c164b4453314c8b762d68c8d14cc58a14c828631f9371162c532162833e9458c7e47e458b1338c7e4cc453301182f208184ce0a1804e205852e4ca85324c589869929a8e96845330a184ce2da8b862df8b5a2dd936a4ca97a6164452f14b87d21f6a00914bdf7a1f29f59133c0462dd8b5a0128c9600a852e17183921334287011804e26291723aa8b29011c0469459159011c2862b8a8be0a18ae20138afe01182ce90789b1011c04625991990cac86e6bf4287011a5162809199011c04a14b8f3614c80464d588fa1734047012804614b8f362dd8b7e2e18b6a2d68da23ab8c92173828616297660caa67e3e2936a84145333cda51614c852e3cd804a2038b762d6995632784ce996a9264d540473038045162cf36945853391a9165011c04a2dd804649684b21dba41514bc04a2dd804614b84b2120432b0138afe0b389b20ca877e24e92ad14bc04a2dd8b5a32444cf2dd804612c8161120c4ce14b80e90b2c7d645b425b62d881e62b416314c816203a4253094961a608873a603425309487329614253599873659341db1c7871a58d40eb945825a27881da28c8ac60b28f4a03a951a0cd833e5848482210942a5e18ffe490858a1fba4361db90965e5a17e37ea6ce1eb89ca5e98d6220697ea5f040eb09689e20768a323ff80ea210833e0ce94b203994fe06cc6fa51940eb096995622281b248280e906cd20609640eb3ab87fe))) (q (q (ReplayFast.packedGroup 6 0x814913a4368cb2167851325ea6210d9c36614499564e74513144a8aa4eb451314489e21e08a324ec81b24e645130d981f31e281f20bc4367a2a91064e4859e0d985124e78f36144939e4ec87aa1bf8c0e4e647ab14485064e745131ea85d10d9d3862c093924ec8a364e6874a11e86fe3858fea3e683664e7833a7da9ece66493ae2b889190d9d3b24e686fe4e4847a32085120d9884a2014a3728d8c0e4e74a374e193b23a793b21c09f823aaa581269e24a5f648f30cea5164e18ace37d88f21be939a38da2d24e5878228c897a58e48f394589a64e5900644f9a1a202833a4e182ce89087822f38a3237d91323cfa87a85f8ace23ca709269c26e945833a4e18276859915226993a61b08b9d269e5160459391259caae02b897d202c7f238f8c091fccf3638f8b0d1b1e5161b187f20cd91551b1d1621b1995245546c71b18a3646546c746c896646191621b1995646e46c71fc812e45f89a62028e86945915629086c5259d1621fc812e45f89664678aea269880a303a6b284791ba45591b20908d962908e8641e8f51259d1624518966465917665591ba2c891563b3a2f208a821e2e74b231fc812e45f89a62028a4209291b22ba8d961d68e868c3a2f928dc33e1fc496745887f2654833e455485f25597ed1fce51645587f246591aa5ac833245847f33cd91a91facaae5b2425b1ab825914dcbbe14d47631d89322664476313d850e666439f0578051069c1a613790450a7c29e0e74743132829e6f646a77dc850276645877c0900e7dc450704181a1128e7fa62842e31fb81061fc429f13d84c66f041071a981060128a7205841071fa804a0d781060b886c228d41070128a723ab81063cd85c694586a61fa859601288423218e8a1d8885e14181c212883121d095e65b594ae575829e161804d1d0d9661d04507321876221781ce35e8e7214191164d3485f31b81ba071885e12883061b383123a5891616196251d0c7421418d0a14247532808469173e60e5b644d38fa8b9e27b44972829109069c4d26fe4107357804a17386a61fa816231b81a61d484960bc899a2679b422148d7a32aa41e2d48ae6299a3a20418c362324107054835e0418a369e4494b39ea306364476377b9c3a140a0611d4c04a1a981623478c6606985ce1fa84960bc9bf62678eae3338da6186883d069c04a1a9816231b86ce0698cea0c18eb23e2a1a29b841a71a9804a1b3816212581a622a47432109a16106842e6769d521439a411cfe00a1399bf91a9e75a0bc86a610d87ea47c87421fa89663ab87ea1d0804a1d4873e91796b2391894a61b473f1848eb61a985c601287421fa844e1cf47532c286a617187420d587ea0128bae1d4a3ea6dd8b9e25e8c862669c5a46ba0811d4c04a0bc87ea1d0a4161a9844e17186122c2873f5b18c869dd46a71d083561fa859639f804a1738c9e9458f364698bae47789f22d38bd2908a45e90582f2184820608987521cf8c861a9952252f87623ab95791d4d8564a4940219a473f290833632186a65969662586804e5e98ca632d96521cf96551d0c7ea012874217191ca35047439218ede1fa804a173845211382f247c8b225b182f21849bf647b8c6e3478d7a9158c126d087421d48d5147bcae247b96c947cc61219a4b230d582e20e08a378538a362c851ef90782d612a48ab255a6e222a8f89478c97a4ff51df2eb8391473c0ae04651cb0b682fe0bc86125b44b7380284027a4409f12d8b522dc809d471ca0a28480cd470e0926ba91bf10ba00946bc4de7ca51a70bc916b2f280860e44843210a12d411dd7e6ee85027ba44972b88afa90784960584e9771ba09e1409e1d125c2fe2ab84953a2d9b665b85026604d5f29c8049246cc6e4888495243c50e67748432109c0a1409dbd134dbba1349b71125cc6e364849612a45071419a2d128c4a26fb484b01283ba212403700d83a26fc4507243850624641173a581152d1c1522d14bf73ef90464fd4b832e08d5d285ca162fd4317a048315306c36230647af3a687ad15cce8a15c404f3a6804d23ace8623a4e471a89871252c6322524c7b2b58c792e1e492130495b256916919ec54e4a644af0d78679093c4ae01241ef09381ed084c21201244b312c8049201e3aa14941a706980490f0c3c220146471918b851bbe83a1bb45370d88e4513cc4f214d4a9b2a69851466c3ee698518302a847d45cc8aa50e9501357c0fa357516708d8226014515b089823611f514f71684fa6f8514b11681ba175467b2fc8679450cd1e3e3453f07f87e113bcbba13b404714f804544ade0221d9a45448c78220794711d3d45e521874e50d5113955a135441c04a5f650ff25d98e543bc1ca6d050c7452947d42fc97a51f4d177948d1679250b7533833e5a650af590833e52e50a3429965d422cda28c14f53257a86d3a3ce8e25ba41a3d4458b289858a851508727aa2e243450730d589f11ddca0201c45f31718d41170c7761708d1217c44cb7da9c161329efd418c61e) (ReplayFast.packedGroup 6 0x12c8b5211b875a0408c360e4446f012846e477475b0848f3604181de26487ee012875e0728d7a1da876e9458dca37582f24a9a3a61854213041804a35787aa4a582961d682111ead6c60d9475b0a587aa1d684f667c47ab13e890d084d61667940631d7804a47b81061d787ee1ea81ca0128d5e4a5821221788aa018886794586a5217c1061d787ee1ea804a31b821243b47ab0128d7a1da8cbd1d7c10635784811d6daaa0a59f591d4cd9623a47437dea09233ea09d132ded61379be10a7c4ca0a787411d3cd0e34a9f791b7ce0a36646a70a583651a4c18e264467f982966d19dcea25a846172bf893517fc4ba336a3bd144de2a53044bf3f087e111ad23623d986680c425b2e582590d2c34a690440368f841a10043832a59b410cbc97a43f42eb0268692a6842e7428964d064d0b659c40eb03a8d0e33d9e1d03ade0a3389e0d010e8aa01083560e0837e03a8d1e19d8192062819a01490723979062a5f807229c89922cb8c2a51e8c869a140eb0df8356368878a0b98db645ea6e60cb86163198a122e2404301085be14480ea0d782ea38d917a1b7860628042eba4085fd010c67e0108c6633082e9010c67e1a9804212f846a1d3819a0ba446b00680fe866846a394816112fc02a010c04241684bd1d3c58a1a9c67e0d78caa33b8d1e00b801e1e2917a738865a181875119fc51213c8f4a3ff8f224168a864b0846203b80fe066865917fc67636885be1ea8512934a2669d9a56223485fea3f46770df83560e08d1e162465b866878e09d8971162c2ce87a8b750bac5be13382ea05845270fa9ad1135e7a64bb449336a86750c8c32213f84f6829432371c84fa70b431737d8c7e3b2425b21d8be22178c21080cae22bea41e0bf8aae2ae80ca09a8bae2b8a41e5ac82fe2ab80ca271852a25fa3ee08081ca03080be02e8ae2869a5162bea8aa2978f4e1e7975628a8daa372846e3529f4a5c9972a53a97165c696f25c48a79080c0ca14a8ae20bf897e2bea41e2ab8aba09a8322271a3ee0bca1a613596b21aaa51646281f6184a8aa1e78cd60c59f4a12485760809f1a819825a7fb43232b886aa90784ba2d88b522be82fe2ab8aba032826a147a1a60c88e1e30e43232b8a41e0bc8afa0bf8aae2ae80ca09a86aa1849e9a14789c614a897e8fb96b2869a8aa297879e0c8849228f8daa19f44071c4892a01b43237e283221f485768338d1283143238188d12817426b149a1fa13c40cb1b080ca2d783560d78b7a3238161080e01a82e840681540cb2b889e216f86aa90782f20328522145861e0e38612a2a97ee07181c25d58ae20bf8aba271897e8fb8cd631c97ee2ab96b23d3879e2be8b1a2d6a2fe0318b7e25a84922f682027fea0627059efe6b69cf27a183fe28642031248cd61e7820209a8322101c7ca15d43238338e2e835426b1f28b6d080ccd680aa0268088e2e64f40cb2b8a1a616f86aa90780ca2d38b522d584ba058995e2f0a44e3d397ee2c69e55032cf4e03281c688640cb2b8a1a690786aa5ac82fe0b485be0328dce30ea8aa2d88b661e789b291340cb2b8a1a627889c60bf897e8fb85be2ab82f208196b21aaa41e2be8322a2a8a5e1e7984215d80c60c5849209a82025b8973a338895a5cc40c703280c6991a7890c8c9c62b882fe25fa3ee2ab96b21aaa41e10181627a68321101c9c62b882fe25fa3ee2ab96b21aaa41e93483238698afaa2a8a5e5fb879e07083221248a3e36a88660c5432377ca0c670f9b021969d0d0a2c3560d784c109ac896101420381787ca807411f1a99be1008d47e278878228c80060bc822e5f681f2519945d001daf2521800604793ce2b88022278944a52087822b68d961d78df65af89a244c865251ca6c651d83220c394dd047d6b2001c202001811d080d7da09a802251f8a324f394865128d961d7948225e88e9047d9525129482521811e51f83662908d9642f88e9047c75a50d4023278878200894824f394860a2945e0b6811e51d8e8e5b2947d047c2022b8a6c6047428b4f382022b89af2521811e293a6c651d426b8c28781001ce36001411f51c802204742034fa97d9047d3ce52189e21e0865244c89aa50d402338d82ce5b28007001945e0b3947e464a24a09d94866bc874e50d831e37f86c22e7a49e51d400700f82ce08982fa0b7803206a8ae61e0947e0b3826a08982021629472431802200c99520d9811e26b899e001828a5e9458b09a89ba162a94912dcb5212d48f30cf88f1225c8967a783ea6bf48971079199101ddea758840668c41a7069a1311cfde1a75d84066924403100842e68844e7225873e139850e7ba473f6ee84e21cf48977bc9c0a137a009217c8764308efa225484b3348365202da9a30c9f451eacb86144cc6631384c10d9d3b24e483664ed880a144939e23c93ae2b8a80232c85ea44e90da31f885e34f45131448f364eb45130d993b620293b237d93921ea93860128cb21678dee44e90da14447ab01283664ed880a4e493b204b9396)) (q (ReplayFast.packedGroup 6 0x49ba07621da8ee3bb8f0e05d88f6820898a2e88312397a0610bac912096827f82780ca6ba9c2600e9cfe09f9e9205e85822f58bbe81d86b2824427f82780ca6ba9c2605c803a73f84363b7843e7c2a09236ea0a604185ca12f425b9b39d4e02181721338cd605e9e9210d8c060e4804a184940239782022e8417b0329aea1369c2605c803a73f817a145827e7c2417b70980ca6ba805600e9cfe025a6ce753808613681720e4861e114a0a2184a00a8249fe20968be22e4863a353a0760ed82ea3dc886a41fa99a40740cb0d0817a244803a73f9c2604d84da05c81c6820854e7a4855e827844e133896e3db96e601280c90d0c03a73f9c2604d84da05c81c6820854e7a4855e827844e159857a7c2a0621458d1e0c18772172417b00e9cfe1539e9202884da709813605c817a3c58f123dd90ea0ec8b3a2f8a0922ef8d6a0d0834e7c2455f02885824a8454f05c81c6113843e13bd20e35444db0bc81721369aea071a0820f79c2666e854e13b99a1153c1721369aea071a0828248cf6827920e2dc44db46fa0920f7843e0d1c3467a4443f2ef99b666e850905cc17213c429b1369e910a2d2c63bc41737de829a7a481720fca00905cc03a73f9f7a05ca09e157a5368838faa1d0828a35a852e16d429b1539c2600e9cfe7de81728278d061d0a08210f8bbe0a6886a22e9aea47787f5153c1728279f7a0f78d061d0a0820a688ba80284226ba417313c81727a48482301a16e4bfa7a505cc4f200e81ca05c803a1c981d505ce0927de803a73f92ea3de8f1a15380a2709813619e817224483128188cd63978d26829428b072803b1859f7a0a281be6ba84821b5866272b8aa64c18cea24ea16e2f6a0928189e9210a87c2026854a00e46630a281be6ba9c26015861613c9f7a66d99ba82787423999e9217083f6026855219846d70a286161209f7a8298b328298aa6607428b0a286168209f7a1b58d2a82446d792281dd0a2c61618a80268209f7a341874e827a092886828a30da50e802852e7a483f225e97210a2e21a820861681d862a009828a2cb819627e852e25e97f5185c1c2185862b2ca8ba1185c61618a9dd670981c282081ba6ba86d6041a092172887a1078e0e20a8f651b5c61618a9dd606e9aea709805626d9e9202683ea373a00a828a52a96c91d9185c62a775861606e9aea709805607083de16f8cea35ea09e3548d6e7a4a00a0268be694a8eee883856e94fa06218e86d27f8462b1859c26070a082145872a23da0763278452354461770981c282099a25ff8161170c296802459b21a887620da07511ec3f610a9e9226da0910eec47a1679ece0ee9f7913ac312040411f047a45112cc0261ff411f04784ea13d9b7d12ac8da24281663c1825632e8c49129da6a640401f1298ba6018936e12a84f212c902e1b78c6a380801e1dd85437ae839112ccba64db806212a84f23988c66150976a45088921b497ae8bf84b27c58c9e166839a138db9279488fe79144b34db877512acda21728fe64508e6231986d28bf8775129c482058815a1724497a13966911bc6d27e39b09100d0ce52843c70f19f361439bcd0f1c4de1389c710efe59e5fd8336340a4d90e1c40268f83866849a290e1c41e37c43836b39ac223f99e10cadb9679a88fe79d427f3d08efe1f8424f04d81a9084c5560c487c258741ab0199111067c5be01296de0329b765b9833a57541837dc9b167df417f18581a900dc32200d415b1148071018c0622e940f71b089f1018ce7e88d87f900fc03e6bea0ae21da0bd00fc03e6bd887a82c403f21c8329009cd5e04184f2018804a0098f6e2d4803e1d784b2945821500fc026018875e0418d5e0a2804a94584f235a807e3db8b4e2d48b8e05f87ee12c8d0a093802e00f815a054815635f827e07582fe21a92a69b288b62268a8e3218a2a3968cca03d88e22229e527339fc62f88c223dfa53505fc04a27c876e350410305f800a06040f703d84fe13e8d127084027040975200940f703d84f61d040f771b8cfa7194027018810210e81061fb875e357804a03d8d1e35e819e00982122768aaa1438925084c9de239419f012875e03d84aa05582fe0408d5e47b8d7a347a5160188d6a06781121738c8622a8382820419f012875e12a91ee35e8d1e6c28106018883a0758992125a91903dc75e04187ee040806201f86d218a82261db804a31b8d6a357828a47b819e33b8b4a014a79203d80b62548996170419f018810201f875e04187ee94586d60e1a41e40d8ac201291ee1b4862a081a242357876a1dc86da1db843a35a87120a28e7e1298c868bf8c1a25a8a2e299983e3298306255819e084a4b2424909e42e90daa22a6220ef859e0cd9635084c46e084969a65183c6613446f5a1983a64983c726a859e0f142132fd881e28384f67e7419f321a5960679922650859e2079f9d067c19e2c4a39a4258d9685f98923ef989d040c10635784f1018cd5e04184f2041806208487ee012875e0728d7a1db8152) (ReplayFast.packedGroup 6 0x28482be033897e5b240df015805e05d8515017df0a017803a17580db000803a0418ba282987f2a2a9405032c00248a813e709405f01580ca6ba800200e845210da00a36f9e920a5809a15a83b23de8efa0d980da0388232017886a407a075032c0561139c2600e817a176807e0d599b666e82f20329cfe20b80aa9d78a6a226823a0a98a2a8ae8ba1032c13e0158ca23e5a1e60484003015803a0f780ca73f80de046817a1769c2614581367c28ca23e5a1e6000a082048c16601aa4ea81d40033288f96879813624581660008145046c0de015811a04885167c2412301580ca73f811a6ba84be709411b0f791de2ef91c1037df7a0f780de6baa00a10983f2824a5767a440df7de842280240cb0f780ca6ba80de11e9f79037c0ca6ba80de35b8345037d1c2032c3de015803a66d99ba0379c2601580ca0f7803a820807e02a81222dca09222b99a1032c3de015803a66d99ba03280df86e83c296240cb01583de00e80aa01f812222e8b72824405777580ca01583de0379aea13c817a06740df107840e0fa8185015c4f2032816204680de015817700e85d1046cbe62f78175037dc260329dd6046a09235b9e920378f723d6a509037e00a032816205480de6ba9dd600ea53e15b863218ea0627f8908e07e82960aa8365046c0de6ba811a775803a2e68e0e3da900a308886a2678cf282980de6ba9dd63838f5688380ca0588152046803a66d8b1605f96b29bf9246a01859a0249e922d4a52615f8932818417f5ac81ad037cca603780ca05f914a824417f32980de00e8dba82985d27758b9a032a00a32980de046803a0db8f568838f2617584427a48bea15b9f0a8188fba05fa6ce753417f05480aa00e99b601e847e07881fa7f8863a0d4a0a23748dc205f419f00e85d5046c0ca775a00a046840a10683e6061df7a05de09235b9e91046c2f280280ca05d9aea02a9dd6329803a01e81e6824819e3d5811a13080de116812217688ae295411b05d9aea01e80ca02a892e11f9e9207881fa7f8863a0469f7a0eb8f72061a1f22cd411b02a807a11f803a1168222046419f079a09205d9aea01e80ca02aa20e096892e11f9e9201ea00a032803a067861a7f882224bea75e1169f79096e20688380ca329803a7c284c20378d6e1169e921769081067c0aa622819d079ccf6820418777581860199c25067c47e05841770329dd6034805a05d9f7a0678d8a35b9e928029a2e0da809a775805a0798f65067c1767de80ca329803a058815235e8c6e2cfa00a00e86a600ea6b2174417716584f1037c10605ea0a61168dba82440cb73f9dd670984f203280de05d9aea06781063cd8ba1067c03a17485d6a2783de7a4a53614f8f7105dc4f2037803a116819d037c4f2775803a82480de0f7841e0679ae9037c0de81da0927758b9a709806605d9aea0258876097417713c803a05d8442067c5d605ec03a04190222e84177775a0922e69c260198299037ddd68248b9a709806613ca00a10681766ba80960679d4e09680de21a817a275a0a1096ddd6802841a70980660a2419f10680660a4819d05ee092802841a4768b063d94177775803a02088a69c78299032cca60328d5105cd1724fe40cb0329aea73f9c26820813624f827e7a440cb73fa082709813633da092729a08266d99ba2ee80ca0f783ea1429e91032dcfe66d99ba15785ba7a44057041817900ec03a05c9aea05d80ca8249c260159dd60199cfe8028296067c28a480417b47b8ba105cc176015816200e9cfe709813605c81c6820817a11085c616f9e92802855e8278d1e0c180e6067a0623978629067c57a0c487be587417b05c81c68208176015816200e9cfe709813605e9e92157a09e096a19e18f819e2c98ba1096c17200e9cfe709813605d81c6820817a7a4855e827825a335862a067c17205d803a73f810639785ca818857a067425b30089c6251417b05c81c603284ed05dc0ca8248056775817210783ee6ba9e9207184ed032c056775825a6ba80ca105a009032c17605c80ca7a4844600e80560588d0a2e39c26775824e73f40cb0969aea05d8bb6828805677583ea032803a73f9c260159dd60969aea0fa8ef205e427f767855d096c172071a08205d8bba672417701581620d7817266d99ba16e9e9205d83de16f845a6baa00a096a09e31999c62fc84ae34789be2e0425b00e9cfe3119c2505dd9ba66d817216e9e920159dd6767817205d9aea071a08266e99b616e9e92015816200e9cfe7098136157a09e2fca22e86789c69b2417700e9cfe66e99b605c85ba7a480567759c260fa8176827a5363de8efa05ec5c248041770159dd666e99b605c85ba7a483ea0589c2600e9cfe671a22ea2a886a2e8a8ee3738ef282880cb3d6949d028c0a2160929d015d9b666e80562ef8e6605e9e91015dc260329aea015803a73f80969b39d4e02184da05ca09205d817a7a484360e4825a16680dd096c136432417709f825a0ba803a73f80ca6ba80961369c2604d8bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2719066945a4726a396b201e811905fd0fa419955a1be8702459954212683a5046d066628980262586fa1c09ee661b816a459849a162410700382f20818882419a51601896b243e89c62b081066dda16607381ca2848a222898956165811a00783ca0e19a2e1ee8c163ae8e5e1e2895205e818605f98a21be986d061d89e1be986905fca322f39096427a17e43689ce24890b105ec00e620887e61f414700385c9046c00e04181ca2eb858a1728515041c2f2012d06601240e30cd9545018d7064fb80625c0a8aa5c28a5e5e7a1e25bd898a5be8cae39085e65bf406300396f20cfa516538402704680e2000401f0038026255801e2e9936e39f80620b2810625ea829018c00e2e98da239f8de1009c2ca061800e2e98026018a51604b878e5eb89ae5da958e00780427c5a58e051839a1a29e6d009c00e3a68e7e2e9801e6de8da24dba1de37a8bb605e870a009902e2da8b4230a90de5fd8146067417b003a51639f8ba6368a8c2018878a007817605e817d067e0de339a0e1066e02e80d88fe48d41073618d82274902e2ac8645007c00e299916e1f58a1229b832e29484a60678e7e9ae801e06ba16604181e68378c7e339958e63a84023b6819a63e41e700397f68a1923906bc00e0078a52299a6ba45b87d629b832e067a6020ef8e2683781070418185007c00e2948a669ae916e1f58ba629b832e06780621e2801e98083be389a0dd067c00e2e98da239f8375007c00e2e98a662648e7e368a8c23318cc24db8b8203e89d2958800e0188e7e0078f1e0e386d218941070038ba629989924db8cc233180faa478a5229b8a120188e6239fa7321e4860201c8d2e2748bb20b2800e45b810664397f63888e2683b410700381063a68f09061c00e2e98e7e4bd41470038e7e2e9936e051899a26781862d0902d061c00e2e98da24db8e7e3308cc603e8de1051c00e2e98e7e4bd800e0bc820606189e2129a5167c58ba6018936e39f8026643958e0cd967a1e381469cc97ae26182421a2853a63a4187003a5162558e7e2e98da2018878aa30817e05ea60105fc00e2e98e7e15697ae368a8c25da9b7a278817e0618e1e7c5a58e13c85a60e6869a13841870038ba639f855a5eb8da2a30976a6de936e0078c861678d8636089d2264a3327c5a58e367417f0038e7e2e98da2a30976a6de936e05f8e1e42aa1de37a8c861678d8230d9fae274880105fc00e2e98e7e15697ae368a8c25da9f1696385a60e68d1505ec00e165916e3898e9a5628e2238a8ca62e98da239f89e20bc84a60818dea5d28c1634e906d009c00e39f8ba66de8e9a45b8e2638880624db98ba1bf817a26b878e0518e1e3308cc696380fa009417b0038ba60188e9a62e8e7e945958a368936e59d82c60918de200387123618d82274a85d05dc00e5f6414736890660bc90fa6ef84ce4598dea06284ae605412f003a601041ce9a0038ea65634027003864e009404b0629165009db7a7af400f0518f3604184b21718176009800e35782e204b86be9459e361da944e0128842164868a19b417704181761718d5e009804a0bc871a021861e15041773cd8d5e0098036012417325483f9041c0263d38105056cb52215410735784b201281060038c0e0518b0e1c64147051804a0098bae4778bd215041470099cb612c412fa2a877200341230c89bf1036ca9a90740cb13d84fe000400f357a516003804a0368e7e45b814605685c60bc80ca048a8821cd86be1a286fe525812e16440cb012884203284e5048d1420589282048415b0b880da0038cfe036916e945804a1df85cd051e616036c04a051804a04180da1c680ca0368d1e35e8c9a22a9b420c09c61051c02600d411b046957e707411b143914d038dfae13d9c59003c4b2038811a003412301c8d5614d411b041804a0bc8d421878159003c0e20128d1e04182e21c685060038f8e1cd8f5e1bf8e9632c994d038c16201284b204185f606896c61ce8396037c61e184853601c40db0f19959032c5f201240a31a38682553407f1c486e201b405f2e683ee861405717b870500edc521379f25000c03a000a8aa3cd8056818805e001405701580023cda8aa1e7a77e00040575ac80032e88026000a09e2e88056017a0623978eb9017c7be802405700e80225204003017a082038800200e805603685d9015c05e8208056114a149000c0560329aea01f80a2017a082000803a037844e9d78a6247840df01780e282040cb017a0820379e92038805614580ca7c240df02880de7de8d6e017a14a82040df0178d0682040a3709805e82080020158ca600e9cfe04d89160289e920379aea02581467c28516038cd067de40df0d5807e10e8171017c05e6ba803a219a009033e5160d9405f017805632980de0338049037c0e20379e91038c0560178ca600e8e061d040df0179f7a154803a14b9435033cd6a1d0405f015803a01785160339aea113817a17640cf015805e3b7835666d99ba03480de0418bae2e8a2de2b88a0a) (ReplayFast.packedGroup 6 0x4f344a70039481125c00e4fc448700398f111ec00e63f44770039829117c00e560445b0039719111c00e62c4443003966d10fc00e61e443b00398f510dc00e642442700398b5103c00e561440b0039901100c00e4c743fb00398f90f1c00e64343c300395dd0efc00e5c743b700397250ecc00e56343af00395890e5c00e564437700394e90dac00e558435300398b90d3c00e3ae434700399150d0c00e1e7432f00398310c2c00e5b74303003982d0bac00e50d42e300395250b2c00e59d42bf00396710aac00e59342a7003961d0a6c00e59e4293003967d0a3c00e530428b00387a109dc00e1e4423b003983508cc00e644422300398bd080c00e62041f70d6a78a28f9d6907bc00e10041e71698cb6013908648f414b014814a126815d043c10e03941b328ca29d06bc95aa628ce26b241a723180e5067e302039411748f8ca642240f7120912e20140e704580e607b81f206b80e69df8239039c00e039819e03da51655981a60808231069c19e51840e703981a607b80f60619689069c11606780f6889878a6328187320870229c8001039c0e603d8116a2a822207b81a5039c0f6067811603996b2061419f06c81f603d81b2067833e65493a106cc19e07b93d1067c19e07b81b207980f506cc0f606c96b2088833e94591e506cc0f606c96b208c41b306c81f75ac822106cc88294580f656695a228c81b107bc0f60ce819f045a8aa088411704580f694595a60cc811606781f6088419f045948e045934a03d81ee5a382f2279819d07dd6b25a341a30038eba068417f31f8001045c17e04582da5b2a516088817e04581f603da2d20cf833a23c91e656694c61b089f228c8e361c4954a25e875108ec23203d41f703d828a08e822105fce9203d411709d8ae25fb828e0a48a5e05f81f604593d107dc0f6a0c81f505fe51603d95661be941a05f898a4e841f70cc81f50a4d6b209d428f09d828b94580f656883325ac968909dc27603d828e1be82890a3e51603d82220cf95a20618722117428b945818509dc22208e80f507bc33a03d41170cc80f700398ea003811659a82ce0bf800e045966a003828a00782222b9905e90d909e43690963cfa17e40f909242e909a31f98e2268897a2b38aea4c4930a4c39472419827661d80f61c4a2fa63b8da207c982662b8dfa9f387ae31e82f2359820645981ee27281323f6818a0e988262848a2211d84aa05f9ac63298e5e34c8c1637a4277003828a007a24a09da88663ba732630a979045c28a0c2a516045428b0038ae25ac966a0a2817ea2a8a5e63ba20239f98ea39098e2293a41e62b428b0039472262a219096c6fe000423b0cfa51656842330cf822300398e608c968608899525674223648800e0a282824cf98e609682325a1948a220991e8e28ad208e988e60e8222649a0521c0827e3f59132177972e85f8c910a2c00e639825a08e988e1a199263658ade60e423b00398e608e98c608c8e365a1427f40186860928815096c00e08e98c6639a51656781f20cc968508ec00e639823a08c968508ec00e08e99264cf825a945802a269425b654800e639988e1c599221be916e567868660e82431bea25a16a9b2108ec00e38f933e522823a5a186a200a879603d423b00398e608ce516a0d422300392dd07dc17e0799686a2a968e50686fa9df9651079c33e06be51653141a70cf94c5067c33e5694187631833e559417f05f991a06196b25a0418700398de9458332565417f00398de05f9682654833e565417f003833a637411ba289a99045c00e12598e5041c37e18b40e33c18165027c00e0278106945811658f80e26204117945810602790ae945809e0cca5d9027e5160188ae25e7809e0348116046800ea2aa21a0719f4a1e696c9046c00e5e798765518a4661f881e3078976194960d045c70e29281f60718c41027d79e945809e278800e045806261d9546035a6ba61f881e68d9ac2106828e8e34117003806261d954603581f6407987e2079ac20a39ced027c2f2045802e2b88afa08189e25b2a41e4a98aba05e811a02781a63ca884105ec00e080409f187916a02784e5046d79e94580621a38f4e886955a554954a39f8c862558485045e51604181165b286c225f411700392d647583324844107003a51604192d6475833e5ac92e1041c10643e8ac20bc807a27c89c6419a51691c9a8e5ac8882018811a45b81169408179045d16e0f28062045916e798a01605f833e60085a27d181ba3cb9ce6160a00d05fd556547954e25785a280081c67d1411701880a21a3955655695525478116257955e2f3878a4259226550411b04190fa2b089c6419a5160bca4726a396b201e8062046a502007817a1a3817d05ec00e0818882419988261f987a5fc954629097a245990963f6a17e28989ce3588de630585a605e411b0038106271906694582f291c9a8e5ac80d208182ce0469886620987a5518a42257801e5e88ec2424824227f904a7f4831d046c1060bca51605f833e)) (q (ReplayFast.packedGroup 6 0x2ea76686e811b077802902ec2f2201861203640570bc80be0f2915a19580d900ac2f208b801a072824a41086121878bae05e852a00a9a9a6949aae6a487ca18e8d4e01586ae69f8152456851e0959aaa419811a07b402b0bc87da09983f26959a76353800600a863202e827500ada5e695809e015802a1ab82560549a4d099c22e13b837600183360f080bb0c680b9077c2f20a5822e07784221f68375095c27614f8b7d092cd7a120916a20141df03481ca0778d7a29c8481077c2f2034823600681ca14a9042184824a09d853e0778b7e0548481092c2f2034822e0a58236089801a1c481ca05a852a0c68b9e01887ca0dd82e211783fe3e94063790880a7ce849218e8061077c0d2072a1ae31d90420e382f2184822e0a5817a00782364a9822608f801a1c4816a14a827614f81769e08a162df81de0638132a14a4d209289562328c1635190d23e782561f29e422029f7e48a9ecd095c3760b8845e0ffa5ad092c2f208d8226072852a030869226740c3077800502ed0663f6916501fc01a072880686b86d218980332f08115006c01a1208032201401b0bc8236072852a054915a192801900ccbca92182f2184861e7d2803208d92a608b823e2a8817a007912e9348c526a0834e01ca176056a14605d8a669fd807e09281dd00cc2f2072a886006915a12088069d98612446401b945801a7d282f24a981ca02f8032184911601bc4f286b880500cc17a00781ca02f80320bc8aa208f8612201860e01b834e0f885cd01bc17a00781ca02e80c202f8da26a087fa28a8dd629984d64068f8a07a401b00181ca02f9bf619a852a006803201b809e06381de7d2802e05e89920ab812e31f92ca05e81de14a801a00c81ca06389920079f4a0bc92a602e80c229ca76641092c244b8aa208f8c529c98c8a092c8b26a08dca15aa0d9072c1ca001424371d9d360939e2505ed6ca084817a00142130b682d60bc90522eb916a0e484b6120420f368834d082cc7e0ec41eb03984ee0ef865215d8aca8a6412b19d833204a95c504ec8c609980e504ac33a19d40e30ec86fe0da40cf25b94260c0402321d80e5001c4a6008800603880ce0a083320bd868604e93ca04a86fa0f685724f0413b00880ce0a0a77e05d412b0338006008833ea2a93dd045c4f29da8805038c0224fa81764fa8366001802203881161b08a5e8868ae24fa8daa04e812a507821609b8aa24738a3e2ab8aee18682f904ecf4e297a21a4fa8aa236a813a373845622e862e89d87ea02b413b2978ae236a8209038c006a2a855a3d38a5e8868ae212989e21e08ad64fa836636a8022038813a07a820b79582fe0bc82d609c916507ac13a2558daa3058dce07a870216b8c8235190d63cfa93a0f641eb09b86c23ce86aa0d0a13a014413b7a98361045c33245740e30088006a2aa77e13683427d24007001a8aa12c802212a82f208b85f1029c82623b816604e8e6d008c0a65ac859a02996b212c846a18c84a627887820078bce42790da4258f3e40f909a654836609281ea083820a2688a422b38aea00884fe1b18c7e04584be37e86fe31e87ae35989c2241890205088de09580e1045c00636884e65ac84b20b3878a45e8e0a9b9a306045860631985960baa426084859e2bd849507ad6b216689e21e080065ac84b26548366368801e2b380222f381b2425a17e5d28d6238b81ea17085ca20f849507ac4b21e0801e2f3909e4368ace06c881a0d98ec203482ea1708a668ba8c1630d8d461698495029c0a6a2a84a611a81ea09f82b251a86fa45b871608b83661a1824250f42b389e946a0ac8ece0d942b31c5868689e86fa45b82b2449901647487e50acd16e8f0427f07c80a702981eb0cf99520d940a7156846a0b384a613096b289087821cb99520d9827e28e89a20ac868640191363f3824aa358bee0298ad6468900644e90da44c8f3e37d8af21b183aa31fa25a1f4a6c238c86523b48d663f1902a12388de07a8e6d130d6b2529446b17884c2892800611aa24a00184a65ac946a50f94a61be85ea44c8f3e0ea44c3130a51617b8365178c4a638d84c2178833e23c83661d99459178ce3617844a703384a60a0833217d81ed180c85203945f75ac93e117cc3360d945ef0cf85e35ac9451176ca5a039453b2558976067446b0cf80cd084c5a614e419b11a8199003c00e084407f003807d144c00e14445d7003880d0b9c00e0b945d3003867d173c00e65c41930038191172c00e21244070038405171c00e2fe40070038005008c00e00845c30039121168c00e978459b00390bd164c00e1784253003825115fc00e2134577003905d15bc00e18843d700383d515ac00e15d4567003a159157c00e670455b0038c09154c00e193454f00387dd150c00e384406f003806d14fc00e48b453b003a91514dc00e97e452f003a3b9142c00e9364507003932d13fc00e46344ef0039721139c00e46444e30039325136c00e17544c3003944912fc00e51744b3003947d12ac00e) (ReplayFast.packedGroup 6 0x3178de5027c98203940871018125010db826cf92ea6d940370bc906600d818a05e814a00dc03689282ce0bf8ae65b2801e0bc89c685982de0c98a122888a2601082520218a72051809e08581623cb846e7bd86268e88dce03e88be2cb86cd027c0420948086051a1662898a120bc861e1148de5021c04209482f202783560218516162409f010825216f80de0b382fe0bc906602783a605d40df0b396ca88d80368598a260378e6a01082522888a127e482f22719066373838a03e81ce22fa47103ec1c605c409f0bca16628980420949066146835e284916604c8de60bc823600d804209485be892809e16582ce0c9878a7e482fe2b996ca0078c169ba862617780fa071824a046819a1a283be0c2825613b411b04683ad092c266092868206642671a18199092d4ee53c94e625e911d03ec04209485be0378036892809e41983ca16582ce0c9878a1c49f920bf8ae62b096ca00781ce25580fa092811a09994f244794e5099c682099839a548911e54e42676e59d5a4879e75046c11a0ec424b2908b12424909e3f290da0cf8d4609283be0c282573fb8459092c68a190839a31f832d03ec0fa092843a0c0855213b8cb60a1424b1a1824a44797421288329092d70e606839a0ca40fb57183ae4479571037c04209480360b383268598a262848e5e1339bbe092a4d205884ae37a404300d82ce0c9a1662888a1227189523978cc6330804209280de6de81620d780f9092c0360bc8356021858a38e8515037c2ce00d8326271a1662888952397a175010c036271a1662888952010801900dc0de00d814b06282f2419814a05dc176058414b0bc906645640df00d818a0bc906605e40370b396ca0d3801e0bca23627190660b783d697f824a021814a29c80de00d424b0b3a2360f5a5fe0b796ca0d382f200789c64198249094c2ce5b2a68a006424b0858236052421729c871907bc1ee1bd870263442130f7801907bc3c61bf8351038c12a1bf870203881eb0aa83360d440e304a870203841db14282bd075c2da1bc41c31ed83120a9403f00f81a5063d9ea1439b0d049c126164825105ec35645941774598b5e2de8c8d056c2e6429a7a9049ca820768251033c1c200140b7039898e001407f23280e5012c3227e0404724682ed00cc03213c401b01282f2006807a05e852a2a8822608b807e02a91829d79166049880602e818e062861e4a980b67d98a6601ca1de3998cd60d0804601840b700682f201e822601f9182201823e02a869a08ba75e06f812629980b62878dca22f40b700682f208b807a01f80aa0498a6614a822646084822018bca1878c769d79166062818e02e816a012817a3798c160d3a71204a80b603383360ce811b0dd845e07982e1033c55e0468ee603380624479819046c43a0cc95ad02dc17a0bc822e006807a01fa75e14a80aa459818a08991821208c76063816a01280b65a4962e1578ee502dc2f208b801a01e807e9d7852a02a9166062817a08f819204a8226063804a02d811a09981e6110411b16a833e3fb94c902dd782018c0620c0407f0bc822e05e807e05d801a0bc807a05681d608b817a27180b607a861e046807107ac2120b68aae2a78aa288d826902dc01a0bc807a14a815a25f80b201f8aa205e834e368896637580b633782f208b817a17381df06da5ee57841b70cea5f102dc52a2a882f2006807a056817a0d38da22598dd225f80f202d8212075a23627186120e3a2fe26489d2254415b07589560bc822e08f804a006807a88d817a271805604680720d38da23798a0a9408a6600b80b226489523308e5e7d2815a33781e9056d12e1ba85fe120411b22e815a049899289980b62548eea13c407f0bc822e006807a14a82ce2dd831e0858d7e2848a2607588ba3798057361861e045404b05e801d006c01a072852a0bc804a001402b08982360638005006c01a072817a14a82f2089822e08d818e05d401b00a81ca05e852a0bc801a08f822e04680ba015807e13c861e1a681b67d19f627d68e2e04ac12a04b41b706d87d27ff41b70bc82660ca83f60e0411b0bc852a08d81ca00a824a006811a2018612120a76686e825604c8bca934817a06d9eca6a59bd278f9f5e5ec8f327b641b708b855e16c85d2099812e07980630b883360a9402b072817a14a82f2006822608b8236018802a05d81ee063811b14a815286b8546095861213c402b018802a0bc801a072817a14a80ba45680be01f84f2187822e1f6826604b84220fc9a766978e2e69b407f0728b46147807d018c2f207281b604681ca01882f100ac2f2072802a018c0be86e915a2d880f500ac0620bc81ca00a81b6077402b01882f2072802a06dc0ba4569066001406305e82f2089822e08d823e00681ca14a817606381ee15180626a69a5267787ca0998d4a0f9a6ea6899a9e35688fe6aa406300681ee05e82f2089822e08d852a0728176063854607786d20a581b608f801e01887ca09982e2103845e0eb842e3fb41ef0728482))) (q (q (ReplayFast.packedGroup 6 0x1ed89760b79f85001cd2a1248d0e001839e7e7400712480061458046343805e7129dfe2e6808206e920e7459eae04d83ee06a4083343895630583626c3405f00182f61458046343805e6e1808267c821a024809a9519ba9020c0061458046255808206e9e9a2718ae640d82e607384cd017c006017808e2e6a5a9023c2f200185163488d0e788805e01189560d7808a023920e75b80ea11588d21c390f103ac16a0009dee27b857a070408f00185163438c16690887a1f88f063bda8ee10ba03d017c00614580463438956305805e72581ba0fa9a4221e82f20fc808a40d8312133405f0198b9a00182f61458046343a23a9708f6a002900a08689760239a0a483805e72a408f34381ba943805e69b404733d8d0e2558c1671b80ea2e6a5aa9709d3200281ba0868355001cd0e33d849200183da33a8e9683a80b61a640071248cf634380063a597fe83a40070238d0e00092a612489563058c6605183060118006712850277f844e063836321e81a5001c14625580060448ae60d8408f1248d2a34389561d19f9e33a84f22f5808e32781763638111124cd2a343849212588f66fa4497305881a255886e06984960448145125c492305881a255886e0698cf634388f6125851671b9b864839baa0fb83723da900a017449723d849234a8d0e6fa449329c851a255886e03042df397a766115a52e18082dd120cbc6323447f2b883f111acbc69dca4d2067445b32988d6067442716580190f5c61a07541730b683d5030c0c2006411f0448019009c172047a486009424b0928425115ce5e0d342df17682dd114c1d209ac26a01f415b17e8159075c1d605640bb02e815907bc6a207b44471a8a76101bc6a201b40e31a880e10eec6a20ee44271a88511021c6a202141f307c8159108c6a2347441f14c8159105c6a215f44071e981590ffc6a241043f71bb81590fce41e05643eb1a8a51d0f9c6a291343e3a3081590f6c6a235e43d714d81590f4e5fe05643c31a88ee10efcdae05643a38ce81590e1daa205643771a8a1ad0dac6a2336434b38281590d0c6a212e42db0b681590adc6d205642b31a8834109dc6a209d42af2c0a69909bc5c61538bfd096c87667d4257320825907dc8fa0e18dd207d42530dda05d092c74a1c782e1090c49e056423f2b3a6ae17541b7126815905fc862065894502de2d205640971be817d016c3a202d805a0bc838a5ff89e28e8a7262d38b523c784f20bd83d20f3802e17e84b9016e5160e882b25ff801e0ab826e092823e0bc838a0ea80ce0bd80360a185ce278a3a22e384ce090a11606d8ec60958f66094805a879800a02581666d8426f0e882b20bc838a09b82b60d341b70ea82f600d81b60da9b867259d6e160834906dc1b6a43423f08f82f10eac46600643a35ff82f2022923205883a61aaa41e12e8b520e843a72b982e50e8c2f20228d8d0e7d7fe13c436b7199e1696a9d29060c36a0608d2a341a0950e6c97e0e7437b01c837a0d3420f379820e01c439322189ea223438f1e1815908fc23e9c9438301a8ebd0dddada21da0550dac18281f8cfa821435307487cd098c2620d443576cc8d0e6ca40c304480c10c9e77a05640af09a80ae03940db03681590b3cae21768b1d088e7fe05641eb18082860b3415b07a8159085cae2085415b0c9815a08883550d9cad68b2436302082e50d5e5160d583620d59576a2a957a54889aa44e90569ec835a55a43635ac94bd0d5c15a0da41eb07a89e200da5162b88a5e0d68b1e0d5956e0cc96590d5c0b600da51697a82f20aac20606b422300d83360aa41eb00d82aa2788426945836a07a83561118ae2a2a8a5e2c7854208885e602d41eb07a835b2b88a5e0be8b1d07ae5160da803607a43570cd83250d4c26a28a415b9458036056433f18082dd0c9c0360d4a516056432301e80ee014431f09981d2795431b180894d0c5c37e1a781150c4c26618080e50c2c0e69ba82cd073c602251400707380050a1c2860014113044800503cc0f2001410f04380050bec98a00141bf06f8005071c1c600140ff03f80050bdc5be00140ef03b8005065c19600141bb06e800500dc03600142ef0d68659063c18e6b740472c0804500ec03a81e41b32b181b10bace820c542e721a8831039c8ce03942df22f80e50b3c8c203942b322880e50abc8a6039428726180e5044c112039427f30980e509ccc2e039426f22780e503cc0f2039426b21680e5099ca66039425f3888921095d9f696a9a0d094c05a097858e107a5aa74b41270499b25092c73e1de841e3184217039a1a600141d330d80e5062c2860629a460ff9dc1062c3e614940c703183d1042c10a001417b0df84f105dc1d20014123120847e072404b04883220e8804905cc58613284f61319bc5052c19214295ba0cc8409049e0fe21da0e5046db3621da0f103ec0fa75983fe76d40fb10583ea79b40cb03e811a0329f6d046c0fa032850e7e740fb6f79c4a13e9c19008dc4667b9c562318021037d1c6) (ReplayFast.packedGroup 6 0x1028f02207906a8a980067e99d1e00e88de8de9f25004c20a159833631f83c5002dc6200284f2841800f5ff88fe839400b674852a00d800a74980aa03089c6006a2360bc8b2a04280fe05392322af806e839400b71880260029e12a3880663fe400b71881367ee80265ffa4862f2a0e67cb83823bfa2064bca4d2842400729c80060118d2633e800e2e68412002824e005805e0049c6271d805a71483723d58f5a8838fae4ba80226ec9c4285b8fa2301838e0a1a8fa0964013017800a003804629ca486146801200f805a010403f0018a72146a486011800e002805e00c80122e684120939c5e3b18f563d6a20e3eb92ea008803d010ca72146a48600c805e0038b9a0118412002824e316804201a83723d58f5a8838fae4ba80220249b9d01ac4127139ba23468ec5010ca72146a48600c805e005800e2e68046104800a0938fa2397804270c9c4e008860a3b1404310480420dc405f29c800e2e68046104800a0938cfa349800670a9c1e70b805a70683723d5a20e3c392ea6e6a16e3e889123979c1615584e9005ca720038b9a0118412002824e33e8d26001805e0059c2a7079c2e0169c1a0dc8f563d6a20e3c38fae4ba9b9a023a16e705891215581021c785b5017ca72921851a00c401729c800e2e68046104a48600587c60db8f629d48fe21a586320f9401729c800e2e68046104800a0938d267048a72146a486002804600384122e68006305a5aa0db8f563d88f5a8838fe23eb92ea004802200f808e6e78c06005a8fa18c87d21a59bfd00fdba670d8e5e3e840231eca24d005ca72146a4860da802e11ca545004ca722e6a5aa29c84122e6836e3d88fe233e8c1600687d2703869618ca766a3f400b011800e1048b9a33e8a723168012016802206f800a7469b5e74087d20dc81aa3d881323b583421c1400b0088a721468012011800e104801a03f80ee06f805a2e6a4860d7803e06d8052078805e6d29cf647a81aa00c8f560029d063c9801671e81fa9719cd9017c4122e68a7218d8a724c040431f48dc500fc02229c8012011800e10481be2e68d26017804200f9b61017c01200881be011800e1048b9a29c803e6d2404329c851a00680fe044810a06f8a72016836e3d68fae0108c5a0d7803e65887d216d836a0f08c8e05584ce234926e0be84d26d38e561d28abe2078191010ca726d4803f06a81320da402329c851a305801a29ca4861468471004cc5a305801201780460038cfa29c851a05d802247a8f623b58d263168006305804204e81266c783ea32388d2377803d010cc5a1204023316800630584820084013011800e1048a729218c5a14680060d7848201a80ee04480fe004918201e9c1e71180420dc407b078804600384122e68a72921851a0018c1647a81aa3d5800a3c98042060a06e00c83ea822801675281fa9719fd9010cf623b58a721f483761c140131048b9a29c8c766d59d1247a81aa00c8f6204c800a0048142748a22a014801671f906a07e8d723539cdd003c042003811201aca721468019003c006921800e01180423078d267848cfa78380827598c5a1209dfa29c9b7e01a9dce1f4807a1529de6024c8d2323408331684829219dfa29c9b7e01a851a77380b23e8a19a39786327799db61ec86963f78ff607f87063af83fe724400f3078c5a01084820118cfa29ca48614681be0039e027769c9a6e287d200c83823c1a1e63dd8fb64ba85b675c855677c8a76189400f0038081023cf2e39782fa0d340839218a721468c16118801901ec5b63ec8fae3dd81fe4b3a521003c04229c851a00680fe03b810a06f8c5a1208046349a4860d7a16e3e882fa0bb800e20789fa052400f7819c8e397800e77840430118cfa29ca4861468c16010807a016912a072a4f20ea407b010a486316800668e88761209df9010cc5a3058042017c48206940430118a72921851a305805a0a1805e01ea16e910804267e9a366769a2201a931a3af40433498c1646d80427279b3e72080821ac9c8d020c54a3cb9c89010d2aa3bb8ef288381fe3af804101eccfa7809a467269b8a01a842a199404729ca48614680063058046766805a765807a68988760a181ca017ca72921851a017407b29c851a011a4860019d9a0169d9665d835e047801a04280ee03f803625fa23627196ca2af806f2078149011ca72146821229c804614680066f8805a6f7a48629c83723d88ed63f89bd66f487ca1c1869618ca75200c83e5011cc1629c851a921804611c8019017c01a1198036151404729ca48614680322e68a7296a8a7214680060119cc206f9f71011c00629c851a316848201180662e6805e7358baa9708f563d881320048f263b584461c187b673182b69719cbd017c06629ca486146835e06f81527ed8baa9708f5600280123c980aa0059d3e01e805207e9f3e353806e12340477e681be7324007305895633d8d2a34884920018a721468c5a92184827db9fa67e89bde7658b9a019a5aa88e9cca3d883ea3b58706)) (q (ReplayFast.packedGroup 6 0x18c00a09d8aca00683360ec82e21b2817a14aa7520df80320458b5209e8af5011cc7e0998a6e08f4017368a711002c00a006800a00580460e8805f0df808d002c0460bd80160d280629e581d617783261c4800aa2a8302165805e10e83a2080855213ba5160eb868a1908fd23e08432099828611a809d018c596005800aa2a83c631f83a2080801e018855213ba5160eb868a01b897630784323518f86439406f005a8aa00283a20188302165805e10e828601ba58e0f280be0c6406f0028016a2a8302165805e10e80620a183a208080360b2875615483c631f801e7b09ea239789c606740630bd804701182f1017c00a005a8aa0f18c7e007805d011c00a005a8aa0f18c7e007804610e8302167805f01480360b2405305b8ee5011c22608d82060028016a2a83c631f8a7200083a208089e210283021678052137850200d82ca1d5805e207804682d9f220329dfe11b8ede7fc9eae18ea031017ca7209986020a1830a93f81120ab81461d8405329c9bea2fd805e051404300a835a0108479005c00a00a847e08c400b00283a20fc8052018a26644ba76629c806e146801501be8fe0064017014800a2c0841e36882f208180628998c8e2f18016908822e08d82262a48a9607c806e9d98a7203d82f607180ce0f380de012406f29c8b0a007814a5e9826606980c202b81ba1468399018c0520bc820629c800a368834a2c08b0a00782da313824231583862af822e02e82f6168814a01885ce5e981e6009c02617440170d28a7200582420f5400b0bc80520818c762c2801e25e802a0fc834e2b9800a9c984362f397a6427826602a90da30581d21098d45014c06e02482662c2801e25e82f208181b22068052027c9c60a181ea07381ba0304053027806e2c2801e25e8bce425a17e28c82f2081a39606c903e424904a00d8aca2ba805231f80021c18e1a400a1e6029890a23684420cda51611740530a6832e9ec83f9012c2da88d83d20bc89c61b082260128051027c03600a809e15ba5160e5409f01b897a2c2801e0bc820606c881a2f3909685f8a328e58d6242790da00d809202785a208d822602c801a0448266114812102ccda23218002024826625e8596097409f36883f22a48a8e0bc8266043821e098822a0d48146048409b2788435024c06e2b28b0a00796c2194909501bc0b601b8036027405f074811201740430bc82aa085402b00d8022024802a034a5160a3809a0d6845e2938041026e516039803600a80d238f80220eb80b20d3800a0318099039c02a25d897a08583ad034c02a94583b1024ce3e024897600d847e007834e00296c6031c01e00a83b20b883ae0a3a14243d89a9024c09208580b204396c502cc02a0ec83ae3d1845d024c28638f80920d3801e00a80b20c4800a25e810e0eb40b3074827e3058afe0998e3e007834e02c897a67380c600281ea6c9809a5ff80fa0ed40b3007802a0eb83020f1855e32c8df634d90d242e8dee39286ba0b2407f039805a01f40ab36c807d00ac03600a802339f802100ac0aa08580aa00a828204a80b21108f460b240b331f8e3e0d380b225580ea00280d103ac33610e40d337d8ada31f826623682ea39d8c1640e910e2408e322068d62376807d02cce3e0d3833610e896232ba106842a76694b40ab00a8e3e25d80b202a834e959980902ac02a02a829a0fe9102415913a41d847d02aca462b68df602a82f2091820603480ea278848503acaf2236910229f904e27d90260b096c9034cdf619481ae44c8dee11d40b300a8282034850602c812d034c0d202a80ee27880e903bcdf631f8a4625d881e194836640c909644c8d62a0b839292d8ff210e8c1610f8a5e79540eb12184023d1840a02cc08288640ab1108f4632b82ca1798e420af402b00a8e3e0d6829a0d382ca25e8a4290f9096002809a194809f27882bd026c2660a181ea11aa28500ace3e00a80921808336099828613889c60bc80c2250817e073926e27e81ba8e881e900ac28238f89760d6834e002833604a8c7e00a8a726cd8296813402b0a0812a31f897638f834e002802a0039b360bd80d6173402b138897638f834e002a76600a828238f82f614885ce0c0865e0358cb26ce402b0bc802a072409302782cd023c4f2045a7662eca8fd022ca72095408307196ca0bc801a0b582d20c8407b81387ca000406f0cda516103406b01a8036945978901ae51600d942658b406731f8449017c2860c4404b06d8399011c08a0b94043390840d00fc0f209a403b04fa5c1009c28606740233d3801d005cbc2323400f006800e05e4013254a565003ca72012400b00480168418c86002a10671881ba749800e145921a784400f8419c620038161005c0127188a72005851a14881ba7cb9e12749813e01981663c18efe86fa2062ea8ca2843a10a2f0a4d1005c01a29c80120bd8009004c03607181be14a801a0bc83de044810a03f80ee081897e5b282fe0e98ae60048016008881e076402306c8149005c0d2) (ReplayFast.packedGroup 6 0x4017000a8aa0008216002800616a8e9e31f897600585ea32ca6d9005c00a25d81860bd800616a8002005911e11f4017002800600080363058c1e57a92562b8873200540070008006007c976085400f0cc8009001c00a0018096003401b7db998e665a36a6f540079d980020018c4ea2a8ccd001c0020018bc22f1a67a002800294580363a78c7e11f82f208586fa0818a0e006400700080363238b7a31480060048a9e11f8086a2a8015006d5320cc9629005c00a061800211f86fa08580365fb82b2016808209440135b28001001cc16004800e00280064474013002800200d8186148800ea2a82b27d2400f11f8001001c59604540030028e9e0618c7e0018002004801a0038c162eca2669348c3e3168c56005801e7dc911e3519f02148848a4359dce3e48076019401f25e896214e9845005c00a31f8006000800e8998c563168bb2934801a0048036005897a258853a5a4833294595ad005d9ae66c9f7216e9ab9003c00a006801231f8006000a7663a78186007800e8239f72146801604ea8b27c09aba7a28456158a059005c00a0018012003a07e31f8002061801a7dc85227738b9a1469f02707813e3a7a08e0d3881a2f1806600590121c487e610681a9003c00a0048c7e001800200d818625d897a2588266003846a5a4833200995ad003c00a25d8266258897a004800600d813a0cf810e003401f01a8009006c00a16a8069004c00a31f8006000801293489569d980363a781860078c1600a801a16582f614881c6447881206882220a183ce68b95e25b980525cd402b002801e3058c7e0018002004a4d2255a7663a78036061801a16582f614881c64478d46068822243883ce6869a2e0a8833a94594ad006c01a0028c7e00180020048c8e3168806061837d009c10e0ae807d007c01e0028c7e00180020048c8e3168186315805a099820e00f82f22de86c2459805625f80ce057401f00282f20818c7e00180020048c8e3158b7a93489563a780369598a0e00789fa9458149007c1969cf4013002895631f80060008e9e00d8bc22ec837a0838266294814a9b38a0d001c00a001834e1be81860049f4a006838e017401300281861be80060d3a5160fc8ae60bc82f6004802625d897a2588266007802a066809e5cd83a2028402b0e2a3a22ee820d007c976099a5160fc8ae60bca726027801d009c00a00481861bea5160fc8ae60bc803631f87ca0529c0680da726146852280b9eee76d882200e401300281860bd85961be80060d38e9e94583f22b9803631f8956071802a9d9851a148832603680121158d763058bb20098d46204818a4388286686814a2f3802e0cc953632d95ad00bd62e32d969100ac00a255818616586fa001834e3a7a5160fc8ae60b6803631f80123058dce35183be435802a3978bf20fd8272194814900ac00a31f85962558e9e06182f60048c1635190e268690d6001834e1be83a29728dce033805a94583f22b980362b687ca052a032702999e669a04673a832a8128bce23b858238690260c3962d004c00a1be8186033804a00b80060d383a207182f6271802a08380de2828266963801100ac00a06182f60bc861e07186fa001834e3a7a5160fc8a92368852e1b081f6009c00a00d81dd007c00a258897a00d800f56b83325a44007001800a1be8da200783e1001c00a1be80360618006003a7669d48c8e1018c5205c400f0028e9e31f8079001c00a0018e9e31f926e958a12a002a56236a86fa0038bbe2ed8159003c00a0618e9e0038c7e8468cf6841805a071811a0998de9001c00a3a786fa00d818631f828a1b9a0d29d9a7520b683f67108b8e2ec8bca8329df6001a5c204f9f1d007c00a3a78c7e2818079002c00a00a8036007a516a2a835a08582920e5847a09186b608e401f945801e00c800a00984ee0f1808a0bd4027007803600c806e0bd85d5007c01e010a516278803225e8aca2ba8036165800a1688c7e37ea6ae00982e2103828e07989a228c8bce0b185d201390922a28286116402700c85962b280361688c7e9ab83de011800a37e897a00a8a420a8804e425909e3298f3e4368e323518d623059e5609d83360a482a66a081e62ac8025010c0360b2801e00c8596278840a0f18c7e0c0a51601483ae10e82f21b089c60818042099828618081ce06e8309010c0d673b4033008801a002802a00c834637e804208c834e25e89e210d8a321eb8bce5198d6242586fe041807285f82063ef81d1010c02a00c809a0108033006800aa2a80620c083c631f80920df800aa2a80620c083c631f80920068da202982662948032102881e00d808e13c81162018626325841648c8bb22ad8656001a0b1029c0329238115024c1ee0ee406300da516a2a806201bc00a29c8c860388001018c06e00280620cd8249018c062368800a024829e1088949024c06e0cd801a278837e0c5840e023803208197a60c7406f25e801a0a6828e0a8909685f89e20df83160af808e00c82063ef831d))))) (ReplayFast.packedGroup 3 0x25160008036006800e004400300d800200280060d68015001c00a008802a25d8005002e51600a8976003800a0d6801e19c8cb605ba8aa415826e3938025001c8da2118cb62479056a2a913a001a34e11f402b00d8216000e5160008129009c002573401f00095b1006c00254e400b1cc8009005c0025a540130009631001d6aa000c00a005800616a80022b6801e11f80121bea25a37e82c2006910d007c00a007801600185aa00081860169f721be847d007c01e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1898:=zu 36 0 [37,44,52] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2337:=zu 45 0 [44,37,61] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3515:=zb 19 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  intro h8 h16 h38 h56 h70 h78 h87 h90 h92 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u102 := (R u38 (m.sepC 37 (by decide)) 38)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32372 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 4 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z998,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z998,Z998⟩,⟨Z1678,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1678,Z1678⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z180,(m.conC 8 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z180⟩,⟨Z1112,(zp true [11,21,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u38 Z1964 38),(zp true [31,41,47] [] 0 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2849 56),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z455,(zp true [14,19] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u90 Z1284 90),(zp true [14,21,38] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,33,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1534,(zp true [19,26,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3373,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 2 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨Z1021,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u87 87) u126 126),Z1021,Z1021⟩,⟨Z1784,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 62 5 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1151,(zp true [11,26,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2043,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨(R u56 Z2865 56),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z512,(zp true [19,21] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1381,(zp true [14,26,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,17,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3232,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z830,(zp true [35,47] [32] 0 1 (by decide)),Z830,Z830⟩,⟨Z1584,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3460,(zp false [23,24,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1051,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u126 126),Z1051,Z1051⟩,⟨Z1859,(zp true [26,31,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2749 56),(zp false [6,17,18] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z325 u8 8),(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1167,(zp true [11,31,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2080,(zp false [17,53] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z565,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1418,(zp true [14,35,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u56 Z3266 56),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u90 Z923 90),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1610,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3512,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 4 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1096,(zp true [11,14,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1885,(zp true [28,31,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2827,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z389,(zp true [11,14] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1241,(zp true [11,41,62] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2175,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨(R u124 Z3079 124),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z618,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z618,Z618⟩,⟨Z1477,(zp true [19,21,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2329,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨Z3319,(zp false [18,53,63] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z971,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u87 87),Z971,Z971⟩,⟨(R u16 Z1633 16),(zp true [21,35,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3557,(zp false [23,51,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1002,(R (zp true [7,21,28] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2626,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z186,(zb 61 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z186⟩,⟨Z1117,(zp true [11,21,47] [] 0 0 (by decide)),Z1117,Z1117⟩,⟨Z1996,(zp true [31,47,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2853 56),(zp false [6,33,39] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,26] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(zp true [14,21,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,35] [32] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1572,(zp true [19,28,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2456,(zp false [3,33,54] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3384,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 2 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z1028,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1028,Z1028⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1155,(zp true [11,26,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2048,(zp false [3,39] [40] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1386,(zp true [14,28,35] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,18,23] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3237,(zp false [18,23,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,41] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1588,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,6,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3467,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,(zb 47 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1067,(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),Z1067,Z1067⟩,⟨Z1866,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z331,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),Z331,Z331⟩,⟨Z1174,(zp true [11,31,62] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨(R (R Z2096 u102 102) u120 120),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z579,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),Z579,Z579⟩,⟨(R Z1434 u26 26),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z932,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u87 87),Z932,Z932⟩,⟨(R Z1619 u87 87),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3521,(zp false [23,30,54] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(zb 55 0 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),Z141⟩,⟨Z1100,(zp true [11,14,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1889,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [6,23,54] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [14,19,21] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2195,(zp false [39,63] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R u124 Z3090 124),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,28] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(zp true [19,21,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3323,(zp false [20,23,30] [] 0 0 (by decide)),Z3323,Z3323⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1639 16),(zp true [21,38,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3577,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 2 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z1006,(R (zp true [7,21,47] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨(R u38 Z1748 38),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R Z2652 u60 60),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z190,(zb 61 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z190⟩,⟨Z1134,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨Z2018,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨(R u56 Z2857 56),(zp false [6,39,57] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,35] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3171,(zp false [17,53,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R Z773 u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1576,(zp true [19,31,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2484 u80 80),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3412,(zp false [20,33,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨(R Z1037 u92 92),(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u38 Z257 38),(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1159,(zp true [11,28,31] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z2946,(zp false [17,18,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1400,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1400,Z1400⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3252,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [41,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1592,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3493,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1078,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),Z1078,Z1078⟩,⟨Z1875,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z344,(R (zp true [7,47] [16] 0 0 (by decide)) u8 8),Z344,Z344⟩,⟨Z1206,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1206,Z1206⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,23,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z589,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z589,Z589⟩,⟨Z1466,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3280,(zp false [18,30,53] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z945,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z945,Z945⟩,⟨(R Z1623 u87 87),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3540,(zp false [23,33,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 55 4 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1104,(zp true [11,19,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2841 56),(zp false [6,24,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z406,(zp true [11,31] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1266,(zp true [14,19,47] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2204,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),Z2204,Z2204⟩,⟨(R u124 (R Z3101 u92 92) 124),(zp false [17,30,33] [] 0 0 (by decide)),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,47] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1513 u94 94),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3331,(zp false [20,24,53] [] 0 0 (by decide)),Z3331,Z3331⟩⟩,⟨⟨Z990,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z990,Z990⟩,⟨(R u16 Z1644 16),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3585,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z1014,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u87 87),Z1014,Z1014⟩,⟨(R Z1779 u102 102),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u124 Z2669 124),(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z194,(zb 62 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z194⟩,⟨(R (R Z1146 u70 70) u94 94),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2026,(zp true [38,41,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2861 56),(zp false [6,53,54] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1360,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3179,(zp false [18,20,54] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1580,(zp true [19,35,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.1.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3418,(zp false [20,53,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 4 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R Z1041 u92 92),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1850,(zp true [26,28,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2731,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),(R (zp true [7,21] [32] 0 1 (by decide)) u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1163,(zp true [11,28,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R u38 Z2060 38),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R Z2970 u26 26) u60 60),(zp false [17,18,54] [] 0 0 (by decide)),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,41] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1409 u92 92),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3261,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z906,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z906,Z906⟩,⟨Z1602,(zp true [21,26,31] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3500,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 4 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R Z1091 u87 87),(zp true [11,14,21] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(zp true [28,31,38] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2796 56),(zp false [6,18,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1219 56),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1472,(zp true [19,21,26] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk109.1.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3300,(zp false [18,33,63] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z959,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),Z959,Z959⟩,⟨Z1627,(zp true [21,35,38] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3547,(zp false [23,39,54] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z174,(zb 57 2 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z174⟩,⟨Z1108,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨(R u38 Z1955 38),(zp true [31,38,41] [] 0 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2845 56),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1278 u26 26),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3105,(zp false [17,30,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [28,31] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1517 u94 94),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3352,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z994,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3598,(zp false [24,33,53] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 30 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.1.2.1⟩,⟨Z999,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z183,(m.conC 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z183⟩,⟨Z1113,(zp true [11,21,35] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u38 Z1966 38),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2850 56),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,(zp true [14,21] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u90 Z1287 90),(zp true [14,21,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2225 43),(zp false [3,6,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [28,62] [32] 0 1 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,30,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3375,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 3 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z1022,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u87 87),Z1022,Z1022⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1152,(zp true [11,26,31] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2044,(zp true [41,47,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2866 56),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1382,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1382,Z1382⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3234,(zp false [18,23,33] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1585,(zp true [19,47,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3462,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1063,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),Z1063,Z1063⟩,⟨Z1860,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1860,Z1860⟩,⟨(R u56 (R u38 Z2750 38) 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z326,(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),Z326,Z326⟩,⟨Z1168,(zp true [11,31,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2082,(zp false [17,53] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u124 (R u90 Z2987 90) 124),(zp false [17,20,39] [] 0 0 (by decide)),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1419,(zp true [14,35,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3267,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3267,Z3267⟩⟩,⟨⟨(R u90 Z924 90),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1611,(zp true [21,26,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3515,(zp false [23,30,33] [] 0 0 (by decide)),Z3515,Z3515⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 5 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1097,(zp true [11,14,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1886,(zp true [28,35,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2830,(zp false [6,23,30] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z398,(zp true [11,21] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1244,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1244,Z1244⟩,⟨Z2176,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨(R u124 Z3080 124),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1483,(zp true [19,21,41] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3320,(zp false [18,54,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z982,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z982,Z982⟩,⟨Z1636,(zp true [21,38,41] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3560,(zp false [23,53,54] [] 0 0 (by decide)),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 5 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z1003,(R (zp true [7,21,31] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z187,(m.conC 7 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z187⟩,⟨Z1122,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1122,Z1122⟩,⟨Z2006,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R u56 Z2854 56),(zp false [6,33,53] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,26] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3153 u126 126),(zp false [17,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z750,(zp true [31,35] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1573,(zp true [19,31,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2475,(zp false [3,39,51] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3385,(zp false [20,30,53] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 3 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z1031,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1156,(zp true [11,26,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2049,(zp false [3,39] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [19,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1397,(zp true [14,28,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,24] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3239,(zp false [18,23,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1589,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3488,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1068,(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),Z1068,Z1068⟩,⟨Z1869,(zp true [26,38,47] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z333,(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),Z333,Z333⟩,⟨Z1201,(zp true [11,35,38] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2097 u102 102),(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1435 u26 26) u60 60),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3274,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3274,Z3274⟩⟩,⟨⟨Z936,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z936,Z936⟩,⟨(R Z1620 u87 87),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u70 70) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3524,(zp false [23,30,63] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,(zb 55 1 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z161⟩,⟨Z1101,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1101,Z1101⟩,⟨Z1890,(zp true [28,47,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [6,23,57] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [11,26] [16] 1 0 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2201,(zp false [53,63] [40] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 Z3095 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [26,31] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1506,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3324,(zp false [20,23,39] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z986,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨(R u16 Z1641 16),(zp true [21,41,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3579,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 34 2 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z1007,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u126 126),Z1007,Z1007⟩,⟨(R u38 Z1749 38),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u124 Z2662 124),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z191,(zb 61 5 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z191⟩,⟨(R (R Z1142 u70 70) u94 94),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2020,(zp true [35,47,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2858 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,38] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3173,(zp false [17,54,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R Z774 u80 80),(zp true [31,47] [16] 1 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1577,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R Z2485 u80 80),(zp false [3,39,63] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3413,(zp false [20,33,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1038,(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),Z1038,Z1038⟩,⟨Z1833,(zp true [26,28,31] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1160,(zp true [11,28,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2054,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2054,Z2054⟩,⟨Z2952,(zp false [17,18,39] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,28] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1403,(zp true [14,28,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,18,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3255,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z883,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z883,Z883⟩,⟨Z1593,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1593,Z1593⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3495,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 10 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1088,(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),Z1088,Z1088⟩,⟨Z1876,(zp true [26,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2787,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1208 56),(zp true [11,35,62] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [27,53] [46] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,23,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z593,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z593,Z593⟩,⟨Z1467,(zp true [14,47,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u56 Z3284 56),(zp false [18,30,54] [] 0 0 (by decide)),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z953,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z953,Z953⟩,⟨(R Z1624 u87 87),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3543,(zp false [23,33,63] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 55 5 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1105,(zp true [11,19,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk109.1.1.2.2.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2842 56),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,35] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1267,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1267,Z1267⟩,⟨Z2206,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2206,Z2206⟩,⟨(R u124 (R Z3102 u92 92) 124),(zp false [17,30,39] [] 0 0 (by decide)),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1514 u94 94),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3337,(zp false [20,24,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z991,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z991,Z991⟩,⟨Z1647,(zp true [21,47,62] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3591,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 2 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z1016,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u87 87),Z1016,Z1016⟩,⟨(R Z1780 u102 102),(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2674 124),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1147 u70 70) u94 94),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2029,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z2029,Z2029⟩,⟨(R u56 Z2862 56),(zp false [6,54,63] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1361,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1361,Z1361⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3181,(zp false [18,20,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z784 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1581,(zp true [19,38,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3433,(zp false [20,53,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 5 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1042,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),Z1042,Z1042⟩,⟨Z1853,(zp true [26,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2734,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u8 8),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1164,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨(R u56 (R u38 Z2061 38) 56),(zp false [17,23] [46] 0 1 (by decide)),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z2971 u26 26),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1410 u92 92),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.1.2.2,(zp false [3,18,57] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,⟨Z3262,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩,⟨⟨(R Z907 u26 26),(zp true [47,62] [16] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1604,(zp true [21,26,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3501,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 0 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1093,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z1093,Z1093⟩,⟨Z1881,(zp true [28,31,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u56 Z2797 56),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1222 u8 8),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [22,47] [16] 0 0 (by decide)) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1473,(zp true [19,21,28] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.1.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 Z3309 124),(zp false [18,51,63] [] 0 0 (by decide)),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z960,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z960,Z960⟩,⟨(R u16 Z1628 16),(zp true [21,35,41] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3550,(zp false [23,39,57] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z177,(zb 57 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z177⟩,⟨Z1109,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1109,Z1109⟩,⟨(R u38 Z1956 38),(zp true [31,38,47] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2846 56),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1279 u26 26),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [28,35] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1521,(zp true [19,26,35] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,30,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3353,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z995,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3599,(zp false [24,39,53] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 5 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1000,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u87 87),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(m.conC 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z184⟩,⟨Z1114,(zp true [11,21,38] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R u38 Z1967 38),(zp true [31,41,62] [] 0 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2851 56),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z463,(zp true [14,21] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R u90 Z1290 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z724,(zp true [31,35] [16] 0 0 (by decide)),Z724,Z724⟩,⟨(R Z1541 u26 26),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2435,(zp false [3,33,39] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3378,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z1025,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1025,Z1025⟩,⟨bk43.1.2.1.1.1,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨Z2705,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2705,Z2705⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [22] [16,32] 0 1 (by decide)) u87 87),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1153,(zp true [11,26,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2046,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨Z2893,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1383,(zp true [14,26,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3235,(zp false [18,23,39] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1586,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1064,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1064,Z1064⟩,⟨Z1862,(zp true [26,31,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u38 Z2754 38),(zp false [6,17,30] [] 0 0 (by decide)),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z328,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),Z328,Z328⟩,⟨Z1170,(zp true [11,31,47] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z2084,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2084,Z2084⟩,⟨(R u124 (R u90 Z2988 90) 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [21,62] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2312 45),(zp false [3,20,33] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3268,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3268,Z3268⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1614,(zp true [21,28,35] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u113 Z2521 113),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(zp false [23,30,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 52 0 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1098,(zp true [11,14,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1887,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1887,Z1887⟩,⟨(R Z2834 u120 120),(zp false [6,23,33] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [11,21] [32] 0 1 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [11,47,62] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2177,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2177,Z2177⟩,⟨(R u124 Z3083 124),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1490,(zp true [19,21,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3321,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u16 Z1637 16),(zp true [21,38,47] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3572,(zp false [23,53,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 11 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z1004,(R (zp true [7,21,35] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨Z1731,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1731,Z1731⟩,⟨(R u56 Z2634 56),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z188,(zb 61 2 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z188⟩,⟨Z1125,(zp true [11,21,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2009,(zp true [35,38,47] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨(R u56 Z2855 56),(zp false [6,33,54] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,28] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3165,(zp false [17,51,63] [] 0 0 (by decide)),Z3165,Z3165⟩⟩,⟨⟨Z767,(zp true [31,38] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1574,(zp true [19,31,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2478,(zp false [3,39,53] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3388,(zp false [20,30,54] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 4 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1034,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1034,Z1034⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1157,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1157,Z1157⟩,⟨(R u38 Z2050 38),(zp false [3,39] [46] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [19,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1398,(zp true [14,28,41] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3244,(zp false [18,23,63] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1590,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3489,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1076,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u126 126),Z1076,Z1076⟩,⟨Z1870,(zp true [26,41,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(zp false [6,17,54] [] 0 0 (by decide)),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z335,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),Z335,Z335⟩,⟨Z1202,(zp true [11,35,41] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨(R (R Z2099 u102 102) u120 120),(zp false [23,53] [40] 1 0 (by decide)),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z583 16),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1437 u26 26) u60 60),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u56 Z3278 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z941,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z941,Z941⟩,⟨Z1621,(zp true [21,31,35] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3531,(zp false [23,33,39] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 55 3 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1102,(zp true [11,14,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [11,26] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1253 u120 120),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2202,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨(R u124 Z3099 124),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,31] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1507,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3325,(zp false [20,23,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u16 Z1642 16),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2575,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩,⟨Z3581,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 34 4 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z1008,(R (zp true [7,21,62] [] 0 0 (by decide)) u8 8),Z1008,Z1008⟩,⟨Z1755,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1755,Z1755⟩,⟨(R u124 Z2663 124),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z192,(zb 62 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z192⟩,⟨(R Z1143 u94 94),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2021,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨(R u56 Z2859 56),(zp false [6,51,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2241 107),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3174,(zp false [18,20,23] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨(R Z775 u80 80),(zp true [31,47] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1578,(zp true [19,31,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2486 u80 80),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3415,(zp false [20,39,53] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 2 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨(R Z1039 u92 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,(zp true [26,28,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,19] [16] 1 0 (by decide)) u8 8),Z300,Z300⟩,⟨Z1161,(zp true [11,28,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u56 Z2055 56),(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2963,(zp false [17,18,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,28] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1407 u92 92),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3258,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R Z904 u26 26),(zp true [41,62] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1599,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1599,Z1599⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3496,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 2 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1877,Z1877⟩,⟨(R u56 Z2789 56),(zp false [6,18,53] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1210 56),(zp true [11,38,41] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1468,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨bk109.1.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 Z3296 124),(zp false [18,30,63] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z957,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z957,Z957⟩,⟨Z1625,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3545,(zp false [23,39,51] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z172,(zb 57 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z172⟩,⟨Z1106,(zp true [11,19,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u38 Z1944 38),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 Z2843 56),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1275 u26 26),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 (R Z3103 u92 92) 124),(zp false [17,30,51] [] 0 0 (by decide)),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1515 u94 94),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3339,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z992,(R (zp true [7,19,21] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨Z1660,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1660,Z1660⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3594,(zp false [24,30,53] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 0 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z1018,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u87 87),Z1018,Z1018⟩,⟨Z1781,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨(R Z2677 u120 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 62 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1149,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1149,Z1149⟩,⟨Z2032,(zp true [38,47,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2863 56),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,62] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1362,(zp true [14,26,28] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3182,(zp false [18,23,24] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z787 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1582,(zp true [19,38,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,54,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3434,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 0 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1044,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1044,Z1044⟩,⟨Z1856,(zp true [26,31,38] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2745 56),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1165,(zp true [11,28,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u56 (R u38 Z2063 38) 56),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u56 (R u38 Z2063 38) 56),(R u56 (R u38 Z2063 38) 56)⟩,⟨(R (R Z2972 u26 26) u60 60),(zp false [17,20,23] [] 0 0 (by decide)),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [21,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1411 u92 92),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3263,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z908 u26 26),(zp true [47,62] [32] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1605,(zp true [21,26,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3505,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [30,33,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1094 u87 87),(zp true [11,14,26] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1882,(zp true [28,31,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2803,(zp false [6,20,54] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z385,(R (zp true [7,62] [32] 0 0 (by decide)) u8 8),Z385,Z385⟩,⟨Z1238,(zp true [11,41,47] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1474,(zp true [19,21,31] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [18,53,54] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z962,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z962,Z962⟩,⟨Z1630,(zp true [21,35,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3553,(zp false [23,39,63] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z178,(zb 57 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z178⟩,⟨Z1110,(zp true [11,21,26] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u38 Z1959 38),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2847 56),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [14,21,31] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,33,39] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [28,38] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1523,(zp true [19,26,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3357,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z996,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨(R (R Z1676 u80 80) u92 92),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.2.1.2.1.2.1,(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3601,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 31 0 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1001,(R (zp true [7,21,26] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,27,54] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 61 0 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z185⟩,⟨Z1115,(zp true [11,21,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u38 Z1969 38),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2852 56),(zp false [6,30,54] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z474,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z474,Z474⟩,⟨Z1306,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z726 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u16 Z2455 16),(zp false [3,33,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3382,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 1 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z1027,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨Z1807,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1807,Z1807⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [22] [16,32] 1 0 (by decide)) u87 87),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1154,(zp true [11,26,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2047,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1385,(zp true [14,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3236,(zp false [18,23,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1587,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1587,Z1587⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3465,(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1065,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z1065,Z1065⟩,⟨Z1863,(zp true [26,35,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(zp false [6,17,33] [] 0 0 (by decide)),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z330,(R (zp true [7,31] [16] 0 0 (by decide)) u8 8),Z330,Z330⟩,⟨Z1173,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1173,Z1173⟩,⟨Z2093,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,⟨Z2999,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z577 16),(zp true [21,62] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,(zp true [14,35,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u56 Z3272 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u90 Z927 90),(R (zp true [7,11,21] [] 0 0 (by decide)) u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,(zp true [21,28,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2522,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨Z3519,(zp false [23,30,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,(m.conC 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z139⟩,⟨Z1099,(zp true [11,14,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1888,(zp true [28,41,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [6,23,53] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2178,(zp false [39,63] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 Z3089 124),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1492,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1492,Z1492⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3322,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1638,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1638,Z1638⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3575,(zp false [23,54,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [7,21,38] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨(R u38 Z1742 38),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u56 Z2647 56),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z189,(zb 61 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z189⟩,⟨Z1128,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1128,Z1128⟩,⟨Z2017,(zp true [35,41,47] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2856 56),(zp false [6,33,63] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,31] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1353 90),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3169,(zp false [17,53,54] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R Z772 u80 80),(zp true [31,41] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,(zp true [19,31,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2483 u80 80),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3405,(zp false [20,30,63] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 5 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1158,(zp true [11,26,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u38 Z2051 38),(zp false [3,39] [46] 0 1 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2942,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1399,(zp true [14,28,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3246,(zp false [18,24,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1591,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3491,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 47 3 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨Z1077,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1077,Z1077⟩,⟨Z1874,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1874,Z1874⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [6,17,63] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z341,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),Z341,Z341⟩,⟨(R u56 Z1205 56),(zp true [11,35,47] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2101 u102 102) u120 120),(R (zp false [27,53] [40] 0 0 (by decide)) u92 92),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1439 u26 26) u60 60),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u56 Z3279 56),(zp false [18,30,51] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z944,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z944,Z944⟩,⟨(R Z1622 u87 87),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3536,(zp false [23,33,53] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(m.conC 9 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1103,(zp true [11,19,21] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u45 (R u38 Z1898 38) 45),(zp true [31,35,38] [] 0 0 (by decide)),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R Z2839 u87 87),(zp false [6,24,39] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [11,28] [32] 0 1 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1254,(zp true [14,19,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2203,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1510,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1510,Z1510⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3326,(zp false [20,23,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z989,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z989,Z989⟩,⟨Z1643,(zp true [21,41,62] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3582,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 0 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z1009,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u87 87),Z1009,Z1009⟩,⟨(R Z1778 u102 102),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u124 Z2668 124),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z193,(m.conC 6 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z193⟩,⟨(R (R Z1145 u70 70) u94 94),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2025,(zp true [38,41,47] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2860 56),(zp false [6,51,63] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,47] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2242,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨Z3176,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z776,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z776,Z776⟩,⟨Z1579,(zp true [19,35,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3417,(zp false [20,39,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 3 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R Z1040 u92 92),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1849,(zp true [26,28,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z320,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),Z320,Z320⟩,⟨Z1162,(zp true [11,28,41] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u56 Z2057 56),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2968 u26 26) u60 60),(zp false [17,18,53] [] 0 0 (by decide)),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,31] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1408 u92 92),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,18,53] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3260,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1601,(zp true [21,26,28] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3498,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 3 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R Z1090 u87 87),(zp true [11,14,19] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,(zp true [28,31,35] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2795 56),(zp false [6,18,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1216 56),(zp true [11,38,47] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1471,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 Z3297 124),(zp false [18,33,53] [] 0 0 (by decide)),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z958,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z958,Z958⟩,⟨Z1626,(zp true [21,31,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3546,(zp false [23,39,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,(zb 57 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z173⟩,⟨Z1107,(zp true [11,19,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u38 Z1950 38),(zp true [31,35,62] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u56 Z2844 56),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z429,(zp true [11,38] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R Z1276 u26 26),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 (R Z3104 u92 92) 124),(zp false [17,30,53] [] 0 0 (by decide)),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1516 u94 94),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3351,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z993,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3596,(zp false [24,30,54] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 1 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z1019,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u87 87),Z1019,Z1019⟩,⟨(R Z1782 u102 102),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2681,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1150,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1150,Z1150⟩,⟨Z2041,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨(R u56 Z2864 56),(zp false [9,23,39] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [19,21] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1365,(zp true [14,26,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3211,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z796 16),(zp true [35,47] [16] 1 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,(zp true [19,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3439,(zp false [23,24,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1050,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),Z1050,Z1050⟩,⟨Z1858,(zp true [26,31,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 (R u38 Z2748 38) 56),(zp false [6,9,39] [] 0 0 (by decide)),(R u56 (R u38 Z2748 38) 56),(R u56 (R u38 Z2748 38) 56)⟩⟩,⟨⟨(R Z324 u8 8),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1166,(zp true [11,31,35] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u56 Z2066 56),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 Z2975 124),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z559,(zp true [21,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1412,(zp true [14,31,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3264,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z920 90),(zp true [47,62] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1608,(zp true [21,26,47] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3506,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 3 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1095,(zp true [11,14,28] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1884,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨Z2807,(zp false [6,23,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z386,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),Z386,Z386⟩,⟨Z1239,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1239,Z1239⟩,⟨Z2155,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [22,47] [32] 0 0 (by decide)) u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1475,(zp true [19,21,35] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨(R u109 Z2328 109),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(zp false [18,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z970,(R (zp true [7,14,21] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨(R u16 Z1631 16),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3555,(zp false [23,51,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z179,(m.conC 2 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z179⟩,⟨Z1111,(zp true [11,21,28] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u38 Z1962 38),(zp true [31,38,62] [] 0 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2848 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1283 90),(zp true [14,21,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,33,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [28,47] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1528,(zp true [19,26,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,30,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3372,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z997,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3602,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
