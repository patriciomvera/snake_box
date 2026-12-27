import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s33539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 1946378251) (lf 927820696397660176) (lf 1946378251) (lf 1946378251)) (node (lf 31339638497305) (lf 1071972719321268238) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 1098971778305130538) (lf 1925283) (lf 1925283))) (node (node (lf 22541129293831) (lf 3375485) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229502117) (lf 954849988058529820) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 14161510448) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 103365233475622) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611021453) (lf 116559171977244) (lf 11611021453) (lf 11611021453)) (node (lf 15772115115) (lf 927828389891932190) (lf 15772115115) (lf 15772115115)) (node (lf 13624713357) (lf 936836692550746120) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 1071961177536184382) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 116561319788628) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 954865381221597242) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 1071933684510490636) (lf 974937) (lf 974937)) (lf 3490065))) (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 1279072873654468628) (lf 6198817661073102192664) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559979) (lf 116009483894820) (lf 105016045559979) (lf 105016045559979)) (node (lf 15906709733) (lf 936849888300892216) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 878285499884830736) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174565) (lf 954857684640038940) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 950363987328352312) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 846777896424374314) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 107212987940894) (lf 13892722831) (lf 13892722831)) (node (lf 95119232770189) (lf 810740296198815784) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 846770197561163784) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389615731) (lf 8781587032269226901566) (lf 8389615731) (lf 8389615731))) (node (node (lf 117110136283283) (lf 684626316653428752) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 113258154016832) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 936826793187737614) (lf 761931) (lf 761931)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 105014032031887) (lf 774702703086764056) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 950363985986175012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927751) (lf 1071986464424575084) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793767399558) (lf 79173293465616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728186064937) (lf 109955995140124) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 950373883335802942) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726385) (lf 127555966140464) (lf 7315726385) (lf 7315726385))) (node (node (lf 26939175837705) (lf 102258876825635) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040419495) (lf 810742495222071340) (lf 16040419495) (lf 16040419495)) (node (lf 14027448521) (lf 936852085713534984) (lf 14027448521) (lf 14027448521)) (lf 14093884496544365527102)) (node (node (lf 188435) (lf 711647910256951312) (lf 188435) (lf 188435)) (node (lf 103915996881045) (lf 950340894362599432) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056347) (lf 936830091722620948) (lf 2056347) (lf 2056347)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 954846689523925016) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 1062965521677123622) (lf 4228341791) (lf 4228341791)) (node (lf 13282128667113555558440) (lf 1044925280483147812) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624500363) (lf 107213658325020) (lf 13624500363) (lf 13624500363)) (node (lf 1044928033423917192) (lf 7822176178857304195102) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 720652915320127496) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 855787295239290930) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 113254932701248) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477613) (lf 94566456721452) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 765699906978791436) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 10330573028832560971784) (lf 774698309201002512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7986470969) (lf 950352989259120652) (lf 7986470969) (lf 7986470969)) (node (lf 843843) (lf 1044925284241702948) (lf 843843) (lf 843843)) (lf 3162419)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 3959676955) (lf 79173293932560) (lf 3959676955) (lf 3959676955)) (node (lf 12416622761) (lf 950352989795991572) (lf 12416622761) (lf 12416622761)) (node (lf 8929278100447367282850) (lf 104464342564912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 837761893560287260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 129756532932656) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 846777896155938854) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270731) (lf 10939777052) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941055131661) (lf 900806795214782494) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513037) (lf 738665108900970504) (lf 15906513037) (lf 15906513037)) (node (lf 2023655) (lf 1062957276816310340) (lf 2023655) (lf 2023655))) (node (node (lf 15944596496389) (lf 116561319805012) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061900174174208146) (lf 900822188511789114) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 1044938477039058956) (lf 974871) (lf 974871)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 711652308303462424) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 116010423418930) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 1098979474886524984) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 107212047613968) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 98960341893148) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912860231) (lf 1044936275599810616) (lf 6912860231) (lf 6912860231)) (node (lf 8523735119) (lf 1062952877561839658) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671480967) (lf 92369916493864) (lf 10671480967) (lf 10671480967)) (node (lf 103915460010125) (lf 900812289283194920) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 855758700152225800) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523833403) (lf 8781713156148537688168) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283269) (lf 810727101253779472) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 954873080487510088) (lf 134702591025331) (lf 134702591025331)) (node (lf 680011) (lf 1062952875682791438) (lf 680011) (lf 680011)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 855771900802154638) (lf 774702707247513624) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916332548268) (lf 1062965521542905892) (lf 103916332548268) (lf 103916332548268)) (node (lf 16577798375) (lf 846768000416923684) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 89620398735384) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335525) (lf 8456241180) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1098994320306765886) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657385143260282928) (lf 936853181466918960) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10035244958226898321416) (lf 927848738104918074) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12819161231) (lf 837764097012875308) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 7674701293364533772296) (lf 114912858284177) (lf 114912858284177)) (lf 3187075)) (node (node (lf 10671562903) (lf 6346436645261274316816) (lf 10671562903) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 950352988990685192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369885) (lf 7674674278363839266836) (lf 8389369885) (lf 8389369885)) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 927825094444171288) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 950357389318963242) (lf 12819325087) (lf 12819325087)) (node (lf 15638241481) (lf 7674674287159932289060) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559941) (lf 107213926793244) (lf 15944059559941) (lf 15944059559941)) (node (lf 58827831861259) (lf 774706001621647390) (lf 58827831861259) (lf 58827831861259)) (node (lf 1044949476249747592) (lf 7674476113383164837896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727329300533) (lf 936852088934760504) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 936836693155233932) (lf 116553870237760) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3288670225) (lf 900818886352961588) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 1062937482385784844) (lf 64327672045637) (lf 64327672045637)) (lf 3326217)) (node (node (lf 88520954912905) (lf 810727106220032016) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512781245633052694) (lf 116009215311886) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 106994141370981130044981282) (lf 103365234393126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3260741) (lf 548883) (lf 548883)) (node (lf 10671579275) (lf 810731499300290584) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 116011094409236) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258181) (lf 129753110380592) (lf 7047258181) (lf 7047258181))) (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912532487) (lf 954855485616750620) (lf 6912532487) (lf 6912532487)) (node (lf 11953940565910645915652) (lf 950367285460631602) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 9002839861568947552294) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794823) (lf 927848736225869854) (lf 43432789794823) (lf 43432789794823)) (node (lf 59926403964941) (lf 954849990743326750) (lf 59926403964941) (lf 59926403964941)) (node (lf 129756332376204) (lf 8560027915313891016712) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577798329) (lf 1098992670905106512) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 954865384040333370) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 765699907113009166) (lf 1728663) (lf 1728663)) (lf 3408153))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 6346436649659320827928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 127557510103144) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443547813) (lf 127555966599272) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001391241) (lf 837759150552727568) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 98964368424988) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 116011228954686) (lf 15503794375) (lf 15503794375)) (node (lf 131407344877774) (lf 855785088431358000) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7600770206283894702214) (lf 94566456254508) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846771849111306380) (lf 92367432974376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071971074416656526) (lf 7674647250169005228040) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727732084845)) (node (node (lf 7822230218758660702340) (lf 927820693310242832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 954876379156611150) (lf 99517816152213) (lf 99517816152213)) (node (lf 614427) (lf 87970862727188) (lf 614427) (lf 614427)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 10805829777) (lf 810731504132325400) (lf 10805829777) (lf 10805829777)) (node (lf 12685050028) (lf 116009617195046) (lf 12685050028) (lf 12685050028)) (node (lf 16040911015) (lf 765702099828031524) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 927848735823216664) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 109959619084316) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 1071972723750453328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852679219) (lf 1062963868517138480) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 102263037575203) (lf 79724190736521) (lf 79724190736521)) (node (lf 104465014505614) (lf 94566322012204) (lf 104465014505614) (lf 104465014505614)) (node (lf 1712273) (lf 8707800026287440527368) (lf 1712273) (lf 1712273)) (lf 3252619)) (node (node (lf 711652314142883974) (lf 756683910557270032) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857884217955877012) (lf 116011094310920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712289) (lf 1062952876085444628) (lf 1712289) (lf 1712289)) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 83571340443672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047669808) (lf 950367284923760682) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1049465172316979368) (lf 855787294299766820) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887652990688889487364) (lf 102259078152220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 810734798640676894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302214667) (lf 7010402333927667777544) (lf 5302214667) (lf 5302214667)) (node (lf 13724936101521842143284) (lf 7674701319752812838968) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 82814444134824463330082835) (lf 10939777088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 98964502741044) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 8707601870102859120652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293453)) (node (node (lf 720660063086346376) (lf 837748703984304144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543157) (lf 950357387439915022) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 1071947981517602854) (lf 1876163) (lf 1876163)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 837756402512576650) (lf 927825091356753944) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957843482) (lf 1044951121959649300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 103366039699506) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 3506559) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15503515783) (lf 837764092583575580) (lf 15503515783) (lf 15503515783)) (node (lf 117111478853765) (lf 1071972721737187378) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389500973) (lf 8560226090190170095654) (lf 8389500973) (lf 8389500973))) (node (node (lf 113809185431691) (lf 107212987924510) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926403915789) (lf 774711499179786280) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 846767998537875464) (lf 44535523106831) (lf 44535523106831)) (node (lf 1908921) (lf 1099008064067895404) (lf 1908921) (lf 1908921))) (node (node (lf 83418980840614172431630340) (lf 6862873421732043227152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 109959484866624) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254024700054) (lf 1071944681774759950) (lf 135254024700054) (lf 135254024700054)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 88521357615247) (lf 7822176175558769311768) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001260109995) (lf 950352990869733412) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 1071961175657136190) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 89619862355984) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 927843783054671900) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 127557510332520) (lf 15503777927) (lf 15503777927)) (node (lf 7449944145) (lf 1098979471933243440) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361898509) (lf 927848737702264884) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 927833890537193512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 8560117987306438590472) (lf 5436465225) (lf 5436465225)) (lf 1711436586065690716)) (node (node (lf 1677910035) (lf 6198817656675055681552) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447573) (lf 116009886015530) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 846766899831537684) (lf 2056403) (lf 2056403)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 837753101896597528) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 950363986120392742) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 828752495148138532) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 89620399243288) (lf 10403045515) (lf 10403045515)) (node (lf 128104447385737) (lf 116556688949276) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1071986467847127148) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846348531) (lf 1071984262045827120) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059465) (lf 109962102112320) (lf 114908697059465) (lf 114908697059465)) (node (lf 130854635749518) (lf 900814491930394668) (lf 130854635749518) (lf 130854635749518)) (node (lf 679955) (lf 639588116121894924) (lf 679955) (lf 679955)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 774698305040252944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825623063) (lf 1044951121154342920) (lf 3825623063) (lf 3825623063)) (node (lf 942181) (lf 765702107344224292) (lf 942181) (lf 942181)) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 837756396002066460) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926222979120) (lf 1071972721200316458) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315742763) (lf 1062952877159186468) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 13086752796) (lf 9731940491) (lf 9731940491)) (node (lf 102815948431499) (lf 837756396404949022) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663115) (lf 765699906710355976) (lf 1663115) (lf 1663115)) (node (lf 16443547829) (lf 9003056044246666379320) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 954876383787122766) (lf 10403111059) (lf 10403111059)) (node (lf 92487031319405306755432466) (lf 954862085505450036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154714497172) (lf 103363488645132) (lf 134154714497172) (lf 134154714497172)) (lf 3375377)) (node (node (lf 828750302635262088) (lf 79173159223312) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543129) (lf 950367283044712462) (lf 4362543129) (lf 4362543129)) (node (lf 1892547) (lf 103365502828586) (lf 1892547) (lf 1892547)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 3959660571) (lf 927820696531877904) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 1098994317085540366) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 97867272699952) (lf 1990851) (lf 1990851))) (node (node (lf 22541666164743) (lf 3391869) (lf 22541666164743) (lf 22541666164743)) (node (lf 6641602578041397330052) (lf 86869740339228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 116011630624816) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 855775192826642470) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 116561319460892) (lf 11610988677) (lf 11610988677)) (node (lf 8633913990596238000266) (lf 954849988058808350) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906463885) (lf 1044923083607834632) (lf 15906463885) (lf 15906463885)) (node (lf 8523800679) (lf 1098982775300456510) (lf 8523800679) (lf 8523800679))) (node (node (lf 46730922074131) (lf 116556688949283) (lf 46730922074131) (lf 46730922074131)) (node (lf 837768498751226002) (lf 102262903406650) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729111) (lf 846777894411108364) (lf 729111) (lf 729111)) (lf 3522833))) (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 1279072873654468620) (lf 6346391613663047041048) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105016045559963) (lf 116009618112550) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443580645) (lf 1044936279357980728) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 79167186239504) (lf 110512261111943) (lf 110512261111943)) (node (lf 22542605918217) (lf 94566321848348) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 950367285863284792) (lf 5302198343) (lf 5302198343)) (node (lf 8523735147) (lf 882808892466692138) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671480971) (lf 92369916002344) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125925) (lf 810740300359565352) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 7674611221371986198536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615723) (lf 8707908152260916215888) (lf 8389615723) (lf 8389615723))) (node (node (lf 99516071190661) (lf 711647907975233552) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 116556554731584) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007709) (lf 8560117990604973473806) (lf 1007709) (lf 1007709)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 720663361889681550) (lf 7379472332187444281368) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224218816401005428890) (lf 950367284521107492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7449927719) (lf 1099009161700474990) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 107212048416784) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 113254932676636) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 1044951124778221630) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315529777) (lf 129754989428784) (lf 7315529777) (lf 7315529777))) (node (node (lf 44531361882121) (lf 102265520652346) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819193999) (lf 810742499248603180) (lf 12819193999) (lf 12819193999)) (node (lf 1712335) (lf 1044938476770623496) (lf 1712335) (lf 1712335)) (lf 14093884494345342271550)) (node (node (lf 253975) (lf 7822131135164449013776) (lf 253975) (lf 253975)) (node (lf 134702859460773) (lf 87970057707528) (lf 134702859460773) (lf 134702859460773)) (node (lf 137453047988378) (lf 1098959680723877908) (lf 137453047988378) (lf 137453047988378)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 83571205734424) (lf 1400995) (lf 1400995)) (node (lf 8523341883) (lf 1071972720931880998) (lf 8523341883) (lf 8523341883)) (node (lf 15638257865) (lf 1062939679261065252) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 94560953065500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 756691607138664478) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747652) (lf 630578717843881992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727329415253) (lf 1062952878098710578) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114909770817673) (lf 113262784528448) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288702993) (lf 837768491032854580) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 87970325856268) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 88520954929301) (lf 6862999522521609830416) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228276263) (lf 116011094343692) (lf 4228276263) (lf 4228276263)) (node (lf 942187) (lf 765703206855852070) (lf 942187) (lf 942187)) (lf 3195187)))) (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 3959644179) (lf 711652306021744664) (lf 3959644179) (lf 3959644179)) (node (lf 12416622745) (lf 116008409235476) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 107762877497392) (lf 1876069) (lf 1876069))) (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 92363272028188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692805) (lf 950360688390766642) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040943787) (lf 7674674288259443916838) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204103) (lf 13087260700) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926672416811) (lf 900806795349000222) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906414733) (lf 6789140484234552836104) (lf 15906414733) (lf 15906414733)) (node (lf 2023669) (lf 1044949475376562256) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 10939777148) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 927843786141843514) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 1062952875548573708) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 34636696870927) (lf 7822131139562495524888) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001394393267) (lf 116010826072120) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 104466222415934) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 878288798419763216) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 900818886352863260) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181895) (lf 1062965522885083192) (lf 5302181895) (lf 5302181895)) (node (lf 69826438291535) (lf 828760191729549360) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955783) (lf 107213659029544) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304812884133) (lf 927833887450071080) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 882780298319101960) (lf 131405532684431) (lf 131405532684431)) (lf 16846315707)) (node (node (lf 810731505810817156) (lf 837748699420655632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 954873080621727816) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007699) (lf 7674701296663068655630) (lf 1007699) (lf 1007699)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 810731500105793560) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916332548268) (lf 1071972720797663268) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638257863) (lf 7674593222366639472676) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 83567380529176) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 927851479636181020) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 1044951125180874820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1657385142991847472) (lf 936856480001851440) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10035389090457605750796) (lf 102262903357475) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583335) (lf 900814488306450476) (lf 16040583335) (lf 16040583335)) (node (lf 14027448465) (lf 8560145008904202862600) (lf 14027448465) (lf 14027448465)) (lf 3195139)) (node (node (lf 10268893319) (lf 6641584550441164013584) (lf 10268893319) (lf 10268893319)) (node (lf 9002857885867424759972) (lf 116007603929096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778319) (lf 8560117993903508357140) (lf 778319) (lf 778319)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 927825094578389016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819316894) (lf 950360687853895722) (lf 12819316894) (lf 12819316894)) (node (lf 15638241449) (lf 8560118002699601379364) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 98966985670684) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994520700901422022666) (lf 7379472335485979164702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1044949476249731208) (lf 720654014831771656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329169461) (lf 1044938479991849016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233928) (lf 116561319460928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362477585) (lf 927840484519837748) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 6272631652368769122316) (lf 64327135043605) (lf 64327135043605)) (lf 3178765)) (node (node (lf 101715631349909) (lf 837748699823554576) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544570589206) (lf 950349690858405902) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1892581) (lf 936839992696242214) (lf 1892581) (lf 1892581)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 837753097467166744) (lf 12550660251) (lf 12550660251)) (node (lf 32439015923739) (lf 950363984912433172) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 130852622024752) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 92367298560028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295834821) (lf 950373882530496562) (lf 14295834821) (lf 14295834821)) (node (lf 1941613) (lf 936852087726800934) (lf 1941613) (lf 1941613))) (node (node (lf 9961376916589078724614) (lf 954852741804097566) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941055082509) (lf 954849990877544478) (lf 26941055082509) (lf 26941055082509)) (node (lf 129755929673868) (lf 8781388844198808289288) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007273) (lf 1062977068025610344) (lf 2007273) (lf 2007273))) (node (node (lf 29139004465157) (lf 6198790635077291409424) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864371) (lf 102263038115898) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023623) (lf 87970460073998) (lf 2023623) (lf 2023623)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777367054) (lf 6641584554839210524696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 130852622024787) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369543845) (lf 129754989854828) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 878304191582781456) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061861) (lf 98964502642716) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 116011631607876) (lf 13490512007) (lf 13490512007)) (node (lf 7449976937) (lf 936849882931986480) (lf 7449976937) (lf 7449976937))) (node (node (lf 1187857) (lf 98960341893155) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674276) (lf 7822320299542938452008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071971074416623758) (lf 846777894142672904) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 14020088513050675347548)) (node (node (lf 954862087049461892) (lf 954842291477118992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 113258154393678) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007643) (lf 103364831641620) (lf 1007643) (lf 1007643)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 10805780625) (lf 810731504266543128) (lf 10805780625) (lf 10805780625)) (node (lf 1564735) (lf 950357389050527782) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 846770199440212004) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 89620399226904) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 113258019799068) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1062977069569114216) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 1071971067906097200) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417992845) (lf 102265521160250) (lf 88520417992845) (lf 88520417992845)) (node (lf 130854635782310) (lf 94566456229932) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027399313) (lf 8781587002582412951560) (lf 14027399313) (lf 14027399313)) (lf 3285391)) (node (node (lf 1253401) (lf 756683910691487760) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 950363984107126792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1704096) (lf 1098981673104474132) (lf 1704096) (lf 1704096)) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 756691601501437980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028280) (lf 950373881993625642) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925227) (lf 882808892064038948) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 4295254044) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550774955) (lf 7822230222052832739358) (lf 12550774955) (lf 12550774955)) (node (lf 12175328513094792527882) (lf 7674485120582419595272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662549) (lf 8560226100085774745656) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 13087260736) (lf 10134659219) (lf 10134659219)) (node (lf 7717953587) (lf 900818889842688052) (lf 7717953587) (lf 7717953587)) (node (lf 134704470204565) (lf 765688905688498188) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 828750302635278484) (lf 900799095143661584) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 950360685974847502) (lf 3825639465) (lf 3825639465)) (node (lf 1876131) (lf 93469226172458) (lf 1876131) (lf 1876131)) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 51129237020685) (lf 954846689523630104) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104749883086422042) (lf 1062965520469164052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7852564549) (lf 1071954578587369522) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035920284480454790) (lf 94562295316508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369674949) (lf 1098994319501459506) (lf 15369674949) (lf 15369674949)) (node (lf 15906726061) (lf 103365501911082) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956871) (lf 86869874597918) (lf 9731956871) (lf 9731956871)) (node (lf 11068532859376786292748) (lf 7822194198753371848744) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 43435743043599) (lf 7674593206973476683784) (lf 43435743043599) (lf 43435743043599)) (node (lf 135256306679992) (lf 7674728344649111994430) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 83418980840616371656237060) (lf 684626312492679184) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 109959619084352) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 846770197963816974) (lf 5973385289) (lf 5973385289)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 105014166282395) (lf 756688308603781144) (lf 105014166282395) (lf 105014166282395)) (node (lf 7010609527555859234970) (lf 950357388916310052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 1071964474192019524) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 107212048400400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 954865381221548060) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 129756533588076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944113) (lf 104466221613104) (lf 7449944113) (lf 7449944113))) (node (node (lf 26939175854089) (lf 98964502642723) (lf 26939175854089) (lf 26939175854089)) (node (lf 1062952877763625100) (lf 954855488435683368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 8781478916191355863048) (lf 44535523123217) (lf 44535523123217)) (lf 1711436585663037532)) (node (node (lf 2080579607) (lf 6346391609265000529936) (lf 2080579607) (lf 2080579607)) (node (lf 134702859493557) (lf 116011228192830) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728667) (lf 801722100888240148) (lf 1728667) (lf 1728667)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 837753102030815256) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 950367284655325222) (lf 4362592287) (lf 4362592287)) (node (lf 7047274569) (lf 103365099257892) (lf 7047274569) (lf 7047274569))) (node (node (lf 11476787339) (lf 83571339976728) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 8456732700) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 1099008065611399276) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 1071986461069115440) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817679) (lf 109964249595968) (lf 114909770817679) (lf 114909770817679)) (node (lf 26941055115281) (lf 927836089560449068) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 846754804666581004) (lf 1745107) (lf 1745107)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 7379472327789397770256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7986421811) (lf 1062965519663857672) (lf 7986421811) (lf 7986421811)) (node (lf 827459) (lf 90170691289124) (lf 827459) (lf 827459)) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 86865713807388) (lf 99517145063557) (lf 99517145063557)) (node (lf 1597507) (lf 1098994318964588586) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 1098981674178215972) (lf 7449960491) (lf 7449960491))) (node (node (lf 11610988683) (lf 109962102112284) (lf 11610988683) (lf 11610988683)) (node (lf 129205167038635) (lf 837756400431480862) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 87970057420808) (lf 13893197963) (lf 13893197963)) (node (lf 16443416757) (lf 936853188714823742) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 113262784905294) (lf 12013723795) (lf 12013723795)) (node (lf 102816485367955) (lf 98964503232564) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098995421161226388) (lf 855760899175481356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408145)) (node (node (lf 1269787) (lf 79173293441040) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 950373880114577422) (lf 3825541145) (lf 3825541145)) (node (lf 1892515) (lf 882798996190953514) (lf 1892515) (lf 1892515)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 2080595987) (lf 954842294161932304) (lf 2080595987) (lf 2080595987)) (node (lf 11511056563710483300376) (lf 950349691261059092) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1990819) (lf 101165807632432) (lf 1990819) (lf 1990819))) (node (node (lf 40134925950983) (lf 3416479) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113757855906) (lf 86869874556956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 116012436029488) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 936839987327270950) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 10939760668) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 86869740617758) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 1071944681372106760) (lf 15906513093) (lf 15906513093)) (node (lf 1040503) (lf 936856487249707076) (lf 1040503) (lf 1040503))) (node (node (lf 29139004465171) (lf 116559172321364) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089973376486105250) (lf 102263037624378) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 974919) (lf 882808890453426188) (lf 974919) (lf 974919)) (lf 3358995))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 10478164980977407000588) (lf 6641539518842936737816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528627387) (lf 116009886548010) (lf 138001528627387) (lf 138001528627387)) (node (lf 15638241477) (lf 1062950677867495480) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 89619861569552) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241189) (lf 94566456066076) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 950373882933149752) (lf 6912811079) (lf 6912811079)) (node (lf 8523735143) (lf 936852087995236394) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124955787) (lf 107213658521640) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884139) (lf 837761893963087912) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 828737101985349640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615675) (lf 8781695128555888640080) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108257235077) (lf 756683904920027152) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447603) (lf 116556688949312) (lf 103916265447603) (lf 103916265447603)) (node (lf 761883) (lf 936852086116188174) (lf 761883) (lf 761883)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 855771900802187414) (lf 7822194189957278826520) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227823600260169882) (lf 950373881590972452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 747687701318516772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 116553870213148) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 1062965523287736382) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047094321) (lf 130854501072944) (lf 7047094321) (lf 7047094321))) (node (node (lf 44533509398541) (lf 102259078201402) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583339) (lf 837764092986343468) (lf 16040583339) (lf 16040583339)) (node (lf 14027448465) (lf 1062952875280138248) (lf 14027448465) (lf 14027448465)) (lf 115457101795695841518534718)) (node (node (lf 188423) (lf 711647914283483152) (lf 188423) (lf 188423)) (node (lf 134702859460757) (lf 950349690455752712) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369941) (lf 846774596413046804) (lf 8389369941) (lf 8389369941)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 83571339952152) (lf 1466531) (lf 1466531)) (node (lf 69823216705567) (lf 1098994318696153126) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257833) (lf 846774597486788644) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 94568939094044) (lf 1155085) (lf 1155085)) (node (lf 1044936279962452104) (lf 756691607272882206) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 936859236700815496) (lf 846753704886501384) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329415221) (lf 1098981675117740082) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 720655664502898824) (lf 116553870213155) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416572945) (lf 837768495059386420) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327403610181) (lf 103364831576076) (lf 64327403610181) (lf 64327403610181)) (lf 3260681)) (node (node (lf 84122774184073) (lf 810727102059282448) (lf 84122774184073) (lf 84122774184073)) (node (lf 3422871575) (lf 1044951121422778380) (lf 3422871575) (lf 3422871575)) (node (lf 876611) (lf 91270202916902) (lf 876611) (lf 876611)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 3959644171) (lf 756688302966538264) (lf 3959644171) (lf 3959644171)) (node (lf 12416524441) (lf 950357387842568212) (lf 12416524441) (lf 12416524441)) (node (lf 7315726437) (lf 114359947362352) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 900812289282998300) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 116011094655026) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 8560118003799113007142) (lf 16846250155) (lf 16846250155))) (node (node (lf 43431850270727) (lf 89620801388574) (lf 43431850270727) (lf 43431850270727)) (node (lf 24741897609229) (lf 927828392979054622) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332376260) (lf 846766899026231304) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023657) (lf 1062963873886077008) (lf 2023657) (lf 2023657))) (node (node (lf 46731190542357) (lf 13087260796) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 927843786276061242) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 1098981672567603212) (lf 1728711) (lf 1728711)) (lf 3326229))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 711652312329994264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399583387) (lf 14161510560) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 107764757299268) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 774708755769425936) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174537) (lf 927840484519739420) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 1071972722139840568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 103366038798384) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 94568939257900) (lf 13892706439) (lf 13892706439)) (node (lf 130303739076749) (lf 954855485616947240) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656582) (lf 936823494652854280) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846250171)) (node (node (lf 954846693886673028) (lf 79169132396560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995733) (lf 109959619510344) (lf 103915996995733) (lf 103915996995733)) (node (lf 679963) (lf 8781587005880947834894) (lf 679963) (lf 679963)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 88521357598865) (lf 7379508360984463310872) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685099188) (lf 1098994318561935396) (lf 12685099188) (lf 12685099188)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 107212584779800) (lf 5033287691) (lf 5033287691)) (node (lf 128104447402149) (lf 954873077803057180) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 1044951125986181200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1657384043480219696) (lf 1044942872669356080) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10035389090457605750792) (lf 102262903431226) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040386703) (lf 927836086473326636) (lf 16040386703) (lf 16040386703)) (node (lf 1712329) (lf 7674728314962298044424) (lf 1712329) (lf 1712329)) (lf 3219847)) (node (node (lf 10671546515) (lf 6862945479326081286160) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 950357387037261832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1040479) (lf 855787293226024980) (lf 1040479) (lf 1040479)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 954846692208443416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356228145) (lf 116011094589482) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474212521) (lf 8781478931584518651940) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 80999653353768227677749252) (lf 102258473984028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736881380184383522) (lf 774706005648179230) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1663051) (lf 639585917098639368) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798452) (lf 1062952878501363768) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 10939760704) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 954862082686713908) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726248130400632900) (lf 738667307924226060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195149)) (node (node (lf 101715094446217) (lf 7822257235954015617040) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437512784544167936022) (lf 950350790370050062) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1925349) (lf 1044926383753330726) (lf 1925349) (lf 1925349)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 12550627475) (lf 83567178907672) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 950367283447365652) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 134151156957232) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766215) (lf 92367432777756) (lf 11342766215) (lf 11342766215)) (node (lf 15369576645) (lf 1044951123972915250) (lf 15369576645) (lf 15369576645)) (node (lf 8389501035) (lf 1044938478783889446) (lf 8389501035) (lf 8389501035))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926672416805) (lf 86869875327006) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756332327052) (lf 747672308155727880) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007225) (lf 1071984267280367720) (lf 2007225) (lf 2007225))) (node (node (lf 46731190509573) (lf 6346364587667236257808) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 927851479636181056) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 103364831592462) (lf 1630359) (lf 1630359)) (lf 3473689))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 756688304577249304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610987) (lf 130856044986478) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003074085041038983332) (lf 130854501482606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261177481) (lf 89619861864464) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 102258876825628) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 114361826435152) (lf 15503843527) (lf 15503843527)) (node (lf 7449976913) (lf 1044936275599491120) (lf 7449976913) (lf 7449976913))) (node (node (lf 9346855575561) (lf 98966985769012) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 900812292772921384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071970524325265550) (lf 7010591485112017682440) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1711436586065756268)) (node (node (lf 954862087250813060) (lf 79173158928400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573461) (lf 116556689277012) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608356753915930) (lf 1071944682177413140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 88521290481808) (lf 837753097870065688) (lf 88521290481808) (lf 88521290481808)) (node (lf 4362592315) (lf 950360687585460262) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 8707628904894762926116) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 107212585271320) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 113258154016796) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1071984268823871592) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 1098992666072973360) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 102263037648954) (lf 114908697059469) (lf 114908697059469)) (node (lf 130853293572238) (lf 7600959372857044434988) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728595) (lf 9002947931467330224136) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 31337759301641) (lf 6641602564839673528336) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228325427) (lf 950367282642059272) (lf 4228325427) (lf 4228325427)) (node (lf 843877) (lf 8781587009179482718228) (lf 843877) (lf 843877)) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 774706000279355420) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 1044951123436044330) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449976939) (lf 936852087592583204) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997286160605188) (lf 10939269148) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234443) (lf 810734802667208734) (lf 11611234443) (lf 11611234443)) (node (lf 1695947) (lf 7674512142180183867400) (lf 1695947) (lf 1695947)) (node (lf 16443662517) (lf 8707800052675719594040) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 109959619084323) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 900818889976905780) (lf 3959840787) (lf 3959840787)) (node (lf 134154714497220) (lf 846770197829599244) (lf 134154714497220) (lf 134154714497220)) (lf 3244303)) (node (node (lf 828746454143238280) (lf 927820693310537744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 116011094360078) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 801734202898137130) (lf 1925351) (lf 1925351)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1279038238836817932) (lf 83571205439512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 94905178124557991190806554) (lf 1071972719723921428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852564517) (lf 103366442352696) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 13086515228) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 900814488306286620) (lf 1384489) (lf 1384489)) (node (lf 14295801989) (lf 116011094704184) (lf 14295801989) (lf 14295801989)) (node (lf 15906676909) (lf 936842186350526506) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431687) (lf 89620801896478) (lf 113809185431687) (lf 113809185431687)) (node (lf 11068532859376786243596) (lf 774711503206318120) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 61028197523471) (lf 8560036922513145774088) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056315) (lf 8560172060188781084734) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 7822104113566684741648) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 954876376337989696) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 103363622862862) (lf 5973385241) (lf 5973385241)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 88521357582479) (lf 756688308737998872) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 950360687451242532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 1062977066146562152) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454313395251101828) (lf 79173293203472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 102262903357468) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 130856045215854) (lf 1646665) (lf 1646665)) (node (lf 7449747505) (lf 107764756545584) (lf 7449747505) (lf 7449747505))) (node (node (lf 44531361898505) (lf 98964502765620) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819194023) (lf 92367433465896) (lf 12819194023) (lf 12819194023)) (node (lf 5436465169) (lf 9002839845076273135624) (lf 5436465169) (lf 5436465169)) (lf 14093884496544902529118)) (node (node (lf 1677910023) (lf 6641539514444890226704) (lf 1677910023) (lf 1677910023)) (node (lf 101716973625493) (lf 130856044576863) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 828743699055116308) (lf 2056395) (lf 2056395)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 900803493190172696) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 950373881725190182) (lf 8523358271) (lf 8523358271)) (node (lf 7047258185) (lf 855774093315014692) (lf 7047258185) (lf 7047258185))) (node (node (lf 13624270987) (lf 107212585287704) (lf 13624270987) (lf 13624270987)) (node (lf 828755251310133384) (lf 6346436652957855711262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 1099009165123027054) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846315699) (lf 846777896961245234) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 113254932676643) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288703017) (lf 954857687324721196) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 7010402336126691033100) (lf 1728707) (lf 1728707)) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 7600833256674315042832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228325415) (lf 1071972718918615048) (lf 4228325415) (lf 4228325415)) (node (lf 876647) (lf 828752502127525924) (lf 876647) (lf 876647)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 900806791724777500) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 116010422517808) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 8560226089090658467876) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 113260637044764) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204227498123) (lf 837756400565698590) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906513099) (lf 828750301493657608) (lf 15906513099) (lf 15906513099)) (node (lf 134705544077493) (lf 1044939579771912254) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013756563) (lf 113262784921678) (lf 12013756563) (lf 12013756563)) (node (lf 133603213615283) (lf 900822184887844922) (lf 133603213615283) (lf 133603213615283)) (node (lf 729171) (lf 936825693676109836) (lf 729171) (lf 729171)) (lf 3440913)) (node (node (lf 2080612379) (lf 900799098633388048) (lf 2080612379) (lf 2080612379)) (node (lf 35737953542185) (lf 1044951121556996110) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 1044928582776586282) (lf 1990891) (lf 1990891)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 2080595979) (lf 954842294296150032) (lf 2080595979) (lf 2080595979)) (node (lf 101716973658265) (lf 950350790772703252) (lf 101716973658265) (lf 101716973658265)) (node (lf 1597603) (lf 12617777200) (lf 1597603) (lf 1597603))) (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 774711497837576220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 127557509644336) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 1044926379994775590) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 13087244316) (lf 1171471) (lf 1171471)) (node (lf 26941055131685) (lf 86869874835486) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 6125057697579801018376) (lf 14027366541) (lf 14027366541)) (node (lf 2023667) (lf 1044942878306795588) (lf 2023667) (lf 2023667))) (node (node (lf 46731190509587) (lf 116556688949315) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089970077883973778) (lf 900822188377571386) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 936852085981970444) (lf 581655) (lf 581655)) (lf 3178773))) (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 1279072873654419468) (lf 6862900447727854010392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399648939) (lf 14161281072) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241445) (lf 1071957877122252856) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 79169333723152) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061863) (lf 837768490630152220) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899528711) (lf 1044951124375568440) (lf 4899528711) (lf 4899528711)) (node (lf 7449927759) (lf 1044938479052324906) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 954855490918711336) (lf 13892706443) (lf 13892706443)) (node (lf 130303739125901) (lf 837761898123837480) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 103363220209672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523833451) (lf 8781713142954398154832) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136316053) (lf 774698303697944592) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 8456732736) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007711) (lf 1044938477173276686) (lf 1007711) (lf 1007711)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 855771900802187406) (lf 774702707113295896) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399665325) (lf 1044951123033391140) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040927463) (lf 6789149506826970382372) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 878304192119652376) (lf 1812045835) (lf 1812045835)) (node (lf 89462576903014139050622984) (lf 8322023452) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 1071972722542493758) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385143260479568) (lf 134153036005424) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44533509398537) (lf 107214866481210) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040419471) (lf 7379535393577343860780) (lf 16040419471) (lf 16040419471)) (node (lf 14027448521) (lf 7231979435594699227144) (lf 14027448521) (lf 14027448521)) (lf 3162371)) (node (node (lf 10268893331) (lf 711647914417700880) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 950350789967396872) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 846777894947979284) (lf 6241820701) (lf 6241820701)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 900803496814116888) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 116009885630506) (lf 8523341855) (lf 8523341855)) (node (lf 128108608430249) (lf 846777896021721124) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 15944059559947) (lf 94562496643100) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 7010393326728413020168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727329300565) (lf 855787295641944120) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 936828446616682632) (lf 116559171977280) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477609) (lf 837768495193604148) (lf 4362477609) (lf 4362477609)) (node (lf 64327403610133) (lf 936836692819181580) (lf 64327403610133) (lf 64327403610133)) (lf 3293449)) (node (node (lf 88520954929289) (lf 810727106085814288) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544570687510) (lf 950340894765252622) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 942147) (lf 828753601639153702) (lf 942147) (lf 942147)) (lf 3277107)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 10671579283) (lf 774702701744455704) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 950360686377500692) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 127554087092272) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912548903) (lf 927833887449874460) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115941660810297348) (lf 950363986925699122) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 8781478932684030279718) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 107212987432990) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964965) (lf 927828393113272350) (lf 59926403964965) (lf 59926403964965)) (node (lf 114362766885004) (lf 7674584199774221926408) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023609) (lf 1071971073140834384) (lf 2023609) (lf 2023609))) (node (node (lf 46730922074117) (lf 684626310076760080) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339638579237) (lf 954865383906115642) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 7674701295563557027852) (lf 2023635) (lf 2023635)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399830) (lf 711652312464211992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001394393259) (lf 116011228725310) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547845) (lf 114361827065936) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111941) (lf 878296495001272336) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999399) (lf 954862082686615580) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 1098994319904112696) (lf 13893181639) (lf 13893181639)) (node (lf 16040911055) (lf 103366441500720) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892837519) (lf 107213926957100) (lf 13892837519) (lf 13892837519)) (node (lf 130304812884109) (lf 92367298756648) (lf 130304812884109) (lf 130304812884109)) (node (lf 936862535504150670) (lf 1044909887320358920) (lf 936862535504150670) (lf 936862535504150670)) (lf 138004951548090)) (node (node (lf 954862087250813074) (lf 900799095143366672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460787) (lf 954876379022393422) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007691) (lf 765699907515662356) (lf 1007691) (lf 1007691)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 10805829785) (lf 7822230218754297856024) (lf 10805829785) (lf 10805829785)) (node (lf 12685099180) (lf 950352991003951142) (lf 12685099180) (lf 12685099180)) (node (lf 16040911047) (lf 8781397866791225835556) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 900827138058944536) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335497) (lf 109959484866588) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754491495030974873608) (lf 1062965524495695952) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990771) (lf 1044949469739221040) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090457605734408) (lf 107214866972730) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040583311) (lf 954857684640202796) (lf 16040583311) (lf 16040583311)) (node (lf 14027399313) (lf 8560226073697495678984) (lf 14027399313) (lf 14027399313)) (lf 3227907)) (node (node (lf 10671546503) (lf 756683906530738192) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 950360685572194312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778271) (lf 936852086518841364) (lf 778271) (lf 778271)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 954846692342661144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 950363986388828202) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638012073) (lf 9002839860469435924516) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887580933094851559428) (lf 102265520603164) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994736873683535806474) (lf 774706005782396958) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181295691) (lf 846754804398145544) (lf 7181295691) (lf 7181295691)) (node (lf 13724904574675183108148) (lf 1098981675520393272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 13087244352) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 98964368523316) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 846766899294666764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3244301)) (node (node (lf 101715631349897) (lf 837748703850086416) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 950352989393338382) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1062940782262845478) (lf 1990885) (lf 1990885)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 12550627467) (lf 900803493189877784) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 936830091924209684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 828760198708920370) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209030) (lf 3473791) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15503532199) (lf 810742494416699420) (lf 15503532199) (lf 15503532199)) (node (lf 13490495621) (lf 1062965522482430002) (lf 13490495621) (lf 13490495621)) (node (lf 8389501029) (lf 1062952877293404198) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956875) (lf 89620801880094) (lf 9731956875) (lf 9731956875)) (node (lf 59926672416781) (lf 6862963506918730334248) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 6789149491433807593480) (lf 1695823) (lf 1695823)) (node (lf 16443580601) (lf 1071986466303623276) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 6641512492847125954576) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 954873077803057216) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 936836692953399310) (lf 2023575) (lf 2023575)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 88521357615255) (lf 7379454317788934766616) (lf 88521357615255) (lf 88521357615255)) (node (lf 102816351084699) (lf 950350791846445092) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 134153036365940) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 107212047908880) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128485) (lf 900822184887795740) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 116012436914256) (lf 13893165191) (lf 13893165191)) (node (lf 7449976881) (lf 1062950674377408560) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175854093) (lf 107214463828020) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062952877763674252) (lf 900812292907139112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 7674674271766769500168) (lf 1712209) (lf 1712209)) (lf 1711436586065756252)) (node (node (lf 1237015) (lf 79173293146128) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 116009617580070) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 738671705970737172) (lf 1728715) (lf 1728715)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 7822257240352062128152) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 116011094556710) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870068535266164902) (lf 801730896981262372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 83571339714584) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 116556554731548) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 1099005866588143720) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 1062977062656868400) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417992841) (lf 107214866989114) (lf 88520417992841) (lf 88520417992841)) (node (lf 130854635782286) (lf 900814491796176940) (lf 130854635782286) (lf 130854635782286)) (node (lf 696403) (lf 720654015100207116) (lf 696403) (lf 696403)) (lf 3326211)) (node (node (lf 31337759285257) (lf 6862963493724590800912) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825623079) (lf 950373879711924232) (lf 3825623079) (lf 3825623079)) (node (lf 876645) (lf 747687708834709540) (lf 876645) (lf 876645)) (lf 3457325))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 810734797835190300) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 1062965521945559082) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315742795) (lf 1044938478649671716) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 4496818204) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 810734802801426462) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 747685508200841224) (lf 1925323) (lf 1925323)) (node (lf 16443547861) (lf 8707908139066776682552) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 109959619084355) (lf 12013707411) (lf 12013707411)) (node (lf 7718002739) (lf 927840487606960180) (lf 7718002739) (lf 7718002739)) (node (lf 117112082825364) (lf 8707628891700623392780) (lf 117112082825364) (lf 117112082825364)) (lf 3293455)) (node (node (lf 828750302635278472) (lf 954842291477413904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 950363984509779982) (lf 4362543145) (lf 4362543145)) (node (lf 1990887) (lf 828755800662409258) (lf 1990887) (lf 1990887)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 83571339657240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 1098994317488193556) (lf 105016045559987) (lf 105016045559987)) (node (lf 6778560549) (lf 855785095008075832) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 734170311808974864) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 927836086473162780) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 855785089840693304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307833233580) (lf 1062942977795948586) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671497359) (lf 86869874860062) (lf 10671497359) (lf 10671497359)) (node (lf 103915460059301) (lf 774711503340535848) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 8781397851398063046664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523849851) (lf 8560226103384309628990) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108257235091) (lf 684626316519211024) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 113258019799104) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 855761998687109134) (lf 5973286937) (lf 5973286937)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 105014166282383) (lf 6641602569237720039448) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 116011094540324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1071984265401319528) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 89619862372368) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339370061833) (lf 102263037575196) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 134154580099188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726417) (lf 114361826410544) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398543) (lf 107214464335924) (lf 44533509398543) (lf 44533509398543)) (node (lf 11476983951) (lf 6862999537914772619308) (lf 11476983951) (lf 11476983951)) (node (lf 5436416017) (lf 882808890184990728) (lf 5436416017) (lf 5436416017)) (lf 14093884496544902398014)) (node (node (lf 204823) (lf 6862900443329807499280) (lf 204823) (lf 204823)) (node (lf 134702591025317) (lf 950337595827666952) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 103364025516052) (lf 1663131) (lf 1663131)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 927825091357048856) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 1044951123167608870) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047028777) (lf 936838887815643172) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476885643) (lf 92369915805724) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279962468516) (lf 756691603112132638) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 5239505895649074839560) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 8560118010396182773810) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 113260637044800) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605713) (lf 954857687458938924) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 7674485122781442850828) (lf 1990867) (lf 1990867)) (lf 3178761)) (node (node (lf 10330573028832560988168) (lf 774698309066784784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228325399) (lf 1098994316682887176) (lf 4228325399) (lf 4228325399)) (node (lf 942183) (lf 103365100175396) (lf 942183) (lf 942183)) (lf 3309873))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517413499013) (lf 927828389891653660) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 116010825220144) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 828753594659766310) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940485) (lf 113262784528412) (lf 9731940485) (lf 9731940485)) (node (lf 12550758539) (lf 900806791725056030) (lf 12550758539) (lf 12550758539)) (node (lf 15906463941) (lf 103364831543304) (lf 15906463941) (lf 15906463941)) (node (lf 1103514964915290292) (lf 1062953978281427006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 116559172304980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602810945683) (lf 927843783054721082) (lf 133602810945683) (lf 133602810945683)) (node (lf 729159) (lf 1062926485121531916) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 1946378259) (lf 900799098767605776) (lf 1946378259) (lf 1946378259)) (node (lf 35737953542169) (lf 1062965520066510862) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 1062942981286101034) (lf 1925315) (lf 1925315)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p33539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c5eb8f6b07820edc67a8d371ede014c19482871f06189c6a68d4f0ad60b042bd8b1a9edf3dac1d58d31078233d43068d5506e633a401e8f6f1f0635347d9c47d1f4f186c2b58fa389223e863688f7790221d4e3a988750ddd3dbe7b583c119ea0eac698816f0c1a3554368825d076e34dc1b9831f0656348c6a8867901920bbc3e787510fca0de47d183d71a92346c1a58f2e9ed734b47b586270c5a3dba7bac25f00a60ca41414f6b8c1a35547d68d4d0c3611f412f828505120c7c194832b0066015c6918ce91aa233d412d80c90cf215ac17784910f9621f4405485790fe1f6a306c63104be18347d043739ed60dcc6aa860d9f6218321b9c38d06e6097c7bb828900ae33d40298ce900663dac1828fad1a9a11f47da861b1a820c7c1958d2310ae03241778f931ee93dde3168f769edf3dbc6a74f6b86e60e3412f82850c5a3e9a1b9cfcf1a623ecc7da8373081e0e3412f8f6a9f6734b47dd8fb29fa70cac7b74fd19f6235427ddcfcf1a623ed41b9840f071a3f446aa839f1f7633d27e8cfcf1a623ed41b9840f071a097c36b83849f9f3ed41b883729f9b354c7e4c34f19e53f1e43e87be9f6b096c6918fb704ba34c412d8fb51a450dce1c68d2d04be0dcc7e38305050a0a0c31680531aa20c5c6744fc7871a0dcc12f8fc70c5a3ec41424fc7871a0dcc7d68d4d08fa097c6a8860d1aaa185442b8fa71f6e348c7bb82890066014c02b8ce919ea03247ba8f9305e13dde6a88f771a593f0667483291a813eb612f805b0c660a227d3cd51071a34b412f82851eef189c7d648579aa20e3412f86791a463edc7c1828300a61452306cd511a5a1b043898d4e86e7215c69883731a6e3f046a0832b1aa234b43608d4f059a0f5c68d43739eee3edc7bb8fa705ae353c1648d1b0c7e215c698829d1a463ebc1b987cd0e9a1f04149800b1f8e35443068fc29f8f3ec47bbcfa705ae353c1648d1b10ae34c41c6825f1f8e005c00c803300a6016c02b8ce91a9a33d423e86111a823f247bb8d229f933f2428a4fc79f4e0b5c6a782c91a3618fc42b8d31071a097c14585ed0c1618b431986311aa235346aa847d0da235047e18d231f8a03547e34fcb8ea21f0a7e2c25f051618cc31685149f873dc433c87d510b717a43ac885a9f4f0e34696825f060a3f0c7d38d229f870c141648d1b10ae34c41c6825f1f863f2c14585ed06063f146a04fcb871a3f0c18282c91a36215c6988d2d04be014c67483171aa235047e4c6851f8f0c0c7e2c42107c635227e1c3051a5a097c00b80d5051633a431683171aa13f061c6825f07220e4c67a8d5500ae18c41454fbf86163ee67be8d229ee319e417648579ee233d412f838d00ae215c14585ef1e59215e7b88cf502ee015c14e838d04be3edc6918fb91f7e34dc16482d71a36353c7d7863f1e5a1f343e786030d9e1b5c395874d0ea235543e088570c1e0a4c7b4800b00be33cc2f480310cf619e410b8d531aa20cac1a784409f7f3ee46968d410656107c6a88d490d82353c16683dd1a353ef634086830b853ebe1828faf1a593ee67b88cf502ee0e347dc4fbb82ee3ee612f83829ee33dc46918fb51f6f0c7c6a04fb5871a097c7da85ed0bde35042138389004e0c0a7dac38d04be0a2c00b80191efa0e242fe83029f57014c67480171a5a097c18b8d411aa23e5e2138f969ee30e34696825f1f563dc47d3c309061633a46a880530c5a0a2a7b8c38d1f563e9c6aa839f1a6e0b5c6a78d2d1ee20e347d38d550c1e097c14580190066014c02d8ce91a9a11f47bb4fab9a5a3eac7d9cd3705ae353c7b78fb1865635027d7cfa905da33a433c832d1aa13eae696839f1a8235541958d511f560b347d6c6c11a9d3eae1f7871305c53ea6064830905d53e9e12f86d70c620a2c00c83869f4b1f0443f87cc9f4710447cacf951a613e8614283c31a813e7e1ee8d488fcf1d4c3f34f9d9eda35023b5cf930ed53db612f83ab1ed93e6e2b1856b1a9a3e66241805b0c66127a7cbc68506053e561d58d409f2721f43e54f918f8221fc3f14f8f80be0a6a7c6c3d71a613e2e27c85108ee3213c3b84f898ede203e43c880e9f0f1b5c1c44f85876e35027c1c25f00b618cc1434f818ad629127bfc8790f6d1a3e30c804304e5038634780e106053df62138d409ef73dc41454f798d76354a7bbc0c91eea1d243e582eb06e2103c1c18d309eeb1dac40580f3032e12427b9c75110ae17a27b8c62d1edf1b046a84f6d883e3dae1c18385003217bc1454f6984b601941494f6791221e9a7b2c58b0f5621ec4204f6380c618fc1494f6181b2037606e85c2903f21b440f4f5f8ab616627aec2ab053e34427adc54309ea14ba77bc4d30b313ade75b86c50d863bda75bceb50d7e3ada7acc6890d613d5e396872b0c113d5679c824b1ea7084401846898d121a1c2e14f51910a20d27a7c21101c520c641b887b0f3d1d6e3ad88309e9b11a45c44f47895e13d47a34f4b895e14ca7a4c4af1e8f151c2974f4588d229527a1cd151a4a0abc6974f418f4e22443c74f3f8e7e3cf63d7885111313cee1018416887b10b4181842f0b8510b621680df060510ee21e85c108753ce60e6820f04953cce2e781fd1e653cde10982449e6b0fc422a837107cd3cce22d8f31838608ba797cd531aa21adc69640d781a6035c2e14f2d82ee0e1a795c25704dd) (ReplayFast.packedGroup 6 0xbbc42e85e5002611541b6810b15e1003e33d8639001d2cfe3b68341167d3e5e58d83828edb34b4132800b1a1e095c5eb876d10fa1ecc6a083a51f223e341378047008600fc6a68cf519d205dc7ca86dd0a02170c21483829f2b09947964f8d8016343c30e8f8d1aa93e46132800b1a1e0c141898307062a33a46918d5101aa3e5a7c6c00b1a1e3dee3098f798e2e353a7b6c00b1a1e00cc02380431a9a33d42b9817703653bde0058d0f008e00fc6a6850b19d11db63b68b1b874a3502573cd5305d3190c33d82e893ab031409b80ec90ef1f2c3df82ed05d6177400382928edb1f2c69688770eda002c68789d5060e3ee24eac40f0016343c12b82ed1f7121de0058d0f0f961efc68d8d2d04ae177414980070eda103c7dc885d84ae0c1c175476d889a35023accd370ea31c646a747498db61662306cef70ce1182e03c829a8017002c6a04373869a33ca005c60b06e6002c166875086e7002c3068d2304be0dcc33c867b1aa2354c31687490516014c1a68fe08e93002c3068d2306e619ec6a9860b059234dc6a083ab1a620f5458d443d8eb221da1b9cd410c16002c1668d4f06e618e46a98d2d04be10f41a68fe100a63dea21ec60b00160b346a783ab1a620dcc31c8d531636182c00582c91f550dce6a0837307561d2469843738c16002c1648d371a5a1db46a4846d087a0dcc5a0476d8016182c1668d4f1a5a0d2c7bc47498c16002c1668d4f0c1a348c12d843d07820f0c67a8d550da2183c3b687490f96214c007c2ef001e17a23b6c60b00160b346a7860f053a0dcc42e88730cc21bbc25e8f9a8e9b19fc34f4449842e0854018400b9a8210f40058449074e0dcc3b6874d16811db6305800b05ae1d466a78fd31a591d362248f6d001611241d3860d087a0dcc6968d4906a2116c573811f06d62752224cd311a36182c14e860d1a46002c16b8d4f0c7e11243e6874d0f820f8c6a48f6919e634b41a78f788893346c305800b05ae353c31f860d1a4610f414e83730ea21db42078d41076e11223b6c25b05da0bac2f18007001a0a4c7c883788017346c69b800b1f191d463068d231f823f42005cd371a363e7c0058f9c85d3096c3df87cb0526001c177400b80163ec4797400b8c1a348c12d800b1f5e1d441748fde8ea31834691825b00163f0a148c87f0ed9002e305800b0c1a346c691829d0f9a1d343e08f691f91002e69b860d1a36348c12d85dd0bc2190c6a98f9507ae0a441ee8d311a923f7c3e687cf0e9a1d443e0874f1a820ca40058ce902da05dc0648013007a33d27efc60d1a46096c21e8fde9f8303247e04f959a36190c6a9860b1a6e3e54029827b1fc20d3c7cf4f9584be182c171862705163e5468d4fdf85de032c7e44fd18c1a348c12d8fc3887a0bbc33c8fd09f6f1f3c7e58f6880170cac6a8860b04ea183468d8d23087a0a7412f8383070e103c20f86cf0dae35246aa8615001618fc6a782d71fb9002e12d829300163f0a3f1c747002518367ef8d490c1a3edc3f18f959a6e0f5c7ca4fd9826e0db27dbcfb704be3f64313828b00a63f841a18fdf1a913f86674843d06e634b46798167026e27527efc60b1fb20b3468d87e31fbb0f7469b4fd98fc6182c6968d4f05c63f3e1a08f789f8b085421f4f8587ba01946a48fcf05251f8e7db8fd90d163e143f1840f04be0c0c00b80d51f891d2e3a580129fb33f6430547e38c161f8c7ecc2d7167f353c7bc8d2c8fc71f8c69883a7087a0dcc1a38fd91efa2cfa7edc62d0d3d3f6667983731a5a0c841798ce902ce04dc4f147e38fc63f6c30582c91a360f8c6a48fb71fb13f6e30582c91a3609641b983bf077a355467a86d102de0de27ecc43d06e62cfc2108d408fc7182c14e82c91a360b5c6a7863f0fc61d343e08fbf84b20a4c1f180651a920d0c679443d8c1634b412f8305087a17b43168d51062e0c2c6748d231a8203541818fbf084234c46a48fd91a6e0b247eb4fd99a5a10f43168d510616348c2f6830504be0c5c67480d506063efc7ec8d30887b10f46a04fcf8c863f3a21ec3051a5a097c7d18cf5087a00cc01e8045051633a46a6850b1aa20c2c69183ab1a620edc69b8fd987aa0f5c6a4860d867a346a21ec3051f4633d4696825f0c1a354418b830b19d2348c029828b075634c41e18d5501aa097c5eb8fd90ad610f27eccd510c2a03541b9825f17ae3e847d9843d9a9a140421e868b1e5d18361828fa319ea0dcc12f860d19d2014c14583c3075635546988fd90a16353430d8fa11f653f662b5850b1a993ece23e861b0ad61242306c3051f4633d43068fb31aa93f5e1f18d1a9f670f0c2284fab87aa34da7d1c25f00ae0f04145460d860a34b41848d2304be1a14216837317ae183414583ab1a623ecc6a68fa31f4f13fc2e14fa3885e113a306cd2d0612348c182837304be005c02d8fab06063534698840f08fa186c2b5825d0da205bc1bc87e10e92202c248460b86e634b412f860d060a3e0c6a6847d0c160a1c142803300a6015c6748cf50612348c6a08fab078634c47d38d548c1718341828f831a9a11f41b98d2d0c1618b43188d511aaa0c5c6748d411eea0f041d58cf51a6215ac0228fa28c1b18346a04fd590fa1f823aec75d0f313f3e1a28d529f7716f42884fb58e1a16627b7c6470ce13dae408887590c621d258dc34b1a9118363068d551a5a)) (q (ReplayFast.packedGroup 6 0x1cda225c1fd1e6610be11087a7085b22443cd42ed83923cda137c04704dd0ba6249857684db19543298598801f098432a860a801b002c6878bd71a5a00341828307062a0c4c6918d5119d2350413186851f7210b42178372801b0ba469680031a62002c68782570e8e04cc3a8844b1a3609b46a782b70c26003c3d9887d0f961f8442982ed06f20044006816f10ba33d46918341067e354c6798639026e17a4674867501aa01446a88d41064a0412176c7511a5a002c687826d1a9e0adc00787b310fa1f2c2258d1b05d2095c2f182ed1f9e348a3cbc2f70c111d66428879684db09b46a480031a621c647d547518016343c0018d31071e1f3469b47478eb209b46a48d2d0ea211b469b80031a62002c68787150e3235546a783970e8e21e43db474785d234b40058d0f0f9e1aec6a98341069a348c3a38cf28f7f3f543d947518f7e34dc0018d310016343c3a888790f6e1f361cb87151aa91d463df8d371a5a002c68787dd0ea20db23dbcd2d0016343c3db800f0ea30adc3a847bf9a5a000c698800b1a1e0e3c159836d10ae003a174c00b1a1e34b41748d2d04da35240018d310822348c3ac833f19e61efc67481370016343c01f831302ce350412b87cd04de003c30c8613071e35446a78d37064a0b444e447cd9a5a09b46a480031a6210446918759067e33cc3df8ce9026e03140058d0f007e0c4c3e1c7b710f21dbc07847bf84da35240018d310822348c3ac834104c6103c7e0475984da35240018fd71a61112e1368d4900060f8c698426d84da002c6878d2d05d30acc15b875884db000c698800b1a1e095c1368d1b067a0d2c1a48d2d1a46354c67983070f9a1f3c43c87b7001e0e5c1c78d551a6e3dec0058d0f04ae09bc77b8f2e84db000c698800b1a1e09b469182e91aa20c3c3df8397071e355469b83710016343c187861904ae3dc443b87cf10fa21e43d987c304de0004149863f1ef10ba61368d230016343c1748d4108961094211840f04da348c0058d0f04ae21dc43e87b31f623bdc137444b88961efc1c6844c8f7f09b4691800b1a1e003c2ea87b319e621f41a78ae6889709b4691800b1a1e0ba61838d2c84db000c698800b1a1e098c1a28d2d1aa6190c7df87bf10fa1ecc1368313062a33a46a08d5108423ee2136c00f071a35042108f2f064a112a007c00b1a1e095c135826d008e00fc30c8d4d19d2142c6a840038016343c12b800f1a6e34b41598f6d1f2e204c7cd87b310fa1efc0018d1b1f1a35241748d2306863e1467942e99f1a35240018d1b1eda3e5c4098f9b0f6621f40078d370016343c69682b305d217547e64f8d8006346c0078fdc8007000c6a48f6d1f2e204c7cd87b310fa1f2c0058d0f04ae0cf41a583491f1a348a001cf6d1f2e204c7cd87b510fe1f6c3d9887d0f96003c69b800b1a1e34b4159825708da0db40018ce9026e33cc1a6833f1aa6348c33d8fae8007000c409cd2d1f223502001cd2d1eda003c69b846d1f2e002c68782b304ae3e6c3d987b50f7621f443f884f0f961f6c409836d1f92348c7e88cf3069a354c797867b0d760bbc6a08d4f00060cbc31087131aaa3e7c2858fc319e93f460998f6d1f2e3e6c3dd884f10261ecc43e87cb04ca002c687825717ae032c6a082ef0cf23544197850b1a9a3f44082802701ae1b741c54fd18016343c0238f6d04ca0064028838319ea0ebc7d98d549f933db413283411f833cbc7dcc68501aa0c9c1814fa986da215e42b87b49edb3ee46a08d2d0016343c183840f04ae2f5c21584291eda3ea47cd4f6d9a5a002c6878307001e34dc159825717ae0e341ce8d551eda3ec41378fa98f6621f43e58fa91ee233a41b98d509f63002c6878bd71f813e6e6a0800f1a6e002c6878d2d05663e6c7d840df81be170a7e1cfb31a993f0630f86191a9a3e9c6a84fb18016343c12b826d04d618747b68d549f5f03241774f9f84ca05dc1d683891f3b17f434f4f9b8016343c12b83af075a355467a861d008609c27cbc00f1a6e002c687839b073a33d46aa8f7d84ca3df27c6cd5319e61f3633d8f2c8bab019412b87cd052617542ee826d16363cb23e6c2570f7e1f0443e887f0f661f3413685d71e593e1e03885989efb05dc1da8f869e5b032c1774b3f8cde1c6a248c47d09212c6e7c987b28edb213c40947499f8e1eca1b9c5030b85042e259803080f311f42b5848e801f34b40058d0f001e0a7c68d829d04ca0adc6a7864d053601dc03c802117ae1d2458d400f9a5a09940058d0f04ae1db4085840f1efa348c1838b3f1f360a6c6a082d1074a3e342158d4f1e5a180c36783811f2e1ecc43e87cb10a6217400780cb06e6354a7cbc00b1a1e095c5eb826f006600fc01880d719d13cb60058d0f060e099412b8f2d1f2e33d46a98043069a09bc67987b3019621f43e582ea9f37002c68785f70ca219346a98d4f0c263e5a59fcbd700f201dc3a48b3e9efb3df40854f9784ca002c6878257060e19ec17687cf10f21edc136826f071a010c7968cf4967f09940108b1b96360e1a3a3c0cb10b9042e1328747021600847cb474784ca17dc58d8384821734b43b682650016343c12b829b05a2353c3098b3f1a460c1c6a083a5070a0e0c36786d702da05f40bd81771aaa33d402183a104d61ecc3da887d10fe1d1c3e588530fb6003c6a9834b069a35241258cf30196) (ReplayFast.packedGroup 6 0x97c144449f8906127a36fc55f0dbd05fe2b0817e850f097c143428384be0a0a14dc261053515de2ad85768977121425d430384c60c0a687c00b1a1d34c60018d30871309941c4438b84ca0e2a1c3c265070d0e0e1328382870b09941c24fb984c63ee2070c26301c1424e0908f5aa123013c05f508f809e143a846c22d0b6214822a4c4af0a9213a2845c4f50a2133a602480b88af315bc3d7840b08a215e45a587150ae915e62ad87190e2a15e432f81eb1c61223e370871a903b0e7c1d08e668adf2d443d78b4f0ade33a45208b53103a1744447503380fa12242724ffd89b21662447c71f0b9a16741fd81bf0e0a3ff43c78891111e2c6439e8ae90d421aa48298b4ca02313b4072851099d32d44845881c906b1bac674481da0fe15ba3d3c7a7112240423cec5c91f8115be5a78b4b0b36155c5a885c90f5e2074520818d011e197c8469033110a1e7441a88490ade12242e88b530b9a1c7c84781fd15d209444ec80c106d214fc696508f8b6a087c27680e50a1d40ce40d879103b6161c0dd84d115d214fc819508d8f5e2d2c520808f1fea2764060836919f520765a8881d2117093c57481fd211541f6375907ca117093c574908994622d4a40ecb4f0f5e2d2c32f859b210a20745a9508795d241160fe8a30903b3fd42e989d90a860da40468b4d09461aa426886cb208a2072842c5370ba533a62ab85c919d1420e3138670a1031c7c2e4873699d31cdc0cb8ce8a0ff15342e9507d8b921f8283dc59509d141e67df81d8a0ef13d483ac5430a19220e44288830e6d41ce2e781bb045d41c62e3818d1f810a1612f8284a0df3fc40ef506d83023f4a835c65308e141a643d881ca0cf11bc832d02703bd418e44281810f3a3f02830d04f08dd1e663cc84cd1012208a3d2c8090f49417e0fe8f30a0bb22442e6888f0e7d1f9643c87e4a0b7224444790598e52173423187050e7d415e39484631ef5415607f8030a0a704bc7a550258aae15ba3c9d0250f2541460c688769fbf116c7ef8fe2a01b173c806504ba096383a827c7b71001413643286caa097023475a81ef1a5d41262e38ff8a08f128c268504590f621a2821c19704411f860cb87e08eab004c4278754a0830fdc23b503f8c42182281ec1bb03b940ee10b903989f2170a798c5cf08ce3cc281bc7b70ef5409643d90249073214441c478390121e0a3becff10ef920ae448882aa06b191c35841e1809204120ecc1e10b060762819c25113b140c612782eca05f3de4432502d86ce11e2815c5b30b460882814c1dd204f3fc440145758ab615d2174c55b05d121ae436886aa04b200c23c4e8383f6088272ecd291d060a8c72e502387ee11ca3f5c7eb11223f8a810c59d1ff93d0e74382c51e85407e0978b4c9ff3063411047478b9e1d1a679c55b1ff1195622b81bb08e61954679501d9a36200280dc5c903162b747a081dca033119479fc5cd1e7d35562e68d54a02f06040ed501583520684018501389ea170a808c79b0445403e3d1885111153cfe79f822ea01b08bc32a8476a017194c23a5009830208823f6c3e7082e1fb43fcc8850ff1401e44887ea907b224441e858aa00b16cc77b48079012201a801c897105f21b441750018116077a7ffc36b08f13ff60c681dc9463173c2338a309ff711542394ff9834e15e27f6c39f03b53fa62af85c29fcf19343384fe58116003258fc0d700612c6638f8ef695bb062c11048578116076a142c627050910b60fe871f08ca08842168856950f0884216888e94631c7c7f68f308f5f2c7c58c8add0f5e093c51883f91fcd1ebe58f8b190f5e2a1a58ec1211e8d2c5e448888f1e5d2b7658c8a871fd22c7c22e8b1d14620fe47f28e1f162e11a43a88adc963b2c645438b1f1ff21ebe56e8f330f5e214444c8ef70e3e2c727fccb19150e3fa458f81c903e6060458e871f0b923cbc44788910f363f041768b168f6320243d84ff79c3a38dc1ce8dde9feb15442e94ff387ce1fbe43d87ee9fe321ec3c94fef8e121c1c3044fed9e7a3bda7f5c88511061ce27f4cb1907de2c7c7f3cb1d0e3e35427f2c7291aa11d1e3a3822e9aa311746a88f2e8ca7194c4474fe38ffe11c27f0c4691e6d0bb623482ec8af7156c2bd4fdf91221e9c7994fdd894216627ebcee9073639d27e9c55b0af115d624985749fa3115423a4fcf8c421a7a7e6c55b0ae93f260bb83829f8706fc0ee4fc1840608827dfc2211e831edc3c8442f83fa06ec217822e81873d040ee40c1818200540614fb186d611d27d7c7a711223eae3ff84749f3f1bd437c86089f3706343f0c5570fc13e5e70e846d1c0d3e4639287369f1b0fd41f348578b9a1e9c44788569f0b17246a64f7b86e23cea43bc59d0aae21da3f9c8090fe53de6448888e9ee322444478ef69edb1c7c797c5cd0e0a117439f4ef78b9a1c14233873e9aab1cfc6a8c88f11221ffc2394d4f84121c942e781c306e2118420b87f9110a1ea41174d4d8e0a11745734d23895e13a268dc885110533ce2e78457041208ba674c887106e15c25ebc83910a2222c39b483790f620da573c5cd0e3e182c39f89c99106221444948778ae2077442ec835110a1e4242bc22f0b121cfa409c835110a1ea23f0c571106e21ec3cf82208fbb1b8439b47cb90a21eba3dbc8850f391d4622d8f330e8f11cc32ac7a70ca722443ff460b8e3e))) (q (q (ReplayFast.packedGroup 6 0x1bac0cb8dd2a27f431483f8b4b0ba6150c5a684a30b96166c2ab8b53227b070c58c8705104e225289dc6930912144a886d10d045944e625b812d1eb543162b6824f218915e62b6840d0af144de0e1822c8ff7105c3fd888ca26b13e4289513381a204127eec4af0a59132e7ee84caa263027c0e581f0a16b1edc68d90b4a223027c0e59110a25f1c1c36f512d8b7e1442895c10f046144a624f862b0a21449e1259125824604a4018485989462162891c6770ff9448614a807aa23f103488ec0b103f1446e121821102ea00c288cc52502761b2a88bc59503e9445638290b690f31aa443c51138cd61822888c40d03e9443e0e481f6a21b161c290510784f600c284ac4610412425285fc6a90a4a148c2c390898b6208b2520cf7910561c7c354873d0b0a1492430c06d05bd15b62b6886113b2290429f907f16953cb63db821e948315b45a8907f169644345a785d30a862d34251856d1482167c43089d901162a6c796910116a62ba438f908903b61e3c3c8882b1ef21edc883879d217d443652085570ada41fc5a5859f0ba6150c5a68b5309461aa438f9104a21712247e6510988ca41ca883c4a30d5214943a0810708a6091a882c5cd037e1c1441288990e79440e28f90030e7944060dd810f03b643fe7f8882ca137426c2b850fd8322426c2e281910dd615c287dc58703bd43e602780baa1ef439481050f580d202ea879c1bb10b3043c42c456d8ba215b2878c0bb21df00840d550ed912a06fc41350d78e3e435a875c71f0e79438e0e68598a17b3de440c501f80a20412802c5af0e793cc617f8440982f3d9c7bc8b45a00a3cc2431c4390b8515b643089d9148209542b68b4b011614fc0068a9b16a2290485e8b530e3e29045a5859f10c2276404581bf0e0a218c0ed8c170f1e012c7bc80bb20b21cfc0358069168a114c56ec213049521b602580ba90c717342cf81bf0e0a076c3c78f79107a128c80f8adc8adb2a6c5a8886110da290485e8b530ada2d3c871886305d215d408286fb21d3009c0d5456d8e3e17244368a410b3a20d45a084090b3a155c2e6866f037e1c142b6807d03b61e3c3c8883d1ea21284812848909c515b62ab866f0ada13a441990e7894220f286bcef721ae43963ae889aa1c702bc24c8f62a1c30124287482d8f5620b442c50df89423d6a863c467218e3bda86ec5870999436e34986c8a1b31b8483650d7837e0fd40ef50d5826a1482869c4f90a1d43462518520911f20fc42f456d9ec613a42448593111e15b2867c12f0a5d4336314871aa19718a434f50c989ee170a863c8990f9608ca862cae91f373e6c54d50c3824214c2860c1bb03fa08b285fc2131689152605a866f0a9142f60c68f2d169d42ee20482e48eb7147c363875b10dd42e60e68030a16f1c7c39f50b5a0561cda846c66f211a139a859c8870e6d42c632c871aa15f1a84856c4f50a5942ae2518524a15316c429050a7839a05fa852c7151fa5428e3aa88448007000c00583caa14306fc810509f8b923e4284ec40f089d426e42e81daa133016c319828aa12f1edc42750918cde13a4846c5930e3542260df8a40a10f1e6c1104f2d8302062c7968fd29f4321748124f9b83fa42245a84f8f8b6208827b1c66f09d53d7601b818301261d2c3b0486d90da1ebc520886113b202241b48cfb20fe0302436c86113b22a6c2b7886d0a6e14fc29e8b4b169a124c2ba84af0e26138a436c5d1153615bc3d78a4110c22764044800d018221b424982e909c6012c03780b890c315444304f2d8df62d0256ec4a10b0a128c39e8b4d0d4214ca448d0910a1d2216025804f0aed21fe037859890fb126c7e6486190c2174a43dc6930e7121e6382873c90db1c4c26f8fcc90c7124c2ba85150a1e18a427b869e90c32a6c5a88251210e2d4a42cc5cb21191f862e387e0885b1724216442f8b9e10ba42ac5c71f35214e1c98fa090a309847c7484f8b922b72137c61f04dd213612c8f2c9097185c248484985523d72421c2b11ec51a3e12b868e9013093c53d42318b9e08c21bcc25d06f10a4e12c829285df096c17742eb84b60baa178c25b05e1123623e848c891f11f4247427384ae09ca290c5cb0a4115c62ab85708adb155c2b6473f8b9a1cfa11ac5cf046908b62e7822c8467173c11947418b9a1d0239ec5cd0e791d162e687448a4f172c29345258b96149228fc5cb0a3d148e2e5852284e3095c138426b84ae09aa3fdc8090ff521064288840904b2144412478190a21e023d1c8510f45208642888208e9f21e43a7478990f21e223b1c8790ec520fe43f88428e9721fc3a5480d90fe20323dac87f0f691f5e43687d68eff21b43bf482790f6209a3e4c87b0f911fa643d87e89053221441447fd912220fa0b8c89102e11fde44887f68eaf1ff43ab48478ffa218240ac7fd102913ce42784f28eef213c3bb4767909e1d9a3fac8630fe91e2e431878a8bd321f42f447e390fa1f8a3b9c87d0ee517a642985e8908b21642f4484390aa17a22dac84d0b69210642585b4907f211c2da4829909216d22c5c8450b15209e420858a904b210c2c54817907e162a279c82709e51e1641284f28eaf20a427944ad902e12b20b8c78502e1004e3ab80128e9f1d3c00950198e52082480c5095838608be2e7822e8e8717343a14fc984ca3f227d9c0451f650a2e12f828a8513) (ReplayFast.packedGroup 6 0xf1c8be51b78d5246dc3a052559f5e08c28d5c5330a6212dc8d5525380de135425d5251a0fa16cc41a524f8426090a926c5970e352f5e3758bd6a0eb120c2439074a48f120c24385510a193c9639785c29e4707942cc4d079e463b3c35b8f249093341c92388491c9a0ad468e524b88ca1cfc924c589045d10ce21985c2a257119489552479a0e34bc73082a31d0d49160cb85c70895490e2238275079549062b9849ea47f111c17982810661444e332911290ab167442a523d8c8e1a1c304473b86c648f239ac7350b461cea91ec6990d9144de0879136a47719bc17252118f62226c3a04b4d8276484204dc09b169948e61328263088547be38291eea46f1a44304484384b2210a3dfc7bf06f1470e02991c2a46b189c0298286a4672c6c8f852318da20de23dec43d0f7948be1e1871aa45b1c4c1e7522b8c4e0b64914c04d050d486e169921aa42b187490a520785ee0bd414c9207053547f68fe8350a44f0bd4018522581f600c2911c4e10179461e8c38272853317e414c8030a443193414d521f80da01a41aa5201a40a4804583521d963609ca90dc64d243301b414d52178cf20bba90ac03f04e5484e09a921180c202423f0c7050fc1483e13282952396180c018520d8cca482e14b82dea413187436886eca30f461c0765207804a1822902c46708c62be2901c06323ed48062308b84a3ff032c17751fd8ca21ac28fdc67b05dd00461bc801110b50a4e0328292a3f319fc35851f78c860a4a8fac69b0c11211e032863f05251f1e42387c6a3e701a409851f1807e09aa8f7c1c308ce1fc41f651ed873639ea8f5c2b7057a3492077c041091a3e2407751e9807e3caa8f3c8150ed1479606482eea3c7094c7fa51e18dae0e1a8efc6230c8e1a2c37986089caf0e6c1c88e56a39f01ac0f291cea3bb137c312804f093d476e0ba80d9006147666bc8e5b06323b0a8ebc66b0e35475677a8eb30d823bca720ce411c261b0471f51bd82ba058c2874d1587160f42683cd15056e0aac1618d069a2b46f415e82a51a2946f68de8d08a3a73a9c73b83071d81474673b8d8906263b028e7c04b017d47361e991cb82ee0e2a8e4c015004206b28e3c2a50556396a8e2c04d238718b414351c19cea361c1898ebea37f1e443db821ca37b0ac4722422781ae469c082421d843a169411341258b2a07340e781250a5d04ae0958125824a00c28ddc05700b615da8dcc7ad105e1eac2e7810f0946209c2d485209e5b3cb43d451b78b5e147a8d7cfcd235e3f4a8dacf410f3946ce7e991b19f9a05dc8d7c0590355439623390e520bd46b62ca81cf0a5e46ae27d8030a35314cc29885950b7e092a8d3c05100aa15da123d19d0492091c0e78f52a34b045c08d8030a2e7014c8b943858bde0e128d1c5bd0a1946861098246a33f1654273411d896e0474297519d841e0734122519b8e0a0f9a8ccc56f0919429e10790a6a32f0bcc19b515581d245528cac20f0b8521de0c88876a3270bcc21d51918d521d0a8c7c6dd070d42e60e790b8a31b06342ce81fd0185415e82b87f911264162501c5cd0b96280a828c5c7037e41428c5c1fd20e540ce2509032a28f06448a351899082222a43bc5c510ed4406251910097af2f5c2b851879efe1dba8c0d1812312461c74d5189860e0c4c6ba5187861a35e28c0ce5b2302394a8c2c307062a3aa28c1c30f1d8546061848d6ea2ff05cc0e8517d80ae45ee318828a818706ec0619072a203022c8805179912a41628bbc64b0c9216628bac52f069e14b28b9c62d065a0a2a8a3c5c5228d45c61798440a2df0bcc198516d85f618223f9c7f311353fce3828ff3112945ae10185c9044533ae6ab8ceb0282364a8b4c3f52035459e7c982eea27f062c89f51659fe240820dacfbf03b506be0da8019035d458e0978f46a28f06fc3759146a2c31edc3ce515f802e02ea8aeca411102182a8adc1370d9545663fe879aa2af06342e38467085d4226844879aa2931d548a4515581ce123440a8012a2a7014c08240db81b600c28a8cf730f092a1e54390588a6b13d40978534a29f1f54177514d90b601fc009514b8e3e20d28a4c6a310893f6e3428fdaa28f0fd443b513f87ea0772885c4870b854426046814ca1cb3cf43a150c58dd63e42844cf6721292d4e32386230c111fc63f887ef0f962d1644a8b4496a3014c14540af814602bc018466d8cce19b43044b4d852a0b725a5c629168319fc3044ae9908a1db42464a9b821e422429149d9a1ca077a497c301088124b6087822c8af30824884456f902a1ef22b6cb510af215b42b78b411536172486285d30a862d347fa89d920fe2d2c0d2819f030214dc496892f16a61c7c89f8ae9039207dc8a288191102451c3ee910aa28f01f40e486a90946133c266865f0b021ebc39e809f112e00c441782110a4a041c12151458d521c7c7bc8a410e82041c2298248a27f17240fe810f1482421a2bcc57915353e6e0fe822e968315bc2bb8fd30c5e12747cd828b218a2a6c2288b411b66377c1cd85791c393e6e2b78b4f8df63f4a3f0c1c3203115be862907f169615b45a7859b16a244fc7cd8ae9039245142b78b410dd62a6c41a85b30fc115be2b6892d125e06740d18a9b006215bc04f840703ed45162b681c9218a450e1088123048544fe5a88b4f218a15b454d913f15d207242bc81f2a283)) (q (ReplayFast.packedGroup 6 0x3cf4839487787fe21da9c6c5c90f6e346c3ce90d91f214e2e3cd88810f3a436484f53798d0a1a0422052618aee1bfa1c4c3ab063e109c9bc8389004e49829c4c3bf252147a615b91e8a70f396473582ab1c8d47669c391d90626362a9c3c319062a35e26b7ce791ade47629c2c70507d515067a3810706d615029c1c17503554e062ad855f0dfd4dfe33780b724f9401629285230b0a40123a2c2330462161c2c485b10b66149c8018744a6fb07241278248a6f7006400a83870bee0a6a9bcc019002e109c18f83030bfa0e229bbc45d20163db29bac45b03864dce0fe8faea6e3201c7fd4ae78b022b9a9b7c45f07fe11ca9b6c18d085d453e1f8846e8eaf1d5c8a7536b8d522e1254dc82b1ece2a6a9b4c36522114d9e038917e8def1bdc43e528188b64a029b2c2512409481e1309206a23314f488c401184ba0042113c55b044d483e0bb920ea3bf098c8ef51b98a7646e28d6c1cd235945a60df9168a27b173489e48598a76216284dc59d21354bbe977850ea6c716143a253618d5e42b29afc3b30dae1bfa925c2091ef23d9c394924aa6bb117c35492488a83052c0728540a677070c99d535b87fa3aba9acc3f108e54d5e8ee804f093e18bc38d53558962138a691c66f1a45220e4418800a0bb41743ff52499ece3de43a087430b6649229a9c6a126594d4631886fea69f1c7c9a6c3f11aa135be18b8d6ea6971bac8d35349852e0b8a24dd17b09360a2a9a3c6e1234d4d16395872d22263d5c384871a9fdb1c7c39c4da19fda077a6afcd5f028236829a1c5610abe0e1a2f4c5e90dd946de3a18585236d4d0617f80e2a67f1e3c0ef533da2260b9299bc089266d4cee3828f3ea67346940b3533787f6077a854c82b1ece043c11982310b0e42a299ac1bb04654cce05b9332a64b101c9925333a33e07d2998c4f901c5442e2ae910aa65f1f4c177528784ca4a1a996c1210a8a14c627a85308f171e2c408532b8ac2157c1c553298e4a4c9e34c8738a64b02dc0fa528d80fa07d2886c82b1ece16cc2d7910c893b12742bb50bf821e42fa86dc5090a0614b2093c12725192a6e0878a9a8a8313d42a0931d0a221a8486d4a9b9536161c29253238d320d8c366532186d20234697531f811a134298ec4f50a823f727f4c6091eae3fa296bc40725ad2c7e2c881cb163d4c6e25a85989e6311247988030a6331aa45614571831a15c298bc01b005a06aa898d1310aee127401853158072186413853139aaa4c1e983847284df0164137531186c211d2987c633093d4c3624590a2a617115c22f8abea4b7067492d53098386116c119405d834a0172804d0091fa54c1e40087b720554c160fe8746a6071af4710530184fe0cc297fc2a924053efe2e39021031a3efa97ec26504c610ea97dc1810f394be6039829aa5ef18ac3148fcca5eb01440d652f385ea4052978cf4120794bbe315869ea5db09d4179844706654bae92e8330a5d317d434f52e78c021a7a0c8c5c503214b962a784930a1d3e1e03a8f86a5c713b428852e180d200c296fc475209e088a96ec7e115794b6e01c8270a4b7085492d52d98062497408b8164a25344a428752d78156068c0fc500d838640322f4c5e910e5126e24d857aa5ab13d42a28510a5a7184c13952d186ce2a42967c3790bb209ca895c20922554b360758222a3770d8423c51a78d321cd224cc4472325017624c8885234e46ec02e4faf9f5e08ba965c4930216027427252c98b8a3e4293fc72524fe1cda963c36b021e4952962c5430ba50c0627b83010d214b0e4358888a58309d40728330a57f12bc2a384e4a57b0a04199410b890a042a95dc779029936b66d685d11b314ae6401847697af152c08e419183222f5a95bc71f0e4a2e127f5c8010b663faa95ac7550f894ace1738330a563399c76e83951b8d1fee3fd8f90a55f09b414d4f258c0617fc2438f24a55b1df40a652ab877a4aa602b8288883b096c12e841ca54f015c94951cda39a0f2a952c68506054a8e12f826306614a8608d829506a94a7e13a8330a53b18b4144529b852a0b8294cc06901714a5e25984e8a52b04848d552938c5a0a2a061c46701853d2e0908f4aa52318c41444b458f562d12947c2f306a54a360968030a51718cc5a8528991023de458c486185ca218405d528784be0f22942c88503e14a0e0dd9018a503117422a8afca4ff407423a527d8a8e348a93dce2b0ba23bea93cce1f0ba23bc293bc36706d6264a93ac36706be1eba939d2671c0949c61b383610f5d49969328e1c9ee30d7c23c41dd88be1d1c2d98d54818706fc0ee80c30f1e16cc7b84ef59dea3892937d2691c6549b6703926b8ba23afa934c5d11e19499e2e88eb29deb174477a52658ba23ba2931cc8919a61aec66c5261860617b4145525f890a15742cc525d81ee03f4018525b86f649660e3817ea4af3af4763856b1b7d240e44987f9082d026648089030061025e04b8001013149061e983c90dae0e2a48bc917123200c28d0c469234148162a585d2a3ab17ec13082630c021ac41a94eb79d6e475243bc6eb10ed43f62ce90fca27f06fc89f50c78386431a14cc261053147b622e9204a3cb0c248f251eb857647aa8c1c39f23d91566183918282e315640b844f3890213ca3c2c4810f091d5e2408756895b11fc256426f8c5e490212bc25704dd212e020884aa2fb) (q (ReplayFast.packedGroup 6 0x185c24d84bd0f1a1a4c1828d691be635843b48b5080f3011403c478d8f1a0f040228dae902b28dc40a8df6946f50c46ec805b060a18cc14583b71bf12056a188dd9060a3e0c40a8de3059a50d240ad4311bb2016c182863305160f5c6fa83ab1bf11e361e083c31b5e380403c83c31c0215ac1d583b71bea214c6fb449ba86e33e4a188dd90d260c146b48df31ac2014c6fc849b27523e0c1418dfd1bf60f041db84c7058636bc6fb81f903ae28da24dc305286237646f98df909363e8c3b4c6272875126e18294311bb21a4c6b48d6100a637e46ff8e010c2a50dc67c8daf006e1da46fd930f0ac6126c1c683ab076e37d46fb816f0da2075c0cc843d887a1e323b4c037053a0c14a188dd90d2635a46b080531be637e46ff8e010c2a15aca1c88150ed250f46fb81d710a636446fa84c7075637f4a1fc62716a150f616b943b8d8237f2a1cc305286237643498d691ac2014c6fc8dff1f663802a1bd4311bb20c1491594359bfa1b046f9543382a244ca0cdcfb3008a15ac0cd5431862a0c3c6f9523182de48c26c8c095012e018409991331b2150be182863116a235a46b0480d901a123296dc56b10a6212a3dec7bd25b51f1e3e3866090873f1c421478b9aca0c246fc419b8f16066a8bdc4bd017537fe1e1917a9ad335a418b83111be535a66ff83091c2135866b18d6906163582a16c0b1283541061b29040a85711cc4018ff11f85161e40190691fe2161c8005429a24a3d52a13c45f249140163d8889b0f5a20bc08786a92009509635087428adf187c247856f04ad453622f92491fc5021e043914ca31b116c1fc918ca84742e42cc542188be492c7d5541f84123ebaa0ec4a30a761492a0dc40d03ed314663f8c7d07ae3142a0cc6b70d823352a0bd02b0e7d50560c6902490c710dc431516f84ea45ba2b8c5c70ae142ce41b85b32165504e0c583ff282608743cf87b71fe220040ec814708f1504e0a28143282311e4813d02703b11e662cf86fb169e3f340c084890f31503e07387e310161242a06c1810439502e2a1850ea123102484854098cde13a23ccc79903b1501e2ad887d23b6404c7ad864f1ead45662e685c70aae080c838872922b1501620581f4a80702ac0fa4cf38df633caa00d1770ce14e0e1c583cea5cb041c0a44fb580d601bc7da52cb823e468295ccff12571153e0e381f280bb50042df854f05d24b9402e8175270603e49659014a80316fc2a7849701fe143a4f6c1c913d94aa631892a8a7ff02dc0fb53fd838e06749ea53fba3020cc42b653f9a24a0d0c8ce40df81c21a1406f8302a7ef3fc489f53f588ba11dc3ff8f791eda2bb47ef8aa2a7e718fc33c87be888b09941318444a7e3072412153d78dd64f5a9f7c35d06c6273a7c4cd63026a33ea079cf8901e54fb60e5887ea30f0c6430c91869ca30c4472852e98bd64ba226bc4d700de12ea96dc61d25b52c7e0e38b1ea7d706048c2c59f1f85394e3d2858a8ab3394c8c285591d35394e72d8e790616394a3d3d05f01d61e9a6e3c2110485207640e8dc69dbb3b741c9839d1cc93b7673383971db9207640e8eeea7d30fc43a850438b8e410a9f3c6091eae1bd41be912ea7cb0b44910524f8392093c92753278b924c9a959c6ff0e353cee101916b0832039495949f7933a27da481c72908c60dc44819058940f1c9479d4a059ef23db2293c5850a4d270e84f818106de1b841e749b3881209d488982de933b2814503899d138641144d953e388be4f8623a8c170ffd4f7e38f93cea5f7432430451db8a8614c24f6c24f23b64df24ceca07140a1c7c97d89ed279e40c44ce53dd87fe062c989c70508ba4c4a97dd2fb14094f6e39493cea5f7115450391151136201c97d51dba3b6091297dc4551ff64eb41f7899d140e1f8488a89c31126072412787b703e64bec4d953d985ce0cd21fec3fd20591fee39287faa7af1c941b887faa7ab102c0f953d388d210fa9e8c1cb014207da9e7c3f91aa14f363299058a7971d543e953c988be49247d5500d87e240327dbc0fb020600c2574c47d15d13e5e7cb8e2a8f7f3edc42645d78bae178c3df8272a46f15742af85b70b7248da71bcdb31c6e0e7c70e4f6b8c363daa9e3c625093d47fe33c91fea78b130c2464f6b8ad601e47b586f09eef15ac7bb8078a78738ac2088df8a59f1f3c7bf87e5259d4dee9bd8288a78319349df443d887a1bba9dfc00f053601dc2cc468f87421a3a9dec0cb21454eee187868ea773377c703829f1bd13b967728db91cf60e647324ee59dca37141cb8dd29dcb0e841ca8ee4a76f04e46b146d38da61b6c1e853b582de06629d9c61d0742010c13853b1802e0bd414353af8c2609c2790cf210ba238e29d6c3f91ff53f0e1fc8fc2a757070c11950018b3e4002869c20f04850176059849305d2153c02e84e5033e042c07c90d2a7530ca491a53a783321e2c24843b5876a3e529d2c17504314e8e35493908fbb1f747e953a18c22131c04b91e709194e7e94e83370505476e0fb81f300d2012c8ed539d809a189c144539b8ac2156c0d95285834a4a1211ac2090386118411a52a9878e4aa29ccc6111086123440687c0a3b340547e94d6fa3b235ba2c3c5830b0e13429cbc68d06054e567728e7b071e3bba9c9c3d71dc5417638f845f03fa3ebc23a858920b94e464158f7920094e3e22f871f0e82) (ReplayFast.packedGroup 6 0xe2c0e4925f1c2626344858725040617242b281810f3a146c1ec8e388acb2634241857703e6262420590f1127d146e3db87a51002223423a86b70e710f664c685c904061c9438085cb090630cc70d8e3b0e161c3c7e68e4303e6389c4c4818107b20f5c2b2879d1be21e6c1a487fd107a146c6cc4e13849e103c01786030716072492f84830aba009482c86a91126386c68d870b0e1e1c347e6910f1c4e38fc1eb8df1255e384c058836b0d8227dc45d85c51fd928de20785ff0c061cbc51b50f18b8a4f5a84ec45920fb1ca43548740a0bb0fe432a497992f24f6c4c6497d87fe17a24bcc9790e4a25ee0e988ff279e26224bcc7251ac64f3c48549638d5236d24a4c6ef22ce21ca47fc483003a00bc2bb8fcd0df606aa468c97d12f623fc46893df12c506462ce819092731bec7e64911831a3f0a47fc8ff127224444be896320be1ec444d8f6d12f524e60e4925f090624e44bc870b1f9924e64be896308ba093c0e4897b24be1c0485b88931a361edc2e2905d0dd624e420588ff03e606048188fc1129141764be908111fd414e109910aa0170b649ce4fe38b3641f27d5c6290c1100063b8877701e200040894fa39f7a3f3a7cac60f098e01e27c6c7e7213a48c27b5c63126bd1aae33c91e4894b128c25291508cef11f481244f38a7e224c68d85c52652225c435882f112a41a43fc87290b9a166c2ab8203140e427c20e88290e72106436886e7090219dc06782ef0f9e1f4c7b984f3094a1aac32d9119208d338609b8ce09ed30f0c9484f35834e07ca759c7b722d53a2e12c864310b50e161c282889cd334341548e489cbf0724a1647f388c61c143f990589c9709449654e15813e0674705c031224a371a702d00b20b1380e5078253134d38061b5845d1bfa3f8a6fdc18b282137d627484eb092e042a5b0c2a11d6917a62b894150c3617a25aec78f10ad2d5e2e88ec896871ca46f241dd837607723f9c7f315d915ee37d857a95db06fc1b88f8c9547201c7d847f183861fc49c24a4788ba305c1fc8fe293bf2d0c551856d15da277c1298a46969314f45a34b439fea2d0a576c1331685291e52383f915d92d0e2b689df16c20dac6fd8b491f552bb65ab8aed16863fc44018b5b1ffe277a5adc2511fe92d5e0dd8dfb26092d0e5a181d900fa2d7412889df011602245ab87af0cde49f45ad8dfb08e61ffc6fe8b6096bb2d0c8c289da968706040c5818d16862d3c5ae4b498ada277c7bc8dfd16b6305c5768df50ba22d226fac12f234237d25a4c24f148e38049ed8b489c030dac23483f908ee1ffc7bc8dfd16b604bc8d48705284937f67bc882b0d5214f48db4dfb96c211742b64df5a0b22d225aac5952811276e83f89da968f117c5214aeb86d63ffc23a83ef08a627b2521c6a9200a043c3a249db8ada2a745ab8df513b60dac5218b5920ba2bac0e485d30a862d543548dfd1fc22d1a6fad1e3148741fc521856d1fea276c6fd8aeb16b2174c29b85431bea2d526fdc56d20fe3fd44ed836b14862d642e98b570a6e150c5aa86a91bfa2d1c1fc8dfa9bfb1c7c22c8de49bf74684083845d27223f8a6fbc12f234128167f68a05110137d60dd810f08be40141194df38d521c143a14de5a0161d022a3c6a10a8e414a42bc59f10ad378e087853b094606ec87f90009bb7098412f82de9bb30fe482843b58dae0ed26ebcded0576375a6d8cdb11d663a2c14f8e689b6336c472f82a71c9536c615082b31d0936be7a081da9b23401c79a4d69809643c26b1c3f9037e41c47a090209ac306fc1fc92b9200133e674682b71cfd2a6e0df9336946f00ac0178219221520560fe907c9023043c54d92ba901b171c9b6478d83fa06ec80d476981164ab4800449b80ca3da408987770f890e4ea18849b0616376c1c9849b0616382c3c6876909360c4418583050c66016c7c1828b0756358c7028e030a0e383435f8e0f059a0f5c6f247c783ae00dc04a47698726126c188830b28620c147038ddb076e382c9458d628727126c188830b28620c143c683930ed2376c1db8d63287e383a3b4c49b061650c43b48dda8197096c06580610fc51da61c9849b0616383c3b4878d09360c4418586931ac20c143138fa30076185c0298b511bfe0e341d58e051b62385470181d70ad605bc9d347698726126c185876919f60c149158e0e8ed350c424d830b1bb51bb6207838a87271e34244849b06220c2ca1883050726131c26087690dda376c1db87c71eea0a0c0268ce08f8f0b5467d47699bb6015c8be83c11ac633ec706815f020a009c378cfcd03651bb624d830b1b62126c18594311bb6185c24d830b0d261bb4a178e150ad638141cf8fb3102221d434c86f08ddb1e3424d830b0786385424d830b1c0a1e341d5856b008a185c24d830b1c06177e429849087271e3424d8311061650c418283931bb6358c0298f751bfe0e341e08e150ed236c21c9c49b28620e4c01d829d0c2e0c441858ddb19f60b2c40a8de50c7e1f1c7b443938f1a126c188830b28620c1440685df0c7e376c6b18de500a60b241658dff1c0a33ec70a86ed071a0e7c1c98b511b62380c2f78f9490bf20f43bc480d8c2e28dc406885e946f0a7430b8660902b0c146ed8d631b260134a19478d89360c2c7034769808a1a647b546ed8c2e00ec246881110ea1a64376449b9bf250c46ec88151bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x15be0e98be118de313c13085bb0b6e15742ad856100da39542b78c71009e00c4071815721ea27dc26e814518e515be5f082b3062631bc627855b0ade1304639816313ee04dc71d4e559ba6302401f8e0f05660c4c13587bb0ee231bc627818d13aa38ee5f78a4f8d760d3463c46918d222f246378c4f2436319c63a8e451a3a28fe3608c768d2338ec6048e0f18de313c13083ef0abe15742ad859100fa0ae40eb81f5149e1a4463d93b30ad61eec63887671c8a19343128c671c9a182472a8be106261a6c51f4e5598ce099c63b8315066a28fa726c55b00aa4f1c28384bd1c8f31cc0a380969c8b0fbc519c58f0e351a467078e3b07de164403e81f51812075c15c8a33008631bc62782671a3a31dc98a87bb0ece1a445f78061012204ec633469180fa09842dc85b7069a1a442af855d267938ee707855b035e074c2b081b300962f2415c805918e2187c71d8be1007e09c43dd87670ee211441828c671c83050471ec091000e03c271dc051273531be63783d718d2157c2b0838b083e31b26e9c55b0ac2012c6e94e138b6e156c8944c6f87ba31ba707c38d071e4d0c6344de5809215742b080d125c1374e0f481ac9b6b156c2b092f49b5b304c0eb8bd29aef30440eb8bd09ae3302c0eb8bca86233b0c6bc83111d3535ae6b58313062e0c2472a4d6b9ad635c41838d769ad70c2c18a8d6a9a4b0c4c18b8c489a3b18a49c045298b1a14a42e1465388ee194c3a0481d903a460c6dc839d1ba510d633d92031f4a0bba219c4350865345e0bb81ac82970d8c0a54d05807e461a67cc03b2731095e01d93a0808f011c12b4c33806a484a5b0c5c91fd908d62cf82348adf011c2b74a438b3a505230bc617278926761cb920892f70c4c8f444918c3e12424b5c30b23fd258e1918fda87330e64918495b8cfe3f3a2b8c59d0ae101e630d8078929f0cb48e1492ba0ea0092490c47d22a9246629e90be91a3157479248cf8b8a4312248c0470921231e39e90032839231616f81ef05c1115e22b941e916f07f496648ab809244ca450ca53031a2aca44ec1d70129095e30f919904ad17fe30d8f7685630ac42ff8f4305820afc68e45ff8562345c73f82c31d190ac62ff82b105520aac69c42b18bfe34941588eb48bff0a9c15782ad1a5d0aee15d85ff270e0a9c1578e608577227467c82b305763a1a44ece471c8a0b0472645ff853e0a945b045f98b86164412245f19c8217c435b86bb1c7917c670886b31c1d15ee25e84ba88f709d420382dc846b14ec880414b81d6052a012c235004a234449086a90132246448788ab06d61c7c22e8de4813317fc2f8924721fe4582012c09912e6026411a88d10bfe00ac2fc80250d621aa423d8131116e043c29e8dac88f711ec8f1857a88f7120c24384850a6e14e42e9847b12b515ee3548e13119a23e42b1801d005e06340d68db488f746f427242338a7a290a04cc8d1013207f47998f670f621ffc44d82330b923db422581810af6237422d92c72046230c4958253223d08ce450898c8133241c485845b03863db444c87cb01322344119810f186502667b6889b100e22643e588951fe2116c0e188d108f60074017802b004a231444e88ff07f241cc04c82330fe211dc2d682070b3a043c088913d1f86077c25182a91eb915962e28564915314f480248a188be417c38287b11136464211ac8cf049e23fc4b18b5b046a23442ff85f90d62253c35488c7133a2284454845d0e0a0fe40df90f70e85231e354824f0a7a46a4463845d08d23c824a7c8ff1186242c4c488dd06d615ec2ce879387f21e4c7e148cf92c62d6c11a896b119e0dac4ab82ed11ba0fe40df90530e3a242c23c916512f5233e4b58235119e253c551c45d1eda2a8c44d48cf92d623442ff85f905da1ac400e802520fe02ec354836b0a7a120c71d8d052352233c22e84c71bfa41328d4c3f91c0125ae11a88b311760bb445093df1185258e5ad8235128e46a417688cd11a200742ff802f0bf223e447f896b035a06344b18972a35322dc468853d003a00bc12788cd11fe06b447c896b031a23442ff85f90ba225cc35886a91ba945968b288029a130b0415d8d08a2fb1c7c863516f83024a3289bc1fd226d258e3588962a2cf197c823493f888e45ba2bdc18b0af624fa8b0c483090e1544287515186d64dd288cc7010e7908c62328230a21706043708e429b6b36d42e88dd4a1ff040434f50f193921ce276ed04f1ffd397e22a92de9c8717243ce87a5111a3e4271fc9c91fd938e610690a29c3715dc8be8fcc9b331bec2ba4a37821e1ca429e8d988af7120c0c0818d0af626221eccedd272908d61ec88d1146e08d48f188b6846b08d4487824f12de07244b9846324be23e4241907f12b61c2c83e8fcd09e625aa11ac96f0e4a043c11a853d1b3225ca51bca3707b2243c46688ff11f225ac70d8b5b116d386e2ce81bf031a080c241896f0f3a21543cf86e11fe2408442b81db266e0fbc4ad807d211a2492709c8ff12d528de1148a369b331ec444d87ad105e1aa423293630a490f661ec8a369867478c454476b8e4a17248b5879d0e7200f406480f10ed6485a1ecc45507b125e68b088928acb1bac6a643d992f223441ec856516b622822b2c36b08ea1ffc6fe88dc87b323442ff85f90d620f62126c24d1cbd146e2cd882687b3093c207802f0c06) (ReplayFast.packedGroup 6 0xeac628405780a2031c00380c90c4e096c0498305050e015c2c881f50c36010423e838d0ab62f2c63f8c811816075c1d5856b147231f40b78853276a01e43c380850fc5024e02880c70c4e020c049828700ae16440fa855b18fe302c6b88f8081270cac640408381ca12242474051891203942db8513000e0c24063861b08fa032412f855b0b22010c028829d059a09d40418093030215ac0fa8a4507f215b2049c2cd053a001c18480c901260f0460e8bc1086a301a049c2cd053a001c18480c9197a19ec8fd87d501262f045e383b11d161b445e640938612032421a8c5681072f3c656843518a9014612f8043000e0c24063808304ae3274063825f0086001c041830904ae15bc5e881410082032465e91fb086a1f3c62b87630c9a214402884bd012515be15f8bd084af0f041958c0f17820afc3d740838612010423e80c90ab616440c0856b03ea095c1d5832b148a1ebc04184030ad9020e12d8bcf191632b4041816f279647ea12bc1810b2207d42ad8c9d17a235dc15f8a38818f001c12f922b060a031c12b80430ade03247d9880b1f2647ec65e456f84ae48ac06382d90082001c064825f00860c1430d847d0c4e096c6088cbd076219ec64682ef0da21f3c4078f73091a18dc2b4c4bd0ce1095e063922b060a001c12b8c9d18220ec4646921b09cf0f5c62b4257997615ac064884b101607567c99216818f48ac24480e50b6e1a42039c6271fcd001e2ad8007187231b403980c72456402c8ee832906560f0c1db83c1075631c45f08c7718f631ac6048c690c364b6a063c007187201cc0268c6d0b6e031c0ea8257076e0b5494e851284af001c61c8c6d1466157c2ad863107861bfa0f6c3b70e35075663a80c718e218440038c3900e6013463683291bfe31ec0ea83b707820eac6358c0918d215ac02285de83ab001c61c8073009a31b41948dff0b1e3dd416a871a818f001c61c8073009a31b431981d50652031c5a841d58ab6001c61c8f9900e61374319804d18da16dc288832b2132031e14383b707560b2c0f68c6a80e7001c61c8c6d03aa31ac1db85b700e60b5c7ba884280e7001c61c8c6d18ce31d45278c7504ae001c61c8c6d03aa31ac1db858d2132139c24780c7254e31ec0398c08891f16dc28940739792001c61c8c6d03aa31ac1db909918e2131c63382c30ab615ac7ca8b3310160b24039425798ce001c61c8c6d03aa31ac1db9173147d07565e48c6d000e30e42c883ef0c3230240fa81d70ad231d42b7825717c2014c194848f03aa37fc526839f18f5095e2b7856918ea001c61c8c6d18ce095c84c8a4f865628fa12bcc67179205042b48c75000e30e463686191812075c15f825718e115be2b48007187231b41f7858f245d15a65e48007187231b41f786191812075c2c881f518ce0afc12f85b70abe15742ad86270ad215bc166864d1472182452783c318f615ac6388f991f06136c34d8510949f31b40038c390b6e210e1428fad0d230cac28946198ab6158402b83c1036515be6378c4e8ad3001c61c862718da014c19493a905160b341d581ed83da313a262c1572531123e2c684e70a0e13a20f6c3d718d106c6026855b0ac20ef40f681b087b712f4060400798ce0f6c00340518c4219c2003c00718d631cc36280508087191c02143db8ba23092169c4c719f1031e1dd8d1c80e7210c62740518e3231d2003c00718d9010e2af855d0c422d02003cc2518ce0acc7078c6f189e001c028806d1ba601240ae8c09008601cc18a8c770a12142c6398c710c3e09c43dd876d091a12f426080bd05a631d2039c2b30ab6031c0398c7523ba011c638407380e61b1463940c798de313c036804902ba12f405e82d318ea390463884c118e601ce2848a3e80a3001c63382b31c1e2f24039805118ea031c0eac4c7099231c42838c72818f00e470782b304d61eec3b38c6f189e1aec07a8c79069a2fba039c039062a31dc285850918e231cc30f84c3233209c2028cbc900720acc7078c6f189e09842ae856104d61eec3b68767018e03d45f7807301a200c40288c0903aa075c72341d58aba1584130807301a200c40288c090c9a142463b86190a0e0d346389237091e188c2b58c7a81eb018409d8092818f2f2401c8e0f056609ac3dd876718de313c2ad84bd018e30246da805103a64f1c63884c318e6142463b86b718f20d345a68bee818f2f2401c8e0f056609ac3dd876718de313c13083ef0b2206040eb81f51c9a31c42618c73018e04ec5f7834d18f2142435b8c76818f130c63981610aba1584048899500c22fbc12a81032249001e63382b31c1e31bc627855b17c200fc189826b0f761ed43b887670fb615bc5278bc9028238ec25e800718e24f1c02c80c71811001e01f8e0f04d61eec3b387710f7221d4348861f000e031e0eb8e3c800f2ee42aa8c0901ea0f141d68c7b18d21b4437784bf098a15a40788007018e024411081d507b6394a71dc141012e0fe41b64a4f8c9a319c5f0831304ce156c16991dd0f5e31c419a86210ce212f4023456f97c200fc7078c6705660c4c13587bb0ece1dc463a856f1c76293c6388047098217446394a4f98de313c03682610b7616dc2ae8561009e00c452780e29c83013c2ad849f0c5628fa71dcc6717c20c4c01f8e41179115be63a8c670d220fbc2c7856f1792075c60483c50e35)) (q (ReplayFast.packedGroup 6 0x126e1a78be917fe2efc24d8bfd0ba21b145fd449b8ab60b6c8ee804317f215ac4934413853e024e0498c58843700fc184838d0ab6086c15b82b5053e317c5e38c550e2e47746328c5b0da218742b582730ea61ee210dc03f0826105418480c9071a15548f885d50f661eec3da8bb71f261dc43ed82ef13aa3f6433e821b093515be03c8011007e00142088413082a0c24064838d0aaa09842eb8ca1198e2eec65883bb1992187413987b30f761ed47c987710fb617644b589d505de331410d80430ade330a2ebc079002200141a5816f007e104c20a83090192096c1c68555177a32b465e83bb19ba187413987b30f761ed47c987710fb60d2460089d504360bbc2f287e300be4f9466a856f856e0c2433e8fd909374dc42da4079802200fc133800508220dbc18480c9071a157c2ae83ef012a0f3c3d987bb1f261dc48fd807904c2485c177867309360d2c61a8cd90c5218243268cd50d8a1744668449b84c2331c662865105e3157c2ae8b4a80f3032418491fb07ae318c62c8079026e024e1a78bec80f30c2406480f0802301e4008809307ae30da049c011180a00142088c410696312c01e8309019247ec3e98771082231041a482f080230014208856f0126175c03c856f0126001420885dd0bbe0c2406482e704b60394008805f00da0d2c6098bd31b5a00f40b782bf18661d7c7c9849b0fc5177e09b840f0612032460e803d0bbe0bbc3e9877101e1177e33c8cd90656113a2eec56f0126001420885dd069a0d2466345dd882230041a58bf68bb32fdc1a68cc6812701e41f7856f07ae097c2c78c6301261b842ec80c718c11766173855b0d861b0462e8c5f00a2316c26d8f988adf01e418480c9071a47ec3e8856f07ae301c0498c570bb21adc63045d986563e321bcc2810d42097c173858d0b1e195c1bc832b246d15be35085d905021774326856e8bbb097c173855f0aba182434d92368bb31774064830923f61f4c3e7867b07de0b9c3d78f8305820afc2ec922b17a22f541e1805717bd1766064825b183232e4665803d02de0f0c2ec8cd68bbb0b342b7ce4507860de635d8cb880f30c24064825b00f20de42b7867b23f61f3c3e985dd181e327401e816f078632bc2ef82cd0d76329a2efc5d919463e0c19586b7195517763b8830901920b9c12d80e5076e0efc1648c11197e00f40b785d919663e0c19b80f10a0a051465b45d98da211f430d87551ee618dc428456f800a10442b783b70baf32c41a58cbc8adf00142088ca1069632b224dc5e505dd0de603c8005082231041a58378891f1aec6234379989630f435d80858e32311a03cc005010a30dc61e8c3f180a0eec62680791896308435e85d1188901e60b7803d0822310418480c900f21f4c3b8834f05e32fac13dc13701e101e601e83090192096c90b91e5189217942ee82f10f8209ec62386210c8e0d3c5f5806505261f8c14e82a9101619c45e284bd09be01e4621427b8556211c13d42f1807a032412d874b00ca09ee1a78bea84e30aac6234085800a104420a840f010a0edc608816f076e315c01e830901920b9c13886a123f61f3c7e592ff01c630b402682d503de13141aa42719962097c17380e50abe157465e825705020cdc33f80430c1232e431b82ab019211ac1a7822917ea04dc24d4257997a32c418480c904b615b4235834f04522fd409b806508e6044c3ff87751ef21d3c3a08930810b097c18480c90b1e327462a8ca10786021490b91fb195632b4063c0430e35021606487d30eee30ac2358229047e2fcc09b80650225001618480c9000a031c12b8271181e32741e18085195d09c61db83bf1822021465f4257987a30fc60283bb05d631343e787e50731031e002830901920e34133803f04ae05bc0638c0e84af175c96782f0818f0c24064838d182230141dd803f183e187413980c70f65038e5e783b717a1004613085bb0b6e15742b08651069a0a6c0719106800b0c2406482e704b603941c685bb0b6e15742b08005018e1ecc04a8257007a05bc008839906f2179c2f183d707aa0bc43e7874f00be024c1308651069a0a6c071834b006209ec6204257800a0f5c1ea8c070696304a063cf9305d50016002830901920e3460e8cbd02de031c62580950f663e4c7ea82f10bc60de2063c30901920f0c66e8085873200463f387d105d500161f7830901920b9c072838d0b6e156c8fd87cf1f263dfc3ec8005002202146088095180a0f0c60f805107ae30546038f9923ba136c16682570a21025601f82b304d502163f28f7f0612032412d838d007a05bc1cc837907ae0f542ec85e704e61d3c02f8085053a4884049cc5718ca0f0c61b40859fb202145f58c3706923102008c309019247ec35d87cf0fca3dfc1c68011183232e466b803d02de0f0c1bc8c470bb20acc795401187321aec60c400581920c248fd87cf0fca3dfc3ea867b05ce0e340498c11000a3064160863923e230141e18c1f0c1e1b4400840058ec61f941f7836f071a156c3898c1f079e01443688c1506f23e648ee83f707f2001400484bd012a2f02049c0c9061247ec3e787e51efe0fbc1b7825b071a00f40b7839906f20f5c1fb85d90bce09c43a7805f0d76024c9168c468127021465c83c319ad021604282cd04ea09ec62b8dff18c902163d7922104fe315c7b48c6480af014402b82cd1902) (ReplayFast.packedGroup 6 0x323465883e318ad00fe00280070022157c01f8ca1193a0e241a08c8b07c6315201fc005068a001a008c005000e0d140028007002200fc18b80930abe0f5c1ee8cb10712323a04ac34118ad024e1a0896318c100fe0088005000e00fc18f8341068a02540498c58812b0014003868b002200fc18f855f07860fbc2c782630aba0a9c3d7827d0c12191c38d403f800a001c1a08005000e0d1404a401187de0014003826301ca158401f801107a60cec178865124820fbc1e48005000e10c404acc5707ba32c2008c03f07de157c2b0844727060014003803f064a0c141f7868b04c60e341d78011018e0aec04a8c490d82311a04ac00704c61a2c0088347012a1ecc7e380f103aa314c4238c9483ab0f5c1ea8199868a3162078cbf107ae2fb2063c0050682001a01fc3ef000a001c3458263007e017c1e7834100220fbc00490cb1a49017e213932a807f0014003868b04c60f4c1a0801100120c4c61f40118abe15745a9400985be0aec3d74005807e0014004801100be0ebc1f7858f04ca031a02fc38d000a00fc00883ab06120b9c07283350822017c049c46d0ad9017e18480c9188233140cc80948023039401f83ef00120c24173838d00220f4c1988c3f012a1ecc7c986ab1976014633f90ca802300141d9803f07de0044173858f197e017c0288cb280bf156c7cc850509b632ec3608cb8807f001401f805f07560e9461e405f800a00fc64e83a7187d00fe00280090126304401f826704ca0c2406482e701ca0e3464e83a900be010c0ea80f10ede3dfc9dd82730c3a336a0eac36b27f5017e1d48309007e03241c6855f0ac2017c04bd2d304e6187466b40938612025c01f800501920e341d783a5195e18740498272812f099c002826500120b9c072858f06620cd41d783a5018d0046002838d00220eac1d281d50436095c04b8ca50d8632aa04bc309019202543d987bb1f261dc490b83090192025c667425798921b0c622421b807e00f460241d5800a00441d283af04ca00242c780c680f3184c3078c4c8023004402bccb70d8632ea008ccb7000a002413280430d8a32e2002c005181a3234184803d05ce03240088c3b00f21eec3b880571926025e0a280f080f30e3403c80951915015e02b82e701920c24008838d012d06660ea87b2812f30ec01e830901920b9c0728505066a325c9dd80938f761dc42b6836b01e1015e61482e701920c240088c3b007a0e34648861f04e61eec3b880f1028a174464940118b1e0edc1e18c8b19360044648805180ae1c6a008c03d0ab63e6425e801101e21dbc3b18051179a0afc0eb809680a3156c8ee84dd192a1b146494011828a050464984dd17990026002830901920e342ad85910022024c02883ab076e0f0c64c8c0d18a6322c64d867b23f600f432182a70f9e10d43df8fcb0f122f345f883dd23ee323c0048c2902ae08fc12a81d3033215ac6488f9923ba4c941bc87ae80a30014646809300220ecc1d3830901920b9c2ad8c57197a32fc64e82a7043610d465c8bd100a247746594093802200141c68257012630fc008838d000a095c049825b053e315a12dc38d061203242af856123e2017e02f87b284af0c240648c9918a630ec8fd829f2465024e1c6855f0ac20e940498c3d186e0f741778c4081270c2401f80930f660254135829f18a9024e18480c90abe158402fcf930dda0baa008c005061203241c680111822303460e805f075647ec12d8c048023001418480c9071a00f40498011074e0ea41d28cbd187e32fc8fd861d24390046002803d01260c24064838d0022095c20a83af19ba32bc2098c4c882b0c240648cbd193a30fc209d1fb04b72c6c04a425787660eac65f4011800a00f4049826105ce157c2ae825700220eac65c864d059a189c02892370c1232cc34d8f828023001412b86e1007a024c18480c9071a0f4c12d91fb0f9e3dfc20980111879104e2088309071a157c2b08095188211b42b68447071510462af856105df107c1c5425b84c20c24064855f0aba32b46258cd5012a19343d98f9305de19cc33c86090c42336212bc6e10b1e42c210dc6bb1979024e18480c905ce0e3464c8c8d23f61f3c7bf80791916025461d80930d763252049c3c31936098432682cd0c4e014491b8c9106563e0a03cc38d076e0eec61d80111935017e002830901920e346068c1d181e47ec1d383a90f9e301460f8f7f2429004630e8272800b0c24064838d000a1044008803f00be304460980790776307c30e82730f663e4c8fd8c1d0696301c14f85d5069e2f9a03cc05f0022099c1b7830901920e3460783cf012a1ecc7c991fb183a0f5c60382610ca20bc490b8c1a80bf004401f83090192096c1c6816f00f2024c8fd87cf0fa63dfc1358273053a0adc14f85db0c3a1d5402f8257043631549108ca684370eec10d425798ae488465c421b99ae4f94632409380f205bc008803f000a104418480c904b60e342b78093195a331c631829f23e217543d98c011f2647942f28c350fc608fc0318bdd03de055c12a409388221054207821b012632841a78bf2812700fc209816f04ce0b9c072809318ae0cc412b40938776024c664834f1805024e01f830901920e348f887b31f2605bc12d80930d5647942f287e300c6126c5fb8c2f198a2f4c0f7855519860b6c021801b098915562e886c51981))) (q (q (ReplayFast.packedGroup 6 0x38e2068085012e017c4ef80e326ea4ddc57740e381c607f4518836b13c1038e1b589ba812f094c88e408580be060404b8253010a277c4d38aa514ea173438f8b49153e4dfc54e8705269e070c5188b45218e2a5c2d68107034e2a842cd90df104d025e0c0805f081a277c4ed809723c6269c071807d0096027c4748aa511ca05bc53a836b0a7e1c7c88a81c3168e507c44b934f1462431c54f8a990efe2a5c0fd810724b6053c01880e509f64d02071c1f70b2a277c5528a7516921c7c54f90c7020e3d6a04bc05f0109024e35b8b60810b277c2e4844b15de117488a889b100e478c7d889ba80bf10340e4824f049a0bb4a0d81f30096027c227805f01070dac703405f93c211744ed89df115a27844579115112e20bc2e985370a86277435484a30a4a041c88d401188d2449a004c71905b90016008809300be002400280070842020c2af8561012e0214931409780be00240088005000e1084041855f0ac25064042c7130e324e0a01ec40b0e350026049801101c600240088093071a00f4041821b012e021413587b50fb6075408980e50b7216ec2db92810bf21744288411382262cc42318b248227102408941d588da157c2b0836d02820f541ee838b179a325c629921b2831044e65586b719590026008805f007a020c04b8005000e111c3d78409084e111c2b685bb0b220f3c0048713067e092c089845b08ba2bba089ccc70d76330a071ccc50d6e331a049c05f007a025c00280070b1e1a1419287af21961a7c03cc40923ad017e049803d0106025c00280070abe158403c829701c649041c5805e81c70bcc3d7409381c600442c6858f0cae01e601e8097010601e400280070d0a098c2ae855f0c1218a41e980e50812024c3d740e381061c4c38c83d2810b020c0088c4b091e020c07180110109038e04180050226001a04bc083000a001c1828d25012e0c4c041801103a9020e04180e283db0c5c65d408381060f0c2c781ec810703942db8083018e144a071c08300f3004465d803f8d6e32f201ec005000e0a7401e82a70552038c03c8323007d01e6071803d053e00140038079022730fc192809681c700f414f8011010a00f415582a9054e09640088005000e039407181131822327465d8cbd19720e9c1df86750c86031c6468cbf19661b4430a856b08fa21143b6884a82270c7c1db922b194d025e31086850d3d00fe8e280e2807b00f401f8c6100221adc631403f807e020e0028963000d00fe01e8c3705660adc62a871918bd00f60088005000e020c01e864d007e025c15a921b17ba1adc5ed40978c9a00fc042cc4b0d6e312201fc2630abe157401f403d86ba020c089808500220014003825703aa00f41c682b3056e329c1dd80970f761dc44ea833f17f9095e04181990226021401e8011000a001c1c685bb0b22075415982b7194e30c41d283bb03de325404b8cd70da21ecc3dc861d1faa21d41cc840f067e0cf4661824b0dde4a04231818d14c907562478c4a8227020c089864d187e0adc65c419983320adc15a8bd883332f141618c468227020c14e829b00da044c61f40938abe158417980931a2905be552846714e9044e15a8bd08127098c2af855d05ee3eac19d4083853a024c90c8005000e024c04a829d02262f4418f8f8301062f52089c113000a001c0498095010a0a7415f82c302de0c7c1db8f830106328a0b7c03d01ca32ec65f8c9d19720e9c19f80c7191a2fd4659825d02de0314030847d0ad61f8c405884a82270f0c1df8bd1057e3272063c5b70ab63e6426d8510812b098c2af855d0d0a18b430440938c9a024c15f82c3194e0edc65c40938c9a024c5ec82c101c5024e2f5829d000a001c131855d0ac201340369227050d02161c68005000e021414e809317820afc60783b71821024e13180e50b6e15742b0804d00da00c417a93b11f0618b428940858ab6086c6028313056e0ad460c8bc1067e47745f38c15018a04dc30f87c304e500fe342903e80230014003803f00223014042829f0125021601f821b00223014189808517ce0e3413587bb0ee20252049c341180d02160028347000d00460028007068e004203cc29f04e1017e38a83d0802300fc10d8011000a001c1c6805f00f2024c0638c3f064a3124360808481e3019412c8fc70fc6178414940c7860a0e3414f826b0f761dc404a8bf5074a2fc41f180c6812b031413d4093860a30f45f98c9d053e031409b8065064a09ac65587b30f6a34143b987db02261d447ec407980be0c1401f821b002200140038095064a01e41dd8341186e31945f68c61018a04dc3e1868e80bf00fc10d8011000a001c02f8095071a01e41d283bb068231946298c3706261874139856d0f663f541cc8455033101e61a08c5480bf00fc10d8011000a001c1468079187a3274189805f001348b4004407984c603942db855b00f20a7c15482ab188e2f1402191dd0a2501e6345826300f203941c685b70abe157404980f1188e191c02186090c4a144a078c065026e0314189826b0f661eec3b987710ada044c3a889d481272fac18984090f5d01e61c6863f01260e941dd807917d62fc4601831304d61ecc7ea856d07321154063c34517ed01e603c863f05261f043da897b18760f8c1a28c40812730fc5fa831304d61d24149403f800a001c1a2803f076e0e9c00280070682) (ReplayFast.packedGroup 6 0x1c9e8f18726814b1c1487286a1182e1ffc22e86a92046094c225875103020fbc04b81f903e624a459c80a5038e152c94a4a4f832e2912393c72715e6293a488c59d12212bce3828e4b15da43948c686a10d524cb45344aed88ba28dc5164a4f949e478c5384a4fa31a392c58a47279c961c9c2b281970dd60bc440092510b36293c922825316162144059855315ca2d54a0d4a4fa48a1982393c72723c641147258a4f144b4f7c5124a4f9c96171c526c71f27be3db46a8889307ee346c5108fed264e1a4c9768a228e4f478c72580990cc2171c8c688d926ea112c3a8836706c206041f78a3d1492294c179844704ea1ed41bd83c88cc328bc1cc869915de154408086608bd31c9c2f44a4587e24c4a51fcf790f6e28e68158f2e946f06342ce863c93bb1bac17849d78a7e4da24eac3f70ea126ee3db87f913751ece34e91f48197171c2d981ff0e72222c44487a30fae087418d831d032a032c3d993ae864b068c19243a59e661ea468d9329074918fe3db8d1b0c7d270e2a1908a90bb171c810885d148526ee68d8844933b32dc65c86bf19750e8e0cb86eb074525ee29f814c92f31ffc40082750fee1edc425cd1b109525ae88989b30e360a5c7cf48478f6e1fe468d88469293160c2c08d909263116c457c1c31f5d1dae392820308ea1ffc40087f70f6e346c20c93290ed50ff60cb86eb115e0ff2493c19707e21bac23c88af85e22002456cd6313dd220e0c6859d10a521d6821904f229d214e1b5879290a30fdc816484b88aa2112330c18d0b3a171c7e183990f221a4c7a885150912290a1ccc18d0b3a171c7e187910f6e346c1cc45e78a72179a31ec3f9285518ee330863b0c7a20f2423c275108b281c4e1879c908706fc1fc845d20cd203e22e8d60816309d42038253012e02c404d92d7033a4b623fdc2031cbd1f9e1fc87508fcb458c5ce47c38b92080c39284550f863fec04287ff10021fdc3db8d1b140e10648b5909f0e720ddc33c80c90fb71a5c4a447d59c9627da31fc5c90c7d1f4e34990108fa322047f641898a7e06223e1c5c9265240748dd47c1839607da1d4c3a911251ef60838f6721811ee67f88a9a8f6b09d404d92ea8f1328dc89547778eee29b23c3c71f0b53167c25186a90e0a16a23bbd04514dd1dd6944860a8ee73bb418a8e668ee31ae4760476fa64e4b0c39d4763843a40dc0a747558d52231a3a9c5c9264e403c96642718d2609c2124d19d224a09223a5c0eb06be4b7a3a4c5bd0a1d1bb6394872517691b1e07c84f9042e045c9a046ab8d264bb2348c3f108f11a265898af3269e2c4233dc6090d3a4af233ac103260119ce34d82f7066d197607c90548ca3165456e4643820603ec85c80108c7f4b342d993268c731a5404345878a0e0cea176c2f302024a7a0dec497233d06e6075821c83133ffc402877f10063fc41b5808b0b0e40040ec814f05da19740dc81bd0312503a318c7251e7518a63928084840b06ec22f871f26de1b9437483ff0ffe20044018d550e8e3d9ca138d1b1fe216043818205040e4cd47f68da1207a19d403080372145187e797861987f241aa309c4751aaa200c2c4858120dd161e045858708f1183e38f90f11ded16a688185a9220917e6232907c8bcf167c04791668bcb093c0e481f08bc713d408e45e19cf63b1c1898d8c8bb7176c73a45df86123a9a2eec2cd0c9a4be22edcea5060e3afa2eccddf1bf20c1c70345d7890a121c29680248bab0b5c91a456f86f63f122aac0d5060500b600d802d035a4a1a18bceaf1b7e0e44756431186220c5c2aa83091b1515567548317862e0c2c6ba44fba7363c8a123d125048d136e7e39202861b35ac18644c5825e009224dc197031629ba187c465101905f60be8218861b0c3418783191ca10c3e6b6830f1ae5123e247849b1b7a0e54755449b87360e3c6dd448f9cb2395c6db447d804e00640824431809606aa213c7bd133910860268282883f051c09d8d5e854b0a946eb8de6854b0a9471182a11bc10a9615282af1bb910560d381f88827219436444118876463c22043c391161e8c10e43bf9dce39c41df839d07363c0c7be8dcc877f3b9c738838f1dc10eee10187fa876f0df436f43af875e0ae415f8e60875f3ad415a8e6a875725e482c408588aa3dec042935887531fe450343a58e4a07f42308f330f521fe420c8d1b0f6e4dd41b5876a873340ac39c43898e46448c39c4379a1d640bc363430d9ad6398c74f830d1afd0d760d78d1707950c962039402863f163c3448fee85e3172485a42ef849e07249ea42ed8b3e41a47f890fb09990bae1d99290850f383468081411acd09f61bf86de84f7152c8614273a7863862138c0e527b1096e00a90ee84b3005c8744257a0fe2b02126c53f161109160e4824f0489086e0f590a483ab220c7ff416f8b921c743db8d1b0442436439b41138fee3dea071d13f0b022bb2042c7f70ffd017e042805f23c6269a02fc05f0f5e0fdc04280e30ea2044c17691e313ae278422a90591136201c9388470822702148f189ba81c7074c129824f1c061d444dd408580be1ebc1fb9275010a038c127811281c7021402f92750f5e0fdc07182ed02274fd457740e3889e49d4703408580be49d43d783f708b64dd423b87ff182e2a9202fc0e3010a017c1b5840d012e269a02fc0e3154a017c07193e314e9)) (q (ReplayFast.packedGroup 6 0x1c9410185c7019627a4467883512922202065c24f039227c439288c3118222f445f855708160bbc9fe89ed221e068c2299125048616ec108803127a2027c03693ed13fe274c38087070e161c342cd865f20460fdc8e58ef91dbe32a474687ff1002200c6d186e30dce0f943fe8d1b104e03341c484a480c30184065848106360f7c10f90310a3a155c3828a4f15ea2d248728b770d424dfc0ca8b72843f1204065806107be0c6c818821f0a3b0dac382828d16923f7c87283f70d422ce42ab854309ea4c742968b350942166c494428d8e0a11745718727204638043ff8805161a3de43bf87430d42476c98e810713ae2c2210fd25b08160dac2e3845d0e0a237422382f304ea4bb4198869301ca104c28e81fd182e43943bc879b0d42087c0c083c906de47bc14682dd06aa01f4972451d84ea0cc458691390cea03ec48b44138a7a1aa46fe841287bf0f7c5bd9031248a2c521efc31b20622c540fe85c71e661ea43db92cd13be275459e82f3088e07f492d898d1316171c13a833101ca087c0c091110cea489218dca092062271422f85570e0a305c87287ff0d421aa48118a0113a24dfc4fe81958b3624a425081718a8642b2030c0cb0902018455185c702e240c48228565137905c6818937706ce05c482289b882e30d8402f92ed0d262812030c0cb0902169c1b5806120624dd44938af680c3120406585a72062102c1b5806126ea0dac57283f710a2200431f8aef088e3aba030c36b26ea102c1b58061030205c4577844704ea0bcc97683d3066249b428587130a7e4ccc58541719236247c14e836b0d3218fc400877b10ce3ffc23a83df07c205c4587937f161614fc364814b030f1a8408391da82e3219c3bd80eb030e06542ab85cb0a7a1b240a5814f0a3a042408688170fc6166c3af889c80c30dac0308aef088e09d417992ed1b7e381c198926d0a1617440f4853f1ec62c2a030c91b123e0dac2e3869901d618fc1e1821d10021dec43385b30e421c8c3cd879f0f421e947ff8475106e1f5c44683d507be0c7439a81710c3a0184587937f1616166c29f90250ec6131c991406181d608743d087d7063a0c6c29e87630d92052c03080390d4e4ef22d3c5a713d2491481889c68b4f171c81889c712fa07f49ba87a906ce0d843db89d313c2088c179844725810f9e2e385a6873317342ab81bf0b3a1c14488878f107a11741fc9007270a19146ec83e70da21e447a88f790b8e293c2f48f2e8197032c447848107321cc45278a510b8e0dac46e88d504aa2bb45a492c514d12356223845d11a62354109846916661c74797889b100e408c4388a3a91bb11744ef84750e961ffc2d98b16911f1204065839911061cc2438c49925da18ec1be87090f651e0e2018089204e3ffa31dc49906fa102431d4731933e117451b439994e2220c50440cb8902032c55183988d5703ec08190b9224d0ce619c85130a2215347cc43c381d60f0c9934643825e14c21ccc71f27be159422e8f6d132e224c44d8d1b100e2d8499390230d2626549768992819712041cc856701960e641b58475100212a431f8d1b0b8e220c5248a53060311a439883008b4f215485985708197032c2b3c36b26ea220c51740cb88a6171c06588011006346c31f8ff112222924398830114a612a60cb89dc86030bcc46c88dd0426111c24c8b3306f61c7439c86ab0d2628f41fb9265074e190c19c40cb88a60dac4288fff07de0fe41f883e107be28f452984a90196223443883010e6a2d1c3bc86e10ace1c6a065ca3d14a612a446c88db11ba084c1b585c70f4a1e0c2b385a70dc21bd439a888910d618ec524873101964b32398c53f0a7a299c8b18a6a819703ac366814b0196053a31dc44725da4de44b545a78952236446e836b0e36475c5a3934510ce0edc31f911314921a6c976456791b223742cb87090e0e2b74083812f14d614f40a58a490f664bb2180ca3d0952171c44686ab06021cd2254c6930d324bb452443018e4616bc2d38871105628f446b88db0aae1b8437186e70e620c042b3883d168e1c6c2cb8add020e04bc535853d21a212a4366888f0c752d1e32c866f0d9a14fc53343018dc216bc180902b0e361e842cb85930efe2b7479b8107025e1744535853d21a20534533807d28111aae99387390d562922180c87111b2237432c870d0cca19ac3378f5714ce0edc29f91130d961b34350869306010e664d0818d0b3a451c1cc879313d21a4c34c836713c24bb44e94b4186d611747024b33842611a48b84a23825e493a493c36b124d25f679989c69143065c450473fa79a408a393c3f715c51c0e5278b648cfb42f48234481a3c61202330c3f71aa1120633087271446120452c8b5b0fc228b2240c7270cc2288c599820320e21164394915910aa1e6c3cf87b709021fdc7bc88371002106420b841d0cfa1b442ce85c70e7e11cc381897c96671c9c3308a2308ba1c148c6891115da1e3c9b28f7923222e2a511d3df1666116457385c7208a288609984590ed60d841b38b5b144a28845118f6d081209d444987b710971fe44254b3396b6411451346618e4e19845c98d6314e1198639385c71666296c1d2866096674634330cb5b0cc12c6e38f85c720e211643cd87a50ed6024e7bc888d01261d02579c26104be0b72573c5c70dd62b9c8a549298e0a173482f81c31ec9) (q (ReplayFast.packedGroup 6 0x2dda25dc99f27ba279a24dc6fb1fa6060424d8727133d126e37d86d11fa5004600980e7154600421d2c53f1fc9004600893df06034d3c4cb401191fe1bec7e981a903421c7c10993df26ee0e9444f8361132a11a400885970c75039e81889f70026039c536836b2352203c5d791631751039e07380128327150c27a818588d204bc328852e81cf2a8c4fb4013a062126c2a083010c7229c42e48a5311b2235c46d88ff0ab6084c1b5863d14ce14fc34887ff100212ec41587b71a3605bc0c0818503263f4c37086f30e6a1cdc3e186970d2a16cc38e87210c6e088c809885b01ce29ac009810d21a112ee47f88d90b9218f4533853f0ab61bdc3af8a5311ae236c3ff880110561edc68d82f102de087481582210e721b8430a86e501d2039c0ff86951fa646bc01081730b321d3c25084bb14d6148431b810d214518e624d83010a8223fc109863913162dec1b583ff1bf6022c31e8bac8c73084c0ecc8ff03b20d9617493170c7907661fc81d9031624f449d818916e907661fc81d90dc20bc44008ffe83b31bdc47f855b1fa646bc98b802102da05cc3af85990e9e12ec31b83f90b920dac23c88531002200c2cf87b71a360bc47f88b7512ea25dc427902b0e721ba437281d9040218e2180c6fb0a8223fc2ad82130ed229c446c86f70ebe0c041f787c906c90c062e48fff1002346c31f830114911f2638d93450cca0edc3e1476987f206fc3e4836b13161bec2ba8bad011614fc3b48799020e128ca038bb28f931bec7e981810f0715d41fc87831ffe214c40088030b3e1edc31f8ff1166e08745ac81d90812111c0a192648a83150450489e9134222fc47f855b04261bdc3af863d099627fa31ec54d092615d4379871326aa1f0a265c18b0b92156c2cf91691f861e4c2d987910f2a346c178881f0e721b8436186c11fa63f348d7848902e6132a2a0c6fb1fa6268447f818104261bec45f857513fe167c3c9863d06ce0d8422989d310e2278224dcbb514de0fe43e48b79093629bc4fb94131306261c1b587831ffe06246fd8b3b0ffe20044028bab00fa19bc41587b70efe21ac2a0854d09d2213c10e8bb1094216c486a47c994de27dc1fc85c9130a26247ff88011a3618fc5af8447042611a459982f309321c742de837b0e721aac34983388e4f0dac21e44458df6476221ec45d0e4e11d21c4c21308d21112089c3f108aa453c1c487ff0b46044a042c4550b921c94042836b24fe1fec23a80e90ffe20043fb87b71a36281c7e0873906ee4ed434b843c888b111489347c38ab61bdc3dacf5725f51dee0cf81a522491d7e3848fef1eae43220b7c55b0b6213b40b785c28eaf0c7c7ac864f0b311d3e809872d1eae3fbc98d474b8df641b2398d3df27b62e3a393c7ff147e2002391c1a1081209d43da809b25e51c0e0fd90088da30604353c45d07f24c1c6aa84730b121604814468f8f6e198640093ac8c3b14bc01245e985d2442c2ba435184c2098c1a845a78f6e3f041788b928acf0184296c3f90f8514762ba8670894b3ef434f43e589120f920a4d16f0291120638f819087fb00948d243e589da14321efc8931ed90e96330899287331c7c3304389a0c23f021b2c3f907ee28f218dc3f120d50b1e38290e4832b193c7ac40cb86ca3812040c09f0329018604080610902171c2ab80cb051e0dac16382030712080c1b585c708aa21d45bd8455040624c423a8b151002418c17742c78902018404080cb17260a3c1b5870308ba4dd423a8afb0ffe20041778f790f6e060451c428f941227bc22c88bb1172416482b88991136279c3e588071e66408c4e289d1058e0724127941b064a3852065c5c70aae032c1b5828f04060c6c1c4c5cd08b21ca45a192df08ea1d2c35186a901ce1ffc3fb87fd0eae106218dc88314e10a3e52c8b93129625341cc40cb915a267a040c0811546032c040806109020a3c22c8ae70b8e1dac1b38361208a017c0498fc103020b1c4de89b9081609d482c884b11250b1e0e4824f05de07cc20689ca81271c7c3cd87a501250a3e45888b30aca11747b689e31132226c3e588071e66408c4df89cd0392093c96b941b27fa087e04f8e0a832b371c01840cb8102018424080cb08b22b9c2e38b1b0ed6265c93b836120b210244ca88471125032e9ef89988103032c03080810ace06541b5846b250211d440084a926ea2bdc572840b07ee3ac20cac40d06d611ac94084750ffe20043fb87b71a3618fc02f8e091d7617442268ec904ea14fc29e884517124dfc5c6408186d6171c04081c9049e0a3c0ca844d043e0b1c0c0819703e62c8c38c907f1c62197c5ba42c78b8e3f0472187b70dd620044288b22843f2c9c1fe8b66832b093c20582ef27fa06040d1910f0392087c4ab8953164e065412483f727a201bc7a68c2b0b32197c3868e22851f07242e3840d28364ffc0f980ab013e060410f8b89032a166c9fe925116cd087e7e087b710023f420cac95712a6382a040c081089a22842b181af06d636fa040c19506d6171c4418a5b11b6235c51e82030e4a1fec22a902307ee1d4c07480e724fe1ffc40088030dc61b9c3fb87b71a361f2420c8a071f821ce41ba8695242e1f3c7bf8f730e9e1a3c1478081058d0656204836b1106296c101872508aa1d4c23a89791491032e240806113e2171c06583a5138d032e4f88d631342) (ReplayFast.packedGroup 6 0x1c7c525876b14c2452c254859b112629748b1887914bd1dae0088e4b133611a4531855b04261c7c2e4870500221bdc1b28a5d0ed616540e6823d235e3d6c3708a5f0eef182c4e488788ed7084c46488cd15ba1d3c083875514bd1da67bd87f727151d4657c8b0720ae2bc23a5c01114aa292c82b8a648e8f021458047319376224a393cd27026a36720a4c0eb02920872391c27511891c8638f93268dfb11748c846d1a6fa13144f6466d8ba21392057c66d0a9a02bc6fa46a78d26270a348c1ff12411a3e083924e80c301847184689a2da1102330c107234117fe23387f0808b01142ff45d78bae46aa03cc6f900f10ede39583b68ca30544455463f8b8e290a30bc03b0c2d18ee97e8f308c732bcc99e462984c64fe230fc5c9116d169e32784d68b4733ac7c4813b19c10f1617483c50ae9159e10b84f91fd1150644a8f2e8a77426470d452d8a4206fc3be9000871342e41c445278dfa21f2290c08b0a76053a265c2f3253e142c97644bba0b2126e7bc938a88df0dec853444b8352127221ecf3d0bf10f7e293873c8777404c25b8448860317243db8d1b281a1f72176c5b1109d09c620c82710e710a361b59420814b117439f409788b64032049c5c9077501862e88f0a802302940088061012e024a126d2c50dee156c0d281e308921d3a0eac297052a11243e14097812e33cc0ea93e922a2279a0ecd1390892404a0eacf330f62226c22d811327d22dec6f98b76812f3ccc3d8889b0386116c679846f26e63db49f4875103020dac1f78301012e27a2049c09319e62c5457a870508ba0fc49ac87ff1ef24644586811309360dac146840d26fe0934939411384a64812049ccf302261b847c28af707e2024c8f1849a812717247ff81d50ffe200440185b30b5e20ac3db8d1b05e241a4111873503020394349857705d212240498b0a822717247e98fcd030212248f1849b06d610f457b849307e2044c7ff87ff1002200c41587b71a3641a4381821d205605bc07287390d26024e04289c3161d021629f84a321a2147c09a86b3099d01860308093010a4fa43f38a508313017431e4085a08a1f9c0424093814a004403080930df63f4c0c08f3308de1eac7f8857503b21f8452c9185170d024e0c485d304aa1bec7e981a90302116c799846f1ece1ffc98889df08b63ccc7b387ff20461eac7f8846f0df607f42ba81d926760b1c38e86a905da234c0498a6885db111c79987ab1fe211bc7e1859f05da2cd20ecca71230a2eb20c4c6fb1fa606047e685d10aa211bc22d8f331ece1ffc98889df20461534962850503120b1c35492ed167106265048a71175a0dac6b040618022112c052806103b20f7c0c4852c87bf062457b8a2f162a0fc40c583df08f21e4c400859f05e22c2c370857487bf2bdc517818b07e20f7c7e987150e2637243628dca87bf0d9c5728b1507be28bc57b85d304aa1c2c2b984cb161602d47b143df8dee24745178af711fe156c8d7857502ea2c2c3af84ca83b317441ef81d90313062451693dd15e9076657b8a2f162a154424d81d903f612ea225c011014a1bec7e98181071a148422585d304aa14b43538a2d144e1724510452d80c228bc58a852d15f9112e00880a50a424a0423585d108960dac70445218a42174c12a86fb1fa6060447f85410d4e28b42e48a4c8a83060437d8a2f0a821e4c2cf85751615150648e836706c22b9457784470e45148637d8fd30302112c39386fb1fa6060451787831629112e37d8fd3030215444e386a71321029600880610a42150422d81fd26ea112c4c08bb506d64cec4fb85a30149112e3a883ef26ea27542e4904508962cec0c0836b012e27da2a0cb11122a244c589868907324ddc570836b06c227dc058805e8a43018429087e70eed14860088061162228ac9ef8b1289770ffc76e884e8937271c4e2934f137911be2e4844a87bf113423592811c550c064ea8b22851f06ec1ff874683134d3c5124113a69e2c2a071c1a50939024e2ad854509ea3f34809811d09061122042d3e914a5020e1b093768027117430f401196b60184049824f010a174c29b80110026020c1478113168211345b28a4507e2038a089c44d17262dec1b583f10226038e93281812149020e042801100261134071824f0105039e381824281c7038c1ef934f13c5038e4f8862913d102164fb8011010a26044bf8b8f176a4f34575408593ee00440e98aa3010a2e42049c06116b6004407380930312038c5a08a5927ba1a9c3a58b6481c72e4c538836b07f206fc22a846f0ffe200c8038ff101c640045bd8d991759062650489ef27b6267a049c0e700c22d6c008809300220624551830087bf4e341ef4301810a296a0c4c01127be0c040c4938d0cc106262e48b6703120fe41b5818b0dc211e42d3880086031bec7e9818103121a3c3ce418992a225541fc81890aea2e22049cb5b012606047e986fb09360c044d040938b92126c4d0899908ba024a24dd3df0935024e3ce80930ed5126e2b389f081cf01845ad801101ce29b43988bb481cf01845ad89f70022039c9ef849a81cf01845ad801101cd126e0428a5681cf01845c8856714dd004681880108027069c177401181ce004c008849a86cb23fc1b2449b8936156c10984bb0a4229441f8934d1c021c748098a688a434f74290836b101e458c5b94521a352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c1cfc1fd002241144b7896d08ce305c119879b173e410c2948ba2810b00445d38a65095600441f98b31038625cc4b881fd010a2e84294937f174a3f8c5cd4085802217240fe892d0f521eac3d687b71a3612a4834882f0442088c5d28181073e15dc17487350e6e12245cd85af010905be0b781d5089a108c008858ba08a10968f189f88847108c23384248a5344e42a1855b01c61bdc0ec84490e9e3d5c2ca9360898b22a4354892d12321624417889721d510960089279208a0b1c119853f0d422e7c98e8b98884700442298423084a411416382330d422e7c8ed852902e10756008904514c505be008856d089a2e9c532816f0956070c2e4801103fa07545d284a91fc609363d48b9b045a24b40838f4717410756008897312e207f4262927306d22cc40ea818104421e6c7b3892d049a2e820ead2730dee038c2ad8fd322221bcc38984490f6a0754171928f05be1abc3ab832b03ce3bd43608e22898b25cc4b8853f0a7a2e6c5d082e9049b44e4126416f8022070c5d3844d08a6108c212816f0957478c4fd416f8b9200444b9897103fa3e6c3d487ab0f5a1edc68d84a920d220bc1108223174a06042ad85770c7a05bc7e9901309122e6c3708ba1010a1cd2253c65f1a0512761b289cf011e27ca1b2c08b01122ca2178d36b16fd0bb67ab8688839f437442b41258a6e16a202ec05d01cd03a629c85a880bb00440748b05160e0044578812513821c7c0c88b03121a243c0e981cf15fe17a402e836515f1073e2cf85cd0e3e00440df870522d244fc2d6878f1ef220f4875887909421a840b88b00824b00440e9813304aa41fc9628aff05da2c02074c01101d204945ad89e4824b00445b88b6f0e3e1724499812516da06341f386e7039e12f4178916316d50bc60c6859d0aae1aa443c9105112612ac3db8f51043a0884348863e839f04cc0088b6f0e3e074c5b4808b0a7e129c2d4844d03262daa092c011126a24dc09285e9098a2d8a092c01102661c7c2e481d316d2022c29f85a916d6150c0928d690019049627a85430dee156c38f8935126e12743ee812511021a9c7bc905916c503a60e7801101d22e8c2ce85570e8e17340c58011037e1c1489f878f0f223de441e87b7094240ac39e86a102e21aa45cf40e981d21d1a176c4a305d903a638f81910022415c5c087d50e3e0644008896912ca03a45cb87e50e0a1c7c29e86a910f217ec44a857f27ed03a638281bf0b9a062c2cf885722d21e3c3c8875d0b5a07fc1008f790f6e0bc42c590eb01d208720e7c747039e1b92253c4a70ba233fc6b48db28dcb00441b886e516b627e2372c18b042606fc008896d03a623fc31e8b9910ae1e3c3c88f790f6e40ac43c8193173d1a9e109874e85db14fc0c586a90bf6162442b878f0f2220ac3db82ed0a3d17ee38f91030e7a16c484b8892839f1d1c0e7830183a600445ad905713d6084c1b289f30b3e1c7c2e48011227e1e3c3c88f791a360c0443c873901ca1a9c4fa41cf8e8e00440e7844d0bf617a42a6857509261c4c38a84e307ea4994257853d16fd17ee00885fb20ae2df22fdc1330316074c2cf808b0a7e129c2fd86e11fa635a42e88cfe8bf7062c1788791227d129e6e78d691a81073e37b81d304260d940c982130e3e00440e78b950e0a21e4354853d112622540b78ff1220615fc89f41cf8e3e17340c580110b3e073c4ae8961037e1c1489f91690f1e1e442d681ff04023de441e82f106021cf4074c641094e1b9437480e92291073e29f808b042604cc0e986a9039e17448d08fe1020e06dc5208b5c839f23fc2ad87691eb200342fd88850eae073c05d47699baa35a46a947518a8642ba3a3c011174e1d1c5d2874b8b3a49423a3c011174e00443a38b5b13f51d1e008818b037e0fd42e487471736167c42b901b0f1e1e443ca85b10b6620ac68d82f10602207c39c86e101ca1a4c7e689c3091202145d04747802225cc4b885e9170a1316109863c87471e7c44a9416849300442b640e78e8e00443a587510392093c049837101ce0924229937d025e174c29b83a308c62d8a1d1d05700222e045bf86eb228a22048404249849e00441248b6d002244545b185d323c615344f284f316d10926008911520ae224c5c08d1b0dd64202073c3a3049e0724073928508a64df42628248874700444a1905712690dc60088b8320ae2dba073c011222a039c7bc938b16c5039e2e4824f0392004482b9115128e250c44987b71a3642043708fd30ef6039a049c01116e22e9c4b88b8506e21da45d286eb119e024c44384530fd21b441f783a28ed300445b88b85256e25cc4b8824f03924a1412484530ed11d4600887508e8f1dac818801115e22c143a38b068eef4b1458047478e3e1c1481887470e7a1a8400887771606452c2cd8aff263a21e45804777a062004438f87050e7a1a84486890f0ab621e45808171096a1bdc0718f5707751d1e38f85c90022224c44a88970f6e346c834882f0c161b843758b031fa606048f1857513822bfc29f8747258a2c0435484a31f1e440a3a3c0110b92346c39c857515fe478c4e086f71f9a12247e9855b0f6e243448781e306021c0c0b7874f0e8d1dae0088a631496299451485c90e3e11a43b591a1233a041c0978a5f0efa298437587768f073de443c477d8b92174c8d785370dc245723b5c01114c6) (ReplayFast.packedGroup 6 0x3de4008870508ba203c7008743159e151c56948678022218656d885ba7b62af2429c3f9030f117c00884730ffe3d9c9ae9427266a061c56948518b1a42b2427c1bb08ad0dc60c685c903fa08843cf87a5106e223443d837086ff093c1bf484b89762952423c79f0f4a20dc1b84845982e22023d3c7a70ad91ef65648ba7089e2e14080938b0f7a059a41fc1fd1e7d20d6532883394c6207e8228a28902b173438290ed1ed91fee09f814519bd1fc60a18d588fd32c149418b8286ff17941dc910e82ff0dfc0bf47d7a71627da1c8c3910fad1f8e9438f9e8faf3c2c6a084c71e091f0e3eb87c30fc51f9e02682888fcb0c246c341cd839a434a30ec485090e18723ebc7d71ab51f8e6ce81391d7d1f5e6bc813f1b0d007e00f915e8fab00641c147cf802223823e4c4df009e19c470991cf22ed1f0e0a281371b491da661f8c8106262f8a398c73119011d5e15382ab1dd51a363b4868d1d011b963728ec11d5e0b1469346918d22396c69382bd1d811a2634487571a4d1c9e00a801f02091c4638887268f5736a41858d9a8f27035419091528eaf1d5c75f46e98dd2381a3c8c06b10fd1e3618281048f1301bca11477d93f202345cc47698d1a1da472d45018a02170a3bdc6271edd1dae1ce8f1087230e4478384c91a7d0e4626084c31a850e3e1c78e65072236e21c7c38f073637123b4c2a31a4d1c9e3938d788eaf04f46ce474783ce1662125d0b904951a263448d41027e33ba374c6e91b29062e0c582e48e6300145f147118e22339409b8cee8e2304ec0a08d5a8dd304ec67f46e58dca350c15f8eea8dcb0b0c1608d328bd319342f446a7862a3c4a348c6911a1a0b0c73b4691856e0ad46a1468d9cd20ad414f8d188d13051c09d8da48c83098c7ab93968c230584719460f89c217ea246c17b0b3103ce024815f244503be062813901dd010602080f3091917ee32382d9210503be260861101dd17a638893be81db031409a80ec840b0814305901d26dd16d602492988b5f4f6c4c74583a6322b222bac57508aa117455f4575956a118c5644545933629740468a348a77284c3f08a1e89e74c2c55a8465159112fe4d6810f158512b65d3846508be2e0a212c42509574b14012442593da4b148ea43e58bde3e721f0c68d0e5d0ea67e6849309122e6429f81ce8727122403e83fb07c22cc440b8f63097e2e6a138c2030b92416423188930f6e1fe468d82710449073e045859f20d23fc40e743718aae18fc1f285b4863b0044127904515f10c662ab85c90f361e7c3d287fd106e2234276863f22761ce203fc705037e1734419883b1ef220f43ae88790e7a19040ed88570d4620fc03f84ac860306fc54d81db10ae2cc403e908d17350ba682c8463075107ae82c846309e5075682c84630e6105be0088af913d62e0c5bf81fd0989024e1c98e3280bb039c049816f00b9062e024886082df062c008816f16e200445b7801116b64114578418b802205bc5b88b6f0e3e27940c58b6d031a0f0a0c5c16f002227945b88b6f0e3e0c142ad86f70d320f0c3a9818103f60ba42528b690a7e49ba0b7c1d5002207ac0b78319174a1d2c5d3416f8022062c5d28ba713f605bc58341eb8e8e2d6c0c5c18b002207ac075821d0f3e1e947f8888d0e420fd48508ba283d700444fc874b13ed07560c581eb03aa10941b8871f07860c020eac1eb03aa0c6600885e9160a096638f8705264e22047bc90eb10f21a849968b0083ab074c0f583050a76062c12a85d3063a096480f80111bbe3594075831913f207544e0431d8aee141418e44258316074c7258213060a14ec2ad86f7094a0c7412c901f1add0c766dc8dd1062a36fa0f5c011174e1d1c1fa8b070f1a07f42cf884f17361e9444693470ae9065e97b84a481cf017418284508127024c02e819701cd07562e4860e832f065c8f181d4832f065c008831d03d627e42e4839f8d32183a18ec011208a2dba0f5d045073e0dc20cbc01114c610944cd409380ba065c049411d8ab6151427a811d21161124252419780222994113801116e207f41828ba708a217240f58ba5032e08943d2888d269507ae0088ba7044e07ac2e986991c6614246b24227802203ac25541eb83fa0c14008825313f603ac30f87a10f4a1f5c4468699234e1d4c1b1831d0dc20e7438e8fd3044e07ac6c1409380222c1c5329031002229940498b0680bb017412440619e8e2e6a02ec05d00c216bc00890450b06062c5b745e98316160a2d7c06100ba00445b88ba707ea062c0dd81d303fa08a400885c92036213c83c859f0f3601f45cd8f672182041c83f82550ba204040b3458b8302160e0fe8529182e1e6c815452988ce4cea254cb810f122e72030c05d00c200445b7904516e110960fe8229002204cc262825508474b1452f424da4962e020b7c1fd002220542548fe30b060932030c01102de01840ea842306e20e7c212442382de41140304085a4964e2a030c01114ca2e9c04287150e32103459884ab002201845cd907f0aea07ac8a08ba480c314fc32f8060810b004453284ab00222e9c5328d4f170a0214932853f0a7a2e6c5d0937f16620da4757416f889a05bc2948011084514a60088a65174e1c5438c840d0956004459883ef06d214a45cd907f0aea07ac5d281970dd6370a294c3690cbe412a0b7c44d002205bc042842383aa)) (q (ReplayFast.packedGroup 6 0x11ac3eb8b07170a2994230840b1c3d1f5e40f840b23da387a277c5c9071a0dfc532899b14ba297c38f870503261aa42518879118e440c52a876f112604242d884ef05d2118c0f587f91a360ddc20c90810fb63fb218ec0970ba2129c12a840b063a1f463c389c0863b0c74223856d0f3225cc4b88b0703fa187c0e187530f361c747b3822d125a041c5d084f50a5e07662c69117034607623ccc71f0e420f0c3a98881030207f47bc911710f21c1458087510e790c76235831d160e2e1423090951de234d43d481431d650c768f68c9f08ae0c72253c37f14ca064c52a884b08ae155c53041938e3e111c2b6872111023de443c819314bd115e38f85cd0b92080c82c88930f6e346c414916b0fa63fb21f5c0cf012e074c1f5825520fe174c9628537094e115c3c3d04513f5115e0fe85d30a6e4b1483f80970a5a115c67e8447081215b49f78cfa8a5b022c5cd84c51729129e583871f15fe16a458043eb819e025c1f5907f0ba64b1429b84a70ada113c29689fb13e61e1c4fa452d86c603ac30a8b9b0a5a2e82253c5d30a6e4b1483f8097088e4adc22b89fb13e616a44fa4457a58a41fc2538b8517362e8422b808b09461e645d244a7a56e172433c820308ae12ec045907919fa06042048719169e129c596467996fa16a45bf4457837e115a1f5c0cf012e17441f5856d089e19e44fd871f0ddf1c844408f7910f2064c4fa46798ada03ac1d28615173606fc1e286551749185638f8721078622240c0818d10d62d3c43a819317390fae2e880cf012e111c95b83eb13f627ac2e6905906323de43eb43eb888e174404b83eb170a06fc22b8ba5074a0f145cd4457831a46d481043eb812e111c95b85d10b9a0fac22b83a516fa12ee25d8b9688af111c0c6831916fa14fc0458801077233d21f5c447060a17241c683c508ae2e041018705037e416417484631126225444b83770f6e1fe468d87ef105e088c20c90811fda0fac07286150dde1a4c34a89c30a2221cc5ce84ed1f261aa429e884d0a45115e2e685570b3a06341f383190dc61b9c4a0894500fe1c140df863f204212243c790e709c90c6610185c9031a1e7422b832f0631033e04b8ac9019e478c5ad8a1514f60dd4223856d0d320e7e5188c170b4a1f421bacac90e3e2ad427985790f62226c2fc874126a62b0a067c0971592033c50a837f19e629ec106cac50b8a0834223839f0ad9083655a87e11591033e04b89ad15921c7c2e6820d0ba2033c2b68699074a2b0438281bf078a2b142ab85c50b3a3fb4440888b107a1d642508a9b28122a2a106c20b1591033e04b8ac90e3e033c105d07f0ba64b1456085370b522b0a067c0970ba2033c5628b4f078a0ee44008ac0810f082c04340cf888e0834043c59d0b8a155c55a8ac90e3e173447988f70aea1c140df90590fda224c44a837706ea1fe468d88291fe21fbc41384191fda077c1f586450cf2033c34b8086841b111c105cab5041a082c2ce85c50aae2b242e688f311ee15d438281bf20b2224c44a8d1b1fe21fbc4138fed1f22077c1f586450d2e1a543718086900314fc0458d368cab06348df902088af211c7fc424d83fa06ec95b87391102222c3d18759044240840c08b4f049a2e92147c45b0e6d02c622d81c30e6d025e0588011012e02648f18b5b08ae242450f8a85037619542268ab307fe21dc56c845b051e11cc0fd85a50b662004401863d1a363fc456893eb0fb9195600891e3143e2d6c54281bb08b60fe439b8655154a111c55f47378d320d84988887b1f5d115e8f1801108ae220a23cc6a91431115e38f8b5b23c600449bb836108ae111c9e78a0e88af00449ef8a0b0fc2284a04bc0b10022115c22688ab1212242c55989b706d611e4542845b012e11d40fd85a50b661ffc4008f6710ce346c9848ad50e6e041c37086eb280e2b62456c011150a26dc50f825507fe41fc9628ad11bc62b5223cc8ab0162115c2268011156626dc1b583f1042611e44018ff1115a40c450f48ad87e200444858909228e06fc56c90010c7a2b42455c0b108ae2286008937706d64d3c4d44883a7be1cd69a78a1088af02c40088883136e0dac22b8447154a1a6439a8a8508b624c423a887b8b4a3faa39ac011088e2a9434c89b706fe287c43d81bf07f2346c7ff873510061b847f8900115a215341e28ad90b3a2a6c4504457802226dc1b5890b1212113c55f88ab150a13cc427820908ae287c9639255036e33cc56a8107280a150c27a91391e8e068c0ce9225225122ae0088abf136e0dac1bf8a1f0aea21ec23a8d611a36200c5688ff10a9a0f1456c859d25922a6c37088a1a1222a52441c0b11106111c44fd377113b00441b0836b134d220e0588883111f00449bb836b13561f844d1488780220d9c1b589a491070dfc38f8011279e2a8c4c7487f86d60c6a43dc893100200441fc8f6d1ffe26da428c4f513864bbc33f88511f79081622f82048c333db422e861890eb1aa429e873a86373db422e831a90e317d42fb872e840b08142d2828e90cf14f485440b190ce004456d80b110e240c4541487190ce478c0088adb08be26d41b593e0816300444838905089e113455e837f08b22a0c438873f01622a4a438c011051a26d2433c011143a2b6c4298a8310ce0fe400888711c9626d2438c0110a8e2b6a407c53d2745151e1b584790ffe) (ReplayFast.packedGroup 6 0xfbc1fd820b1516174413a83a524762b021d1c07f012e033c1f7812506fe28544d68ac9158e114438f83fb1516082c2e883a5158219bc1e2940924fa2b1425085830aae1674882437f84522024887407f812e01fc02e812513f60c6422389eb13f20dfc4cd80cf07de0fec0ea8275139d0c664fc871f0ada1bbc227407f8632025c02e807f088e15b407581250426033c1f78363074625bc4b68ba7037e0fec38285cd165e0ea42e883a5173219bc27484eb0b2616342588495167e1bd43da43a9a0fe4b145cc8b9f0b3e022c25185211786217a1d1c09700ba01fc223856d06c60c6409280cf07de18541fd8b31074617441d28b9b0cde13a41e28593174a2cfc37083e6874741fc5cd808b19f50c6604b805d00fe04941bf8a630326299203fc125089e025c1dc805d019e025c03f8b4f0df63f340c08489075217441808b850e0a0f145be808b0a7e34c40e783a286033f34244805d078a0c645d38b9b0f3a14fc18043198ac60c6429f84bb17310ea62e98537094e174c29b8fcd091241fc18c8ba717360c043ce43199f9a12242b18319075245e218cc79d09760c060e7879e80ff017406783ef012e0c042e88319170625044a28b8517024adc1f381bf07f61c142ab859d031a1b8c3738b2500fe18fc2448f6316fa022c29f88571a623fc41d1c3d507450c6625f8ba7174a4adc0df83fb06321fb459885cb01162e846918b9a897f0fbc32a8ba307f6075413a8b2c8603421418084a797062e1495b907f258a19e2180d07f258a0c045d28b97173a1bb42d443018406171c2ce818d10aa0884370879b0f3e3fc441b863f0912416c18043b980ba0dfc53184a700ba14dc2a6854309dd076682c8a54824b025c0ec8ac7012e04940ec8aa9019e0ee41fa8a148773025c0ec8ac9024a11345548a7b063b0ee42c58ac50ab61c7c47a88f91462305c86381fb0b4a220425f87dd03c61bdc3a741d981ce049604b8125135a29ec0ec81d304aa2b24563820d088e15b460b886510ea1e9a106cac909e608cc3d341d9812e049453d89ad142a0c745648cf30419049609281d9012e12b65d38b0522ae16220b7cba7095a08cc9628b9e824b025c3e881d903a6095404b816f160e41fc962871f0ba62bfc0928b0082df07640e98255012e07f40dd816f088e15b430f879b1ece24b4254c61f0f4a223439092c5174105be0ec81d304aa025c042d07f258a02140b78b84810b07f429681bb0fda12a45a7808503022e6c11a8ba0895312a45d247ed8b3a063420acdaf0f3907e60fe8af883b307e412a809703b20c744fc41d9812e1f440fc82550ba2033c04b8cf303b2111c20a8799960e2e945c28557023110562238cf304e3411457c8b030aae115a0ecc3ef0ada113c3cc8b0703fa187c3a9879b0e3a3d9c0e1897112e608b44968107174207647ad41f9812e07e44fc831d14c507e606783ef012e07e45328a29133607f4262842283f3172420a81f903ee06041e081b704e22c1c4fd81fd04421e6c83f92c51ece20ac5cd8859174109c638f8271088e15b434c83c30f9909c622792010e3e09c4382883f15f11f5e454905e8fa71a643e6c9c113f627e44fb872f9632171471f43ad88c6295212bc72f1f4d086e7d190cd0949065e2ad8196819f0eb404b821b142a033c5548ac904ae1744228844d158e1c7c0c88ac50f9a094453d871f0202059c08390c68f9b174450a88f511f226b412a82130f9a18f456047cd8a7e022c4008d0f0f9a34c212bc097075a2b2410d8a15158e1e9c2e985370e3e16a412b4775935a28543ba87a7a58a2b0a3bac8f511f2378c2628ac103f618f239eca1515922aa43f98ab48437025c06783ad15522b242268ac707721744404858b158a086c56483b91012094c38f873d0eea2b0424992be8eeb094c4d688090a7e34dc933813b218d1cf6564871f097e431a2c5c5c50dd61dd21dcc71f0e0a478c83f92c5135a2b045618755020e12fc9278a7a875b033c0734247a33a091a067c097019e2b1c5d383ad23c60ee4213cb5b16090ee65318589037607f47df43ad819e025c5d38ac7071a27e418e8a630b16111c5c1865517462d3c37d83b907820eb421385d110020f145cc44279c5233f46ee8e170112109a32ac2030b8e0634543458b93f22b1c2b680eb037e19545d18b4f0df6060410e83a90f3d16265d1851b8b162d3a18ec097174e2b1c1bf8b0519e62e8c2e38223088e1f845c14223958e07f43d3411983fa173c2e48725212a1ea43db8d1b1052088c3e98738819f033c04b831d23c62d6c08c881f14c904665ad8551013209348228b5b0aa2093428d871f15fe1c140748b010232111c2b6872111023de49a9873c8a370f1458e851b088e15b4390888111163de43ac90450b1109362e48b0703fa09345d28b4f078a06045cd82210b3e4bc2126c1bb0b9e0dc40c690211e8240aa08cc4f517ae2d6c2a885c9089e040496a81670d260464126890d088a0faa2c4cb0116061aa4810858921d5146e38f85cd0aa2113c58e83eb06e22e045ce843d887a15e21f5c71f0b9a2be418c8b02863b033c04b83eb063a41fc2e992c50a6e13bc3eb89fb133627cc50189f5138233cc3828b190386128c4fb88950aae146a3ebc7d7088e15b43ed8b07174207f430f810f0f3644343a947db8e3e1c843b788810d523d9c82f8b008faf))) (q (q (ReplayFast.packedGroup 6 0x492c2c08ba30f1e405c5a74085845204cc12a820d045204cc12a80b1026608a45d3808514c902c60fe8133045205bc2628085084500068f1800080c30d9c329400180c200440a4824f00020704541400180c2004403f807d000226d456d836b0162117c9e4847515a61a84402931d23b61dfc567810712f5000600080610022046445089b6823301fc0a481ef0ba200042288061002201f41b5811909ea04340e280b71e924c7426f8fad069a1a8415d93c9152907160a485d10002114403f807d00c211340f781e9023213d4086836b038a084424784290856170c2c7855b26ad0846194832b2115071600888a1156504660588011023102c629e80b0829300042268061002201fc03e92c50ba614dc8188149150626d40588ad2829305240e0c12506d600440a6d377150905262e9853720fe4b14008807d0292033c4d489b71362128c38f845f0d521d044498895112e346c834882f0a3e16843058fed0dc21bac4fb8fcd0912133c360831a8293174c29b92c5002202c408cc8a115a902c61b5810f029a1de422d886680c3478c0008081089a40c4030408180ba2b1a030c001089a01745548a7b063a2b22000d1e300020184008807f0102093c20582ef27fa241448389ed009640c40088abd08a6241c4828adb0392449439f8243038a2a4a040c0610022000456d89b515060dac9f14061a3c600045638061206200045638061049e02042e3840b05de2e0c4b7896d13da0604101845313f22e9c9628b9f1bfa421a030c0810b8e01842238ba713f2088c582408199e62e8a030cba717061f845824001a3c602048188081088e000403f807d00c2004455280b1150901862b68ac9160e27ec11381c303fa187c1b1879b0f423d9c3bf892d045a053c5d081070a7e0182040ccf3000201fc040824f0392102c9fe82ef00960f0408c80111216242489282430b760844018806d27da027c38682a5152904660e4824f00fe25c44b99125048616ec108803100da4fb404f870d05762cc2040c07f00fa02042e881190f322b22040c081023300449408abf150a26dc104836b115d02069008ac9256e2c1c4fd8b85174a17240e181fd0aae08bc83f92c502321ea43d68b9b174214dc68d882f0efe043ca0e87390d6e0532000ccf323c6102c0008447010201fc0f3824f00fa227c2b686990f9a025c0a48a7b0e5e2b120a4c3630e3e1c840758753111607f43d187811602053c0a484f50a7e041c7a48afe8103111c81892c50ba614dc040889f135a15b404b8ac2810300442b687db0fa500060408000821b1434197850e8103093c1b8888f01021f8453d4081849e223c2e882708003043417783c100fe012c0c083d527fa113c20581c908a601f483f92c50ba614dc000837f0102042655d80111701020638f85c5010200441b58ab711da23c455c8413222a35348a286970d2a22643718819021102060128ab512862dfc892914504861e6c7414001804a0724229800103820044480873f224a020454841c5813e3d4a0e0c1d515890006114845300fa000400885c50aae009438f85cd00fa1c1482c8d4d0e7e224c44a88990dc61b9c7a88d1b20d23fb434a83e70d52087c2cd84a307d640948239103104a229c451848b0cb613c40e081c52145087e0e488fb043e2a321f5d05911263d442cd867704490f9e01281c9151e23f410f4225a0b2225483488930ff2226438286a90946042488185b1083900062e28453060a1c7c82c8893112e1edc3fc8d1b105e3fb434a83e7019e27d44d686a90946080c112852508320324000932e87cf171482c88931a36182c3718fed0d2a1a5c44a906911321c7c1f388f711e62b040848ac287cf416444987b70b8a3f021eac40b084a04361b8810d0fc20ee65818011150104361b8907f02190dc61b883a395f2004453c437f93d600444d54371911e086e8228ab4821b1f8408e810d024b270400889a2823b2bfc0088a7c821b223c08e41098b361c142ab85cd09461d548238825099a0434084865b03824c3208ec1eb14f5033e4f98011135d026e5208864812f1c7c43a878310c901fe04b809b00fe033c5648ac716b6478c53d8a1506ea0ea45ad8a7b088e15b434c811d1fda1694518411d96b6211453d409b80fe049412885d106fe033c04b837100ba12b402e84470ada02641f785c90136243458387210e3e22044458f790f46208441c821b1606156c5a786fb031221f422581810e062bfc3af821d0e360edc07287b5023a199458085e715bd086e0c6863f0442087424481fb01ca21442878515160216dc10d86a92231026e2e4805d01320fbc0fe81bb208a25c41c98ba5169e06240c083c1173608842cf879f1fe2076c04786c71662026c2224393837607f42e785570b3a063440682210f3e1edc7f8883703b60e4c31f437180fe049412885d106fe033c04b844f013201740808371160a25b45d38b83061e0ee45d14371889e040404c805d06e2243458383b907d50dc695b844f013201742e7837107461ef45d243a382020e8c4a18b8107732d3c22581a126710e8e2e483ef085a15e4232924b03ae1ea43d888811376226c7f6800b0d6a1d021bfc07f16b601fc04b812504a620d2092cff500ff01fc04b80cf07de04941bf8a1507460ea61fa8aa8874701fc04b83a3019e0fbc092837f142a26b45638ac90e3e) (ReplayFast.packedGroup 6 0xa111c011044503b601a80ec8797000494f402d800200b21e4c5e30e4d0f1600086748783093c887415182a216d21ddc0010da50e4e00083d086ef00041e6437580020f4a1b8c00107950ce600083c8865f0004943432b8b1e1d7a014c0290acd0ca624283ba863b000419c431b809613ea18cc00124f50c3e22384ca8603000493642a5800249aa147c12f004a4492138c72d125d09668c092a51add09361f085c284872a140088b06845f004455f422d8fea1d92115cba700222b6a114c29705c1089e2ab85c51051089639282030ff9088e1fc83f11421087e394934c843b017c507421195561594566420d8e3e1ca455e420b84122ad20edc01106d907565698011173d071658280111505061e940920082df1c7c074414d88b22d0a0a4d0890c3d039e87c90e0810b01bc7ad408391161e040a74081a3fa0d5a03fc7050ea9007e035806f1ebd000600f8083010200040088b5b150500065ad80810106004454280830022020400093df1415007e042844d01060204000807f01ce004400f8adb030e2a0a00fc0110292228448589091566451c00f8ad8829300444508a8481cf020c0088001143a28444c7887f143d021604180110102000403f808501ce0524223814d02de2b6c0c3c9b507f2151a0b7c8ff0022227c484801e829b2274008814d150505265a78181010a020c008807f00fa15d40a493df10b5052600889b71f620fe481340e7810a020c008807f00fa039c223889d02922b6c56b859d10850526008889f136e2b64552859d07f206fc8328f7081cf0214041801110c2020c042801100fe01f49ef89b715b2167400885751f620fe40df9064812f1a6450240858002020c008898f002228745518a1e8107020c56380e7010602140408426810f06fc043408581060204000807f00fa2c14531896f12da27e40428b83088e15b407581bf010e007c5d140878b3a06346d7821c810b27e4531807f010a05245d140858406298c03e81bf02dd020e040800100fe020c47a88f9142a29ec5648087010a2aa42268481158a007e442855b04261bdc31e875f003e1e2405d408796b629ea042c08315921c7c0408a7b0002285447c88f500fe021422382130ada1a6410585d1010e2b142ad8885169e0f1437b886d003e1d7c3c440878e0a06fc38f85cd0aae17142ce8fed11023de441e887921d612848578ac2810b113c0418ab5135a2b240008a1500fe01f40df9059112a3fc40428ac5169e0f140c08857158102165648ab520b222543f78ff11126346c3fc8705037e15d438f85cd11e623dc2ab85c50b3a021c4138fed0c16076c54d83ef0d2e1a5437086e30302063c0c18a8b04ea0f3c1b783ed082e19140338e388107039c0408085088e020c2b68e4b04b22c1a041c0850106000404084470ada025c109807f00fa061c4fd897106c603ac0df897303820f0c3b185b30a7e05bc5cd863d174907060c0818d169e2e920c3c4470ada185418c40979382095458380970eed0216042844f0106020403f807d16b6154457c9201160e061c24d9114836b27cc07489f481631aa48238819103641a440787b710d2456c8b54085810601fc0008085018202c495b844f00fa41fc2a683c504aa061c1bf91630369061e25f81bf20b2115c44a857d20dd021604280b180fe01f44fd8b85040606fc0b78149174902160408409089e09d404292b7000201fc03e80b10ba2061c1bf81b5227213d48b190f9021906d60df8b7f0a7a21e433c8895078a3fc45c081938b3a06340ed418784ea10240ea4149969e1bec0c0830081634adc83f92c50ba614dc0ea8678810b2be40ea8b06810702040008a2914ca064c000808114522d6c4cd8a6500fe01f42e48a550e3e232c1d681d91096224c1748a611a360ddc2ab90811fda115c37386950a6e150c2a68a5f044a2972040c081010602c40c380b1029206ec04080850106004403f807d27be2acc87e8ad900222acc1ff8909037602640c4845b15a211cc2cf90648163020c04080110002287439a8a1e810b020c04082290002095404280b1030f00445588adb07fe061a0a4c083089902c60008081002208a49ef88ad1565020e04180b10102020c08cc01110a62b6a058c1bb01020044058844727be0a3c55240b181020044058905d157d02c69ef8080810702040088001143a02040088001143e02c42238083141d02c60008081002214ea042c011143e263c5a492c514310206000807f010a02c4040805d155228545648481158a046450a88f911ea01f40c48ac10b3e435a08cc001142a2b242408ac5045209541fa877481630214000807f088e02c4563807d0ada1a6408c8ac90e3e15447fa815d146207ec2d285b110a23fb42c18ac3110249244158f7904560f7a08cc56d045226b412a8363258a174c2c18ac30a6e2042058c085088e000403f80b1023207f403f807d0292298c5d381bb0a362e8c0b7c59d209206346d741498aa202640fe822900fe01f42e4904514ca25c412681bb07262e940c48b4f173606042cf81b482331e1c4fc40b1845204cc12a856d01d641fc962801f23e607846ab810f09522e7a042c001089a02140588a15158e0dd44d640b1889a000403f807d01622e9c5328b8503761fb45d283c5169e2e6c0c0859f082902c62268229000201fc03e904514c62e0c0dd87e9061e)) (q (ReplayFast.packedGroup 6 0xc148a94651860a194223ec30508f9037e18280de8cab0c147e74645860a4bba23dc47b00a10a1618282848c830c1484c46318c6201422a3c54700a118f694780508c770c148654639a32e014224cc49900a118a697680508c3f0c1494945198a32014230ed23f00a1185692180508c170c149154609860a48d2303d20700a1180e18291328bff0c147c140e1860a03822f9c69b00a10cb6196805084ef09dc028427f84fe0142145c30505150c861908050864f0c9c028410382060142191c32300a10bde17b805085f70bec02842f585ea014217ec2fd00a103ee07d805084eb09d40284283860a0a0a181c30506050cee19d8050866b0cd402845e98d3a014213cc27900a10a06140805086630cc402842f9860a1a7a07bc0f700a103f607e805083bf0be4028405f83761c7c2ce83f9182e17fc009805f0f1e077a080c10100a1108e211805083bf0aa40ef45e78fd60c9622e919a851f0724203832503e6116c0ce828f0bc7371c01845cf8956171e2b3871a8b6b001c6408307187d16ce7868e75062a3afa2d4ce331bbe0c5470343898d160cda00ec01d071110fe00e843e87d700741f54423803a108a093c01d024d169600e8fb6883b007420e412b803a04aa123c01d048d062600e81888b4300743f1458b803a19022c4c01d2845092e00e824a85db00741764029803a00a2057c01d015d161e00e94288b0300743d9457f803a1aaa2bec01d0c79111600e844486570074195456f803a1d3a2b6c01d0cb9159e00e8fee863f007418f4565803a449a2aec01d2171156600e86288a93007458f4547803a26ca29dc01d0c7514b600e93e68a4b00748ec4523803a3fa228ec01d2261146e00e86388a33007492e44fb803a48f2255c01d2225121e00e91de889300742244485803a3e7a241c01d2029101600e8f5687ab00747aa4337803a1822018c01d00610cce2f992e6852739dc3538ec081bb00041c6881d01ba016414981c91f9a06ba149c81d01ba0054149917e820b0cec08242f385e6014206ec38d103a0f640bb80dd03550c463b58e7481bb0a4c40e4071803a1644038844901ba00c2149c1e31fed08f600e8599284608f47a7422d845a101213dd0a7051d092600888ee8433086410e851b00224d3c482421d92e20044484421980ba23d2103c26304be4a8c8c08050831f0ccc2ac805081b7007413180da8133347c74782b91c9d00be0978254803b026400e402b8e3e4842012c4c11a9500760158025003a00bc3038485258a3d6c1478254820b35bc028402b80560412086c311066e0142082c0250906121ca05402b805e00ac08284ab049e08644684105803a00ac0828603005e063c1c380250906121c2428543021a45d48c9418f804a007401581050aba121420584ab12563d6c0b8832d069a063c38687130b32078c1ba418f8e460aec27d4183927e0f52061c45f0e3e030a088c6af02e1030e35484a30e824e3c44b85b1105e147a02fc71f0b3a155c1fc85ff102a030c51890c700ce19140c1818f040e4ad41494051849215b4028845d154901460288a9f0a32277c2b6805f026623a447388e311ca478c5ad8a0f14ea06ec552871f087a1aa49ae8a990e824e3c3ff878f112e16c4103882f0a46147c088857f09462a740c4851d07f2408c7e18f5d03bd01462b6821d00be1464552936514ea15b4292869304f61a84028895b24921ffc43290930d92164c9b792710e36102454b427b89ea09ec02f45258ada017c2a5936514ea277c552853b1fea167c4e1815323b6151c7ad45198a322a7c2928a99154a15b42968a750a6e017c29d91e3141e167c02f91e3141e146454f852515322a942b6852d14ea277c849932d0a8f1284350938f0b5a44f229dc05f13b62a741298549141e1ebc9388403229a1a847a5451993be149454c8aa50e3e14b453a805f11d2239429c86a9153a1d040c491e31132147450787cb0aae16743a28519227914b6725805e8a4b017c2928a7504a24d944ed8539153d14962b6820913be017c8f18a0f109e2a9435e938e80bf15b4552889d13be1c7c02f8013141d0e2617f83888a3b15b40088aa08997132c267451b926a004447544fb8f9e2492278c9230022237a277cadf002229ca1f6c3ed1d9e3b5c35a8ed887db0fb435f86b91db50fb61f68ed0899f341c35e86c31e51132e35d86c51e4d10963b98eae87670ecc21244c58dee147225fce911d720a7c15482ab1cde34f48058ef88977197c33e907c895b07f4796918a89531a8416343fd82420ff2253c6652691113e2ce844e893717dc33287092565123e0c681bf2135122e35f8ec088eb0f647e4881c88e7028c94b43eb87d610fe7ab8449006210fc1c082ec88b7027c3e0445786ea05dc1b844198a7e10621fac3f52801114671786c51c610e163ea8384889f41643dc8894889b16fc287832d0a19111e282858687d7085c01383ea885b00841c3442b8386119c7f98b1888530aac67b43959ce20e547704427a3663f148d7442587623f4a211c33b066e0a043cb441d800219ea20cc3692211105e000856e882b01340258374882302348b342e986de0ba21ffc26504be0dc21fac70d1ff90fb63598ed287d70be420843e788120dd2112c5c904490f7e16885e887ab00048e643d3800249021e8c00124dd0f3e0009268879b18748d640038002) (q (ReplayFast.packedGroup 6 0x10c4fb89f90e3e1c142e6859d0aae06fc810878f1ef220f487584a10d4221e429a89f4836b010c4fc89fb0e3e06d2003c557135a27e43b589e513f61c7c45a800708164b1483f85d313ea27cc29b88790946166c44a913d20d227041e0807d208e0a3c32f89ce800f26b44fc89fb049e001a0dad2c520fe06d21e3c9fb135a080c4fc905911263de43db938b209227da093c1270bad0e3e046800a849b0044569934f15a90386070824c861317fc28a42d38182127400641ed871e4ac20d8c3fb008506b6693869f1d5d031e75e8d271d820b4c74040958d1619fc0c74057920a00444b640438e06266a01fc0690061001e8228124800b000400287130da2001c01f850b133900fe00286d10c66157c2ad86ff078e1cc2003c0050ab61b44319855f0dfe0f1c36885070e61001600387190da2001c02184dd05aa3eb40d8803f190e333400286c317ca142c669403f8da20b5426e8fad036200fc02b86c10d8a333a02bcc850d7e3222021c58d0a9a13a201fc50b0e61001e02186d10b7616e42af8561071628cc003803f0882097c2af80570cc6160202bc6d1007e156c8ee805b0c66097c06380fb0cc648dc1a7834b00f500fe1908323018d001e3688a330abe18cc2ff8667000e0254073803e800f001c3ba850b0611010e02b81ad14660c8c003855b0da2097c2af85810a164774021864d0869015e368858f0f0e1b442838057190106b6368805b04be15842ff81ad0eea07b464e8c8d17c6141c06a803108e60b3427341ad8da219041bb85ff00b6156c2b0858d0a1614141848007012a199c27480b703591e1e063871a886b00046408be318ae2f4465e80c9055210d20f6c1ed19011d9616686088e830004640473b86d20dac596473180021cc239bc2f500611c9e9688ac48da31534368403f997600fc64046fd800e0c265f1830919011b462db858d0a1a143c27284e30c160cb235cca610022286a34ac04b0061196e75287e51d7d1866165835488f311e450f42c5858a34222c8c6b90d8a3b1225bc56102ea3e9a096c4b7025a14ba03dc5910b1a158403d46058e1a4f02299c0c31551117e061805d1551104e1a0818e83f7117c60b87ff208106ee25085328187030c0088ab315621c7c2098a77043241fc3f08a31218e2a9c0fd81070afa3d1c5578aad00be2d2439340c380222acc55880c3154626a2061c0111556104c53b8ab30266030c35086a9155a04842a585330ba61284393859f0b41030e0088aab0186478c50840c380222acc558871f082629dc22f874111321f2c10c81bb271e15e499a873703f62a9c08381010c0a2ab429c80c28c0b3d6c4e185950b1a17a42b7447186c204040b344558e0a1bf2209c01108aa2ab49b289a906d6104c508801115661864558445596b600442098a11135246a455944138022104c556824f2589104e008841323c626a2209c24f0a7a40c436980111566416444b886b0d520dac36584550826226c403882f04320004558873b0d2a029423883ef20fe1b445558ec5068a0d2c855865b1d361efc74045c78c0a1d922d0c1c30f1111d622b847489970ffc26541dd87f2077223fc3ff0b8d0076131801c882314e42084335a73e0cc2073c26301cd00b60168218861b0c3419a4331a3020cc21ffc3ff04310cbe19782188857099436b83368423004410842eda5fa0bb2194c58d0651097600085a080bf16743c383f9085611fc12e805e8f131e242d685ab0a511e262e68705104e2d123c3ca310b5a20523c1d04513f11de65ca801115951dde02e8ac88eeb001c640830b19751dce086865d031d021627a80848ed70e3402e4545959e00445cc407b80f600c21ecc001103a0f648d881ae893b12742a2473580ba2b02391c06901b51b1e39186c71aae05146c946c7827e4eda20fc6c70016107c39a4765890a0eda39ac73519d90cee13b833a8e4f284412989a887131b1c0068735071233b2363c6c70e4d1d8e6a28d27062a34323afc4490885107e1c4841f00151d3e64385c28713107c3fd40e78c8e0e2205dc6250f91021604280e70175021603480848e9b47841da854e8e8b103438d40bf897a02fa39fc2b31a5d1cd609f813919c51b1e09e86c68e4f357c0a387f0857b0ebc39382bd1cb11cbe36b92608e4f0b0c1d747239c1a359c09b8d968e0700444c746ef833e00c2376c011143d126e2f5849a83bb1c140ee409b8a7a026c43a46e7831a15c441881b884d70bd49984039807209aa369caa700222d8a363c41f1abe04d46be43038d160c0a355c62d05f10ea62c085128447088c1d48a14899f154426745cf8c5a0cca267c5150a1e18b427b82f88997157c2e743ed87da132c36084ce8d4f159c7af46578cae0cda1dec3bd074e429a34fc2ad1d011a7644a87ef0649155637d837707660dd2182c3050aa90cce182874c83070c1419940518306014212cc30504b110fe21f805087d70fac028444d889a014234dd19300a116962d28050883b10740284447888e014234bc30525d1078618281e0832f0c140cb467d860a1c9a33dc30524510f9618283e48cf30c1480f458b860a162a176c2ed00a119de49f8050861f0c3c02843cb8796014218ec31d00a116062c080508aff15fc02844a5860a129233acb3300a1108618284208ce719cc02843c9860a0f221e2c3c500a1175618285d48cbb) (ReplayFast.packedGroup 6 0x48e20f6c00103d91f7600091d08fb700048e947d9800232d23eac0011c911f4e0008cb88fa3000474a47cf80023bf23e6c0011e051f2e0008d848f93000475147c180023af23dfc0011c591ef60008f048f73000478747b580023b123d9c0011e291ec60008f008f5f000471a47ad800239ca3d5c0011ce11e9e0008dde8f43000468647998002399a3cbc0011b7d1e2e0008eba8f13000477d478780023b823c1c0011b9d110600084408ef70004756476180023b02398c0011dd51bf60008eee8d9f0004740469f8002396a346c0011d7d188e0008e928c2300046c3460980023392302c0011ac917ee0008e748b6300046f444bb80023a22236c0011c0d110e0008cfe887700047744439800235e2209c0011a4d0f8e000844287bb000421d43d180023a921e7c0011d350e560008d2086db00047574331800234ca166c0011dcd0a7e0008d9c8523000435589630d021a0c37e85c2850b0004750830b1d5d09be34c8034848b000419841db80023c2a0ebc001042611a422041ab838e00c20c7c0011c5d05b600083310a12063a0a8ca8b058e2cc209fc001072a3732086c0011c3904160008c2c81fb00047eb40f58b3612ea078c21908160ffa048cb4f23b9019600091c71d820a7c73b403f80021a3201ac001006a00fc0038011136e26d40488065134a117477f871f1e2e0d14761818f086a09d49a680c280cb00fc01a800700020d9c76140478002014c078403f80ca00040488f171d863c340a28d8b027e36a40a38d451c660d3c1e3803f009200d423e8369087214fc78980f50472091487a815109be0b6478480471cf103d600080d123e60d1c83b818f09be17ea078c347031d03b6000818e81cf0154301409180023b0c03286bd1e19019629b83d0808b12f41374035800200d478b8ec3008a041435e86111e1901163c38035008a0d540008ec3006a3c5c35e869f1e1a0244062878300c9031630483208123000478682d90c2201963c383cf02c90116000803501221a7a01ac001006a3a5c022806501230b340008cbb0c0901960008f131d8600d474b85b106821e2c0864045800200d42098e96806b000401a8e32806f05ec0b98376806b00043c4803702c204140868035068a3bfc1f183dd1dc63bb41d38284806b000401b81611b16058c6a280351d860aa43c38da9018a0434082878900ca04cc02280f5012212f40e9877b05ae09d407e8eed03ae3744073836d0fb203c40b681aa81cf000423640458ec21d9c14887df03b603b201bc0010f12191c1e38787197600dc0b38105021a0134305900b0bf6189c345838d097a02cc04e84d909be039c2b384850d9e166402282f50aba45fa01bc101006e00040c783451dfe1e241ee8730845b188c215403780023b0c0ae8d4505521e243c38da900ca04cc14585d5071a3bb41b087971ba2075c01b822d01211e5e00083b127251e260008e3300023c4c3cb8d451d86058c3c4446d88da0d1477f479780023b0c3c3807d1c661e5c2a881668f2f00043c5c1610f131b14786478780021e1c00085b102a604347868ec3068e1af478b478782b638ca3c1c1631c651cc638c8eec8b63000471944518002114228fd03106fe093c00889b7114a4b1483f85d31362033c29b86a9213a128c44b882f0a3e16c40528903134a06c422f45b5800247021c8c0010721034e00080d501a616d41b9458f84c2376c15d84f08adf163c2b74729800232da141c0010f56367201dc0010516190478391731e26014c141829d1d821cc478587830e52054c0ae8da70722350c01d861723ce03d23c1c00122e60a2c7898ec106161e4c753473180020a2c8b98f131d820c2c75387310f251dc60008e308e63000414581611c611ca6000828b22e6381c71886c11c65024e00080928bb300042ec45a9800216a2390c00102090af6000810c808b00046e88f19008a3c22105c2bd041500fe02480d1007d1c0e16a87e68dff150c27a8fad20ee45cc28746ef9d7e1dc476246d18d0a0be21c5c38b070e077c13f803088cf2b242338a7a860b0c140824025804a352478d84c71e3d00960128d4709923c72012c4c300491afe16a867a89171afc361848a8d7f3c2c3608ebe8d3f3b0c78986bb1e2d177e6c485df1d81199e3c58e068caf41fc7cc44398d7e1b1476144379f7210e41b940df8b8216ec21b80de8c1b116c0d24571809a187a2b7c58d0abe195a29ad2b70e522e0a105cd3923d6342a0fcc20b040607e2105c20b14f506960d286ee85470a8c69d428b80a6189c14544e78c4a183219dc33b1f59105e0e4846a867719bc7cc40fd81fa0cea00ec001042611a420b801d088109361268ac2893b15742b2428585ae0a12239c559039910d61b18361000d0f361b38369000d0f1e12f8263031d06d60ea85390a8904ae29e8a7e80a314f429f8b94800f27ec4d680070f062702003c12b13ee001c02841b1849e0a3a028c12b13ee27ec02881b4825706c46798043025606d20d8c05d135904ae4fd844b0a4e156c45a89f90e3e0f1c4f582130ba22d3c2be81a113e603a44fa856f02560f32028c24f0ac610d40d889cf07de010c4d6818d0b3a155c4fc876b13ca06fc23987b71ea2346c3ce85710e4227ac37082750c2a0dd422b837d25ea0142239c71f0e0a1734449881721d621e425086a102e227d221ac9ad049e))))) (q (q (q (ReplayFast.packedGroup 6 0x58403981ad0d8608c2039c5e30566063c0ae802f0dca1c3403980052781178e017818f02ba0ad401a81610e32122a15cc6b70f710ace0c7802f02ba0aca15ac94f05671a4438c82b50566104c15c869e85670afc15987a0856b0cc43cc82b506d9063e017846d031e253c3d385e3056d063e23680350e6a110c0af86c3031d178e15985e28e6b11b4017873185860afc3b885e38e320432092c1c90249171626187ac8b5f1d5c3e842af85820abc36744bb8e620db415584ba8a3f1c640fb44af8fa61b043a04231887608c4687439d898e1f02032c0650faa1f4215bc7a7056e1dc21bfc18f0f7e13043b842cd8d1a1d8426087c0839b1adc3598760824b07342f1411d8bc20db41ce869e8147028c04b40c3895e025a021c1870599001e003801100860dfc4db811d0a3e030a08ec04306fe00442d789b681871f8409240438022010c38289b6808700444db8043002211746aa871f1369010e00889b707f20fc402180c319e627dc4da85c502391a7614080ec8d1f0d1c12246159602004453f45e79de60a8474c457995aa00445d04545849e174a277c4130f420c1c1ca449990920b84017447186fa1d7a0d2c19f034a16947c54465878e142c10343ab86fa0f721ccc55b000a3e621c8c2f5057902ce0598096851b1b5436e837684630ab415f8e84843f0e44108c4eb012d082655c801116fd07761048230816f02dc04b4191a0fe025a0c5cb571c11061627a8fdd012d033e15d802e8183197c3b8409b8ba2003204bc097030a00445684097830a00442a2809708ba3db444d88070136285c6798533229e478c1b580ce813715140c28f6d1136201c22e8097043e03049a7931120460dbc061802f0df6102430a4097830a15140088acd0b8a025c04d8a170422102c10f925b11f6062c0c8802f0cee116c2d241918a8a0e640c2411d812e3db444d880708ba281481181dc813706140088acd0a8a1c7c10f818b0322030c146811d01820dbc6fb8469259646843bc8499019e041c04d428d830a0044566805f0a89087e0c28011159e08341d58a17043e06140088ab711f60844052802f03621194146811c88cb061400891e3135d087e0c28011041a0eac50b8cf3043e14ca1d5d3cf0309087e0c28011043e2ada169c71d06de1fea0eec6930c5200ba0c5c18b023a06140088acf03ba4ddc50b836b04a626ba0c5c18500222b3c38f824f0315087e10f818483174f3c50b402b8af2119401541858bce11c457f8b9912b213bc4f9873517361c141d58a5d0d3a1a3c5be82130d360bcc33a82710dba06142e883c5048d061633a85bd030a01441698409095619dc13a818a8d1f2b04101905911263de4347469d88e22bfc5cc8ac108a611a485b8b7d11263de4101868f8f6e4e2c8248b9687572e6c39a847115fe2b045cc903105de2df40c083aa8bcf2e64560847115fe01745cd871f09de179c9938a5d110240c47bc905916f9179e4f98b99078606040c68b4f172d13be2388b5b15fd11c65cc8b9b208a2b021b0c409031309d4172415188ba0fe40df85e681833db41fc81bf0d3900be060854d06c203040c48011165e1dac590871f02a200bc5958d99165a1aa443c8893112a3d447f88365837e155c2ce863f032640cc882402f818205440e984ef20fe00bc7a340c183120044277847102a2074c06089cf06ca0034278c5d1088511c6594853f139d05460c48011146a05440c48361002241fc1278adf09e20624008907f049e2b7c40a931c82a306240088a3502a206240088b2f0ba60d840c48011049e11c20a8c189002228d40c4801106c22cbc3b58b2119e62cb438f854316561aa459484ef139e054438281eb15be231c3478b24902b1a840a844f196561aa40a844ef86c206240088b2f0aa2174c1288471a08a2b7a1b0c18900222cc20c4ca951516062440a8361148e478c506418994e620549b2818886c32a2c40a818906c204842a591e3163a040489c84f5112211c20c4c81515262a5438f8a8b09e22a3c2a891e30ba6283412884ef087a2a24074805f151a0624548481595262a54545888726ed2046346841309861f02407c049009a1c823eac0650d9e0adc3ea442d8a7a2b0a1dfc46b030e0efa14dc42d0535203617a8244900b0b7c401c34101d90f9e13a83e6822312d4088445986ea3f341ae41f5838e06740fa40cb88b2032a400c94f01251bbe25584a70ace171a000c0010ddd122e000848a860b000418246678002199a2efc0010bbd0f1e00083c68b2300042c847fb80024f4a32dc0010cb5031e00080c6835b00040d64095800202523bac0010ee91a2600086888ec700043b14475800211d23b9c0010ee51d7e000875e8b6700042d94675800219d2149c00105250c460008310840f0004103425980020962212c001084910fe000843e87d700041f544238002108a34dc0010d351fd600093b8884f000421344478002111a138c00104e11d5e00087568f8700043e1476980021da2372c0010dc91a4600086908e23000438846e980021ba23f9c00124ad0bb600082ec8ce7000433945e18002178218bc001062d0efe00083be86bb00041ae433580020cd23f8c00126b5176e00085da84e7000413947eb800238da318c0010c6114ee000853a8fd3000477247e78002207231cc0010c711f960008f968fc7000497e47df8002) (ReplayFast.packedGroup 6 0xbc09180ae829704640088a63037e015c36486930c5200bc1fd90210afa2e8a00ac119002208ac0c580070fae07148188a6308d214f435480eb086a00540eb871d10f203a444b80970efe21ac0a5814f0d96041c03e865915ba153483d40158232001c07587d7038a11a435480151e7211f41a38d80802b0bfc08c800701d600443eb81c52062298c0df846904261c1429e86a900ae127400a887901d2225c04b877f10d6052c0a786cb020e01f432c81bd15b90056109846905fe015c24e80150232001c0758271002240c4531853d0b9616ac38e87fb06fa06d404b84a30a42167c42f41b5800e02bc2a6802f190a35f40448ce9086e06d20c5c22b0d5204640c5825103c1062e08c80110316478c531418b84561aa408c818b2596078616381c48317004429a80e9032105466cc80968233062c115815103aa04645638057169207148d48e01143a0fdc1f8802f051e14ca0c5c00702323fd20a8d2c5023308ac563845d023205440c5802f20461ffc7bc8c1708aa071451181d48333094c003418b84561c14563845d0b9a0464129824f000e0714119836b03862d1460b81d50ffe4dfc23b809707e214fc2998cf315ae155c2cd88270942174427a917503150546115811925ba093c0e2411982322af450e81bf158e08ac382820d2032004c0e2825106d6001a08cca1d037e2b1c1fc8119038a11a40a886750d361c741b7822b064a1fbc2a041518232071450e8ac704260944003835f0456004c169815082332b1c08c8a1c814b004453c80a5048505563e687ab072e1e1a0a3c2f700ed042e25d82af0b5e1d8207fc337080a11c2069c7e3087d01de0a380950c0209140aa8077254215b203bc16d012a034c03b85db0b221f6a03bc0d3005e051c0b6815501da1a0434180950c02091428c811b243e0d54073800f00ee1c3c2748599012e16ec0cc865f0e9d034e2fe86010bea17b407686710b0205540a380ed0d020254300824501a6142c2b680ff20fe042c90f866c82ab03b43008021003215840aa84491f7905562b080ed0d021a0c0aa919508d505561228147012a0d5c0aa81530ba50736204833882c30ce438a8392828f03b412286810be6034c0f0804681f303b406382f681cf0b94017820b058a0ebc39f8d1081a3004450540cf85be033a063c72101da03443b180d5018e0782068c07d008d031e0ae85a8804b00941084073839a00d2031cecb098e3b3a023c161008e142c063804702c2039c031821f0c421b4406880970cde01ca073c04702c214240b0821f0eca011c31680c70ba6054c4b1833306a9034640884ef0bb60b5c26183070f59031e0b08063043e19f40238621000e1a24068843510221d042368097257e129411c813080c7011c2848160808f03e40a3816100c6039c0638765073a025c2a68046828f011c283816081f303e421a40e780c603e40b087930ee9031e0b0806300a603e432e87930c06035c01a8161008e141c18a80f9000e0a0c09d8063018e0a2c2ea82850d9e189c1e380e7051a13ec1aa40e787620ad2063c363018d018e07c800706c603b403183410f6a00d407386b30525039e07c81610cfa018c073829d2441039e023816101f2018c3b180ed01aa19e43cb80350d3e141c3e0802f05a210941cd93150f761db424887130fe5018e0b0804701f203b428380d50ec6001c01f8063012e022c1ce8679005e0b7420685770e2e1fcc35c4063807e1264337802e808f03e4003803502c21a2406880630cba180c3b9876300aa011c0a387c10f6a185c19f880b007e136c367406381ce12f40b080f9000e1a2406880350d1a00342d9835b061619e41e88783068e1ee419f862300c64bfc3e287670f8e1acc21d85d503b5039e0b080f9000e1a24068809701ce19742d940e781f2039c00381610d1203440a381b58cba1d8a073c0070d120584073881081f300d40b08551072a478c0c7848b0c8e03fc07c83030c4a4f1c0da828b01da025418283450b16121c21341b5806a122c0c78699078e11141e481b50d1a0c2c1fe83d0860700d42a8848b072a0c0a1fec68b20690e562a8816100e600d4337848a862b104c18583948607025c01a881106061b0c0064303806a025c4088315060617142d9430382c2025c01a881106160b5c06a8073078e17541458627031e1a2c377830285af1f2426183d082c305842a882d7057a00d40b08167068e063a16bc56b0b4609140b0820702ce176426785ff00b6190416b85df1f3219543408555096e0ff22efc4cf0b461764122866f0bfd133e2d18161099e09122ecc5a3048a177c32d85cf0d8a00022d1c3d70ad6087c31586d08ad715440b043d78d0a19520b0c007028a05841e7c5370ba20c04171c1410c0905861b184128077058401d82e309320cb401a86c10ba21dc2171c00706c6058628380c6807705540b0807305c20b8c1e783d70812014c30f803b0d8200d21ebc16108d90f3e190832d006a0f5c3b086cf079e4fcc14f43d78d821dc20e6c1cd0f6a1b043d9439d88260e743b04145828a0f5c346814308710f5e0a381410c210516209800d028a182215ccd291af604d46cf416982d21b1c00342b587ae1dea0b2c1650b46001a159c56b0f79099e2c6850b09c508c640085d8831f063c36186b50f69063e15c868c80e70acc0c7815d005e178c13382b5006a)) (q (ReplayFast.packedGroup 6 0x150c0744007956a1dac36985c9000e02bc0fe86e10df6123c08441fd956a001c02f8209001a1dac369822b0e3e02bc0e981fd1f9a04240c683c3041609542048275041b105422c420b956a001c02f8209001a07f47e68109015e06343b586d3041602bc55a800700be082400681fd1f9a04242ce855704561c7c16384a101860bc4882420b815e074c0a187190e1a00bc20a80b923921e441fd8c0e841302bc0e9853f0a7a0824102c5d309ea030c867816a83fb12242e48007015e06fc0fe81090b3a06347d0819283fb02bc0e9805f037a013c3b586d304561c7c5a7818107860ad40eac2550266102413a806d019d06f602791dd050604cc386801e80bf08ac00a830b0ba609441d1821b015e08ac00a805f02120c2c2e982510746001c0ea820b040a1b4c37d8fcd056a167c0de405f8616174c12883a3002a08ac05781d300be086a003c22b015e01f40fe8109041a001c3698481002908360578089005e022c0fe810900fa011c0a1820d002a1d2c1b086d2841b08ac55a836b156a02bc009c20d002507f603e80af03fa08e603e808b027a0ad47e68713042107f600a822b03aa082c057800706161b4c2e9876b04a22ad410283a2836301b405e40af845608e41cd8705015e04f42a283a3030e08cc10480c302e23d6c35081070e863cf49d540af847202bc2a280af04720e6c23581870a7e1e22057c2390736150c10480af03622d241d141b1815e08e42a1820903fa0e6c70083f707e200bc0d886d2815f150c104853704722ad40fe839b0fae2be40e4824f015e042400a859b0ed645143698819036210440174127811a14fc04d411f8f22166405e82ac80c319fc3224007800e0e6c11c822b075e2aec37d8fcd041a0ad407483af000e2aec1158ab503fa0c2c2e98251074613cc1068b4f035206841cd8239023e049c01786a1080601821d7c30b03fa001c0088b81169e054c00a85c903020e6c11c85d302ce094407283a3030e12b20a9c1170236120a08fc047073608e420481890286040419480e8800f001c115811f074607e41cb81530616089e023810102cd054e1cd8239156a1734083815302b643043d480150a6a3d44113863f09da1224287411f808e094408f810102c9001e1cd822b002208e402f83a304a2047c003820d02820c1c074c0e90411017e115823900be00521cec6a103090e6e18581990ba50e5e18585d2872b18bc169438b84a616621b2c281054218d21afc249058d0d6e2ae803104a64482194c3070242059a192c0c3012d0c56061852e8293425423081490f5209d43db87f90c6104ce099917a817b04cc05e431382661e3205cc133017104c6099813084ab04cc1ed416b82660952003c16b000d02a60548006816b02d4003409d813a001a059c0b3000d040608080068617154400343078a96001a0adc15b000d054e0a9800682b30564003416382c6001a0afc15f000d029e053800682430484003411f823e001a128c251000d046e08d8006822b045400340f781ee001a0aec15d000d045e08b800682af055c003430584c60e2a181c38d07b108c6118866685ff1c1c2e342f784be163a16bc01908e502f625e80bc85a712f424f409789d2025a163c4e3012d0b1627280968573137404b42b58926025a157c497012d02a60548096855b135404b42a389a6025a05ac0b5012d0a8624a80968527198c04b428b89b2025a142c669012d0a0e26f809684cf138404b409d813a025a050c0a1012d02b6056809684a712cc04b42498962025a121c219066d03460688a28847329540088a12846f297c0088a18845f1bb4532422b845e2e12105c941002223b20fec249128507864af801111f907564a2801111e102c629e80b0838b0f1c21141bd87f23db40df89d883770bcc1f141438cde025a0a0c0970aa6001a04cc0990282344c1568e6c82830a84151413d8a9a025a09cc13d19ce04e4678413d827a050c6ae41359b56363c09a8d48826f0ae409b813b0282357209bcce7026e33c20dac48b0069062e20f816782ce001a06dc2bd01b6059207ec0fd0f05052e2f38e7c80a3099c0a58096800b182c2c680051bca14bc04b814b06be0144394414b8b7616e46418c8509821d3a08cc5b70732143207ac05b08923e9a031c4eb012e03d408c80631a59046626084c91a5503d627580f5012d044e3e587ad06261f02042c237010903d67678d2f09863b32071c0570e41021611c823b07a9015e3058046802b015c04281c522c60052042c085002b00540ea408580ae08ac08c84a92639015e04b811900220214531859f002a075402b9365038a152c1158121058e168435081ba810b00540ea811300af08ac04281c50fc2046404281c503fa00540ea809704561734008805717064b1412a870503862d1416385290d4216ac38e817109420ca441380e30b362e8a057ccf300b9021608c8011012e001c29f801503aa001c04b85430a8a298c0428fe4802b046402e81190456062c00380110fae071429e8057002a2e0c29a905908c6224c44a8f511fe202bc679854503622e8c2a6802f012e1df407a40af84561aa408c801114c603a404b854d06ca36645d14015823208ac0c5800700221f5c0e2853d0d52145c02b9031042611a45318271002a1a6c179867506fa0dec38e887901d2225444b80971fe221ac0a583cd0102) (q (ReplayFast.packedGroup 6 0x2204072414f85120054016822b0372021c2ab813d0b9200441238007256e080c0a790490442232413382b3037d053e09e85c900221e6c3d2888d0e721a4c83b850d006613b42e58224810f004402380eb00fa053c38f808714c9053e023807d06c603ac09e8011264e0f0c445818d0f02099c0a74247842604f403082470be617a417f846905d9091e8d1850d0fbe13dc296828506c908ae15a8fcc837304f400a801112ce2e94097871f173a14f435488790ede224c44b88990f6e346c43580e5000e084c23486750d3616f40dc82f3045619dc349873b0d91039638f85cd027a1724101916b1fda1f64072869325c62102016c13d002a0a24370802d048e001c392909f11023de4097829a854f0ad42bb429b80221bec01988791749091e09e80150512084c37c86f50e161c4c23481eb04e21a6431d8034805b1b8409e80150512158c37c86f50e2a1c2c389802d037e06343738e43000e07ae10984690cea0bb42dc8061049203cc157830f039f02e404b41bf827a00542e48289002208bc133812f0e3e08dc43c86a911261dbc68d909f0e66001c7a28693042619d434d8fbb03730dec2bf41938aba3ce41ea80a306b502c614480110ba6150c01982890322174c00a853f002202c45a78939089606040c988c9045e091c2298f451bfa4e2a0c9c4890322022c0e784430f3e09540dc80e784ea111a058c53f051207ac04580b10cb2197c0178409005a064c38f86a90ede09d40a3920b01ce121420a81d4832717240088ba5037e06343f6909b000e1b849268fe08163022c2cf84a30a7e004426888230eba02c40c98ba4816314fc251859f0116134440c80b1053629020f5c01114c208bc382871f03d61d5414dc661000d0a2612785d30512097c131816c851f02840184289849e0a3c062427385e6001a133c53d0a7e297c097c12f00250996046809a84371694406420183960e2a0ffd0450029064e0df8192832f065c1848720832f054412286850caa0544032869724310546316867a819b0bd41e54067802613d40968132806708dc02e8b9f02722c040948ba112be1c7c10d8007042611a4138803307de099434c83c3006a0604355863b06e900ce09c8b010436001c1098ba10e3e04a40198699078600d40c68197173900ce066820103fe16b44af821b000e06fc5d0870502722c042348213025217344ae896105e619d434d83ab0b7216f41b7837b0afe19dc1158b2b0b02022431b8709046200cc2258b9d0b3a41440c9885d0c361b8c3c790071ef220f41f490eb00ce4522066c95f0436001c0df8ba10e0a1c7c09c8b0102521d4c06690eb112a3fc41329021200205445ce426588d21a6c1bd821307f600bc11ec57f0ced03365d086a50d46086c0038139160211a4094871f0ea61a6c1bd86750b7a16e417983ab12be06fc10985c90b9a25744b0857f0cee2cac04483fb0456160438482310066112c5ce855720a2064c42e861b0dc61e3c3ca8f7315d21ff43bf8419019a1e12118c469042615941238595047908ae18e83b30619086e5d090590406224c7bc87b7271641245ce412984a20e5a092c05d0436102c4af824f078204a4177804b024a0284205895f0346086c12783c102524fc414780bd0b762cac3c8870d0181086e5808139974241145cf41298816093c094812307820bbc1048694826b04e409a420b82d6445c04b41fd8c9e15ea0e6c26504be073410c41d18492025a0b4c53f0e51057e02a853a82b33e1c098411588da0b8c221410d828600ba084c0ed0a160912079c2530f22025a05dc0bb012103a606a8312818b00bc059c46d0e620314084829d088602cc07682bd0c4e03a40af80f306d201ac61383f481d303a40fe80b3021a37bc70882a71c4903a60fe810d08da1b0c6f582a71c4102ce14e80b3129e086a059c46d0212110c0628245009a081c310810d053a0da40fe820b02b2183c323867f02d215a42b38069051602cc2cc8115045603a208ac17b006204540e84159821a0da40ac8231054e37c435e8dea84634c0c713415988860314086815906a9082e1058c228457183c1a78168818b0314221810d0b620aa423640c5818a086e08687f4818b04340fe80c51846309c105c2a718550316084829d009a402c0fe8627018a082c104860b0ad217dc32491770f220794182822a8417042414e8fb5017d0316084829d018a0134313826702d21c8c10d81730415086e084900b03fa013414e80c504ce05a4391821b02f608ae389837684370424313820b82120a741fa4209833a153a0fec719021105963c880be821b042490d81fd08d9042623682b700a7043414e80530412082c4a7862d021208c419f86bf02c9042619181088417082402985f106960d040744209841211b2029c46d021a0a741d3820b04360134210929d00a5082e1d3822b26f5014e08683a7053a014c15e82f30709014e14e810d074e11b402982890bd6082c115821b84360b0c214422b8bde17ac14d421b9bda0aa4681420b88da0a7490c82098b620aac3b8410d88da04341608770821303a4236810903fb110c15f82c3021a04141ef87708213486c3b8834b0d761eba074c27307ba001a057c6f30ae60ea2030c29306bd017e2a184f500c2270a009c4f50629001e11580af00be001c008836b0025001e00a822b0e3e001c11580af027a) (ReplayFast.packedGroup 6 0x3456440b1801a29ea056c00103b61aec3dc40a7829e001a043c38902cd01761378014805b00e432381b48023197c1b48760801b0174016800d00220d8c00ec53f060100460068047005a03ac00e8011032204f40b58363054a10e429e865100260492007c0ad051d0036016801d001a06440b5813d001e050c389870d05260a1401780f106d2021c17983b70a5a10141e2858109ee19cc0a3850d0a920464047c2a30b31003e016801d001a06440b5840b027a0bdc047802f014e0bcc1e280a1001e16341638399021102862ca81e7012d003e92d840b011e003c15d82b10502028422485a500620cac27c811f0a1d003e957800f0142025a053c02d001a00740c8816b0816023c0178369010d023e05b8188810f061c235878a8067159c100400d801a00cc49c405f803e04ca019c00d005a007401981a702d6174c073802d005e0234006801d0066069c0b5808e80672d3c006c01d0066004402f8a29121a00340178275080e051c5838015010e19ac25586650a5a1bd400382e906e1021e486840700f2068c0ce8275028e0b94905809f090a00c423f82f50bde107203cc275028e0f9c37a825d0956482a006c0150cbe00b429f8011003a017c581859b006628a4583800d10ca21bc7bc882108224c7c09284a10b0a1d44875400d803a0044583802d06d2197c046829d0a7e00cc51486cd0d961a4c35481250a86270c89c800d020602f202fc02d002214fc0ff821d174a166c00a80790272150c0889139010e00bc046800d017a040c02f4087802a00b413a8149028e001c29685e90c5101e6019801103fe2994205821d005a14fc0e184a3226e043c8dc882d0e0241a4208802f04ea052403c8147000e48342964033805a00740e9816b0022021c9628033003a005400880a702de2c1a053c02d00221f5c0e08234811f09542214087803a00b40e9808382d6064201cc18f006900b601c80a7094614e40418101061600b400382f30cee18741e2802f0cbe021c04782d2810f040417982bd0d2609141e28673040e1d24287844d010e13b427c81bb0eb60dec35080310532046c1aa408f810624e423285270896029c0808397033202c4339808e8163020c49c8465169e02a6080830b016100b6053808302020c2c1cb81990ce6081c054802d08962d3c04780b182a6059a047c5670df6007c29280cd017d00b60418101007202a42e580a70a72023c185802d05a6013c0b340a98bd617bc2f481c4811f080c207830b0022143c28a801509da1a4c2e492b70e721f648c4402d810600741cb81990072029c29c830b071a041c0ab80b1001a02a40478489005e09d401640a7810604041858039072e066400e80a70242001c0b381070162081c0b080a90912039428a416182a60a9a058c011145208bc0588f3d03b902a605483b9031a18fc41d87a50f3a0052054c43d2182204c0544121814e020c080830b02420a8423281010ce614b414981d082430b143a4850f042209242df84f7050a1f7c29640a78106040418580a70a2a0a0c0da40a98022299431f8ba4814f00542e480830be617a43498101072e081c04e80a902ae00e40cc801d0022029c4b180e5089203fc9988249006215841bd83e307ba1c7422987391102159c7b38f790b3206dc7cd8879160d039600a85c90d26004400381f90e4a1ce4440888b1ef21e8c3ce8181054e02c48248ba5087a2c0a058c011145217e411740a7802a1724349808302020074008824505ce0bcc00381f90e4a1ce4440888b0fee1e8c20d879d06de06040b04083861600e41cb8047002a057434c8035010614e405a8197005d020e2da89630cb5017e27a908b0bd2143c02782d280730e5c0cc8011007208bc00e883280730e5c0cc801d002200e4053805f0162243409083070026040489c8167088a0334041405f860e011c0ab815d00be14c2058c3070162001c5a781a903421bec7e6812105e6039423285d70d5a1abc29640e5a5ee1a72058c0150b922d3c0c0801d081e061c21740a7872e0664008803280730e5c0cc801100660c1c0908039044e04841838013072e057414e83070332020a043c2070c3a06ec1be8336810744e427a908f017d00e60908307072e00bc01c80a702ba02d429884f52116017c28785e905a500e60908307044d00b602380110bf620447d48038803b04a414480b1005a14fc0728015005a14fc04380830512102400e81cd04ea0f9c37a81b907a6051c28d8019095607520dcc21308de11a411e4083808e03ac1b191a700fa020a00ec087005a005414481811c86001c00e91c90372011c025813283730a2400a80870302390c003801d03720ed40a7c4690d35021e016853f002a1724058828900221b84043814f030206fc00392b704061e74072879b0f4a102413a87f7111a0dc439c836f0d26106c17380ec837f0a24058802d029e1b84043853f003a03940dcc40904ea115c97a8676829f1b84043853f07ce0396017825504c9021e29f83630549007600a855b0896149c5a7818103420074043871d0785021e1098469003a0bcc3f1857f0b7a0cac118402d805a08ac09e8015051206e4043814f09120a84072821308d219d413887e30e5610142b3829303d5039600880e50f361e7c7bc88370c7e076411740e5800e080c09e8011209208bc133812f075a41640198dfd1132)))) (q (q (ReplayFast.packedGroup 6 0xc94079808500870654000c0ad00021b1435e87b2805b174c02181570c6600ac7d680b5005a3d6c381845f004e04e40a78539087500b6319805b00563eb402180b505a6174c0ae81570e060b2c16c825f0b261c6c379802d064616043278354808700ac7d680270732010c0a1833b0e1a19943898101235e01c401081730b320ca42bd4043808604041944043808603dc08b818a8087174c128802b1f5a18cc02d802704be010c04b82d30202062c04685670e0e17cc016408d9ebe4d9c09c8fd30e2a1bcc25385811d6d010e2e98251005618cc02d845f0732097c2c9804300fa062c1a78f8707da13fc0a7846b08923ef429182490a7202b2021c5d304a200ac7d6863300b6009c1cc804300fa062a021c5931f0e023425380d30272010a046c25f059202340c3808f86321e2c36287ce811b0fac327863c80fb0cb40da407180b618cc7e982d28077174401d834d0dd100f62cc85c308660602019c6890201009e02d802b1f5a0e641cd840d004e0ad405b8191027a050c1e08325012e02841058593036601c40ba9351032a1b547d383ec804f0e6c319805b05a600f42e980271fa607a4019832d028900ce01e85d30c66016c16980271fa607a41cd825f034a0e640da870d1f0e1a22013c63300b600f4169802b1f5a0e642b98713036a44443798545081a0e6c12f89630be61604013811108be47840a7831706d602c40b782330eed009e01381c70d4e09b432784b502620d52016c02d0066144201ec63300b60b4c0158fad0a0a141c01e85730ba2103412f854f0722147201ec40d04be3f4c0cf85d10c1a116c06d82d9057a0bf423f403389ee090a015c63300b609d403e809d05a604f432b92ab007a00cc1cc870f0e3203cc01583a704be05ac1de808504f600c42d2826a8057001c094802f002a00ac1b380a52842213c117407d807a00cc003827500fa0234094802f002a00ac1b380a908060344a10822e8057039405880cd0056023a054c36706d900ae01580c30ea1023601e807d04ea00bc15a8033000e0234048c0e501ce113c066408d84ea00bc1b4808d019608ba046c40306d901f6319805b007a00cc13a839900fa15a4326864b0c8e19240b88165005e005404880bb011a13c2048c0070252023c1b381ac811f0394058811f0056033203ec63300b60b4c37d803d04ea00bc32f807d04aa4c8203ec07d04ea016c01e8101061600bc0c580bf00da042a03ec2750c66016c169802f1fa600f412f80a902a6197c9904071811e1c6a01ec63300b601c401e863300660e6412f82b903220ab4141854503de1d1c0f4870900fa0a342c083370d0e0fb203ec25f0e160ddc36d8581066e13dc2e1851101f605f201ec03304ea024409a807d032204f405080970b265014954803c826b016c319807100b605041cd839904be04f42f2840b280a046c23581f50396152409a8f61006105061cc81a702c2195a048c275005e0e6c1cc8091065a141c2e980bb02b605040b0c1e322ee1c3427341418c66097c0a084fb0071056e2e0809707da030c0ca414188160a3205dc53f071d0246319805b00e20e6c09e814480fb18cc02d807080eb0d1c3e1407199e60b4a019c07504be016c92d839900fa058401882750c6601c404880bb05f6056c0a0803282b7097c02d80310c660e6407a4091805e0da492d815b04be016c0188507031207a4007809102c506261cc81410402094c3868096817709d4017807504be016c92d839900fa0584018863300e20af42f985050176062c2b38f8681770da400780bb02c714fc32f8ece82c3085c07d81df1f4e0af20adc63300b6097c01881cb02b6003c169809d1e69056e0f892ab03ed03d62b3879080eb03d4038807d04ea01d40a0c02f02430da4046841281eb09d4038825500fa01d633a808280e301c403a40a980d202fa03ac30b00e902769c492ab1fa501d6080809d02cd01c613a802f00e2056c0594071820201f402d86330732097c07a8215089244b403880750be6159c2cc409d84ea00bc04e81630165027604e805b0c66097c07a844900d601bc05440f582020e6403e8fa70c7102a6080825f225a17cc353409d820201f402d86330732097c169809d01ea18e203ec27500b618cc1cc825f0e3a170420280a9056a09240c4810102823eec4b1819107360944017832b0526166404b80f3036e01f40ab93311eb600c41bd83dd08a60584090818d07ee194c11780eb0b3a419a0c6c0cd016203940c680e6824300bc1b38121019a02c4072818d8b3a49241fd933e82c3058408f83670806419c309859d01d506260c4863304be101405482490b8209d402d839903220cac14980f30b3202840e74189827a02a6319805b05a6062413a8b4f25561bec01780a9011a14fc27880028153097c05441898c66016c16983b305e609d4319805b05a606246798254831304040c48505057906262e0863304be10143968275020202ec319805b05a600bc12f80530202055c9988189097201ac3534189817e00c4241925883031b641f0400d801a10b20b7c00d08cd0586006847882570034095414f801a09320a4c00d0e7904e60068222824b00340cd4121801a1c9a08fc00d0b0503be00680ee80830034020411b801a15d208cc00d1011043e00688f481e3003456140eb801a2b62073c00d158903960068a14819b) (ReplayFast.packedGroup 6 0x17cc004813d0036159c00f82550ba201c400c804b009a05b4022808f05be0f4c19e87e50291023e20487150135007e00b813d0012095400d82d905b605b417a801e810b002409e80170056144c2db808f010a02642e8809281330fd438c87130396079402f804d0179024e060802e810b023c055809f010a005c015851309ee44d42a185d1040e1c8401882d504ea071c0f9856700e6169c18d408f827a002400d80170056144c27b85b70ace203c038408585b21c8200dc023003604ca02ec13102b2008c2b34045802e0bcc0b64017808e01740428009002e18b40a882cb05221b442e7835506a6487c06c82410a8604c200bc08f00ba13f4042800902da1da4342863b07ca01143b48017009609644318392808b01141b880df10c60382022c38d08121c3c022408f80ba021400480470ae2117c0b680990d0a0be431d85e106c61a7c08e826907421c3c37b802f0f2e1d140d74085808e142440785d100120c4c06a85090125016e9c084ca80130c2c02d8009036a000419985cf0c56021404787dd0d1e044c362843901de0a7a047c009036a016c00083330c56011c0ae809c810b002402d80470d1a16d40ae845080b70024080805b010a023c013821f0646113401b87490ce6174c128901302ae11ac040408f800209141a2811b011d0216004800102020bcc122810100b60c8c013844d010a00dc3a482070bd219cc2b3844107c60d3c0b3804d202606543c8859902f600c204ec0c506fe02d204bc46904260d441254085822e4cc201bc5b70a1d002604e8101040e025c2f986210012009c191850f0e9216dc27c84f50e32159c04285d3206a1c4c051818b006e09dc0a18665095600c42bd848d225d00de01387131f9a081c31085f30ace0c8c01b827f0bba117c0178713002a0fcc25f86eb01ce4d3c0754037840e0cd4018827d0b0200dc8bb40a385b2055c9e08354801302740808207012e17cc310824505ea002438c85670736007e389805f0606012c22f803f003e149201fc35d00bd002604e8101011600fc004802e813b025c02b80998c420be43688076812f016c04b8099008e05742d4409980ae016a04bc0e300b7040402d8514810f159c33281430af61662042c7911f0e059a041c55f0e261c6414983ff066d01c63c8813280db197c0a5405580d6072405c40458f2201c405c403d8a7e020a019c02b004e00cc01e8045009e01544244045806600f40138065005600f41f68087010a00cc01380970bee042414e804500da4abc013814705e6181c0bc8256812f00cc14e9219010f00f401980270d21011601385610c0e042201ec0330056009c01e804f00aa00fa01ec02b004e051c0428033053a00f42b3808705a604242e9855b05ea15a43899177278215747e9804503c63e1c8bf40878546009c0a3802b010a00cc14e803d0ace0a4c19b855f0506042417a82f30e3216249e080991b6211ac0c386bd1cb901161ac809706a900f613181088067009c022803306a60d6431e802f010e00f4004409b88be0e0c3f4403d809e0b6c391871308ae11d422f4033813601140158027005e00cc01e855b009e00ac0428027028e0424232864305ea1574043917724a61a9a043c02b000100f6027802b010a009c0a3810923ba0b4c13182f507da15bc15680a309fe1574018820f007900ce08483430066021a04dc0270212025e179846a808b009c0158055008a0cf4046c0270211015602a804f0117091419f8086808b01140458261005602140138147005e0a5c14a83370abe023404b810905ea0c9c01883ed05a201640ba8500812f009c0a38261052e0cdc2af802b0e42091417a82f3067e021c1678059274a3e9a02cc05f085604fc19c845e808b022c013802f008a0cf4084404580560214013814704c20a5c19b809d00b21b5c0228055009e0292022c29504c200c485380450135016604e829700560214013814704c20cdc0468675012e016402782cf241e017a02cc027005602140a38261052e0cdc0468059012d0296122833f026e059a04ec12305ea0d5a04dc261004e042415782f5067e064a02cc675004e026c168805f00b2483c17a8108813719d40158085004e051c1308297066e157c1f6809b0706083c7d3409b804e42ea04bc29504c2055436f845f0b2e0eec1b893e500b20fb425b8586811b009c36e86d502aa117c1b882d10f161ec435d87ce811709840158085011600bc14b811b080a19d2045c08b052e00ba045c45304c200ac0428027028e0cdc0178295030e0bcc1ee84050702057c12240858c5618941f640718816117a02fc7e706ea117a02dc0270e4100b637d83948057111c013c48904be18cc02d8027005614dc01682d30a0a141c185854300e20dac1858673079e159c02f841280e3097c07280f10b3e022c25184cd10323d9c41590f3016219cc15e80710266159c00f40718e22026c2ac402d827a00ae03882b5004e00ac0388085235e008401685d300b604cc29f800b04720232042c071005a174c013805b0e16021429f808d0116017c005408d81ca0dac1524085856a01c62e98027005a05ac319805b00563eb41cc825f05a606bc0a180710e163dac9a880f3214e1b540429039006101c602d802b1f5a009c016863305a6050c2e9816b00e211fc2f981391d6d01c67d6805b0732097c16a870f012e)) (q (ReplayFast.packedGroup 6 0x18c00e85e90a06014401180bd058e018400b401d800600440da4007801a0d2c1a78345000a03ec08180030022002400c80ed0932033c08485d303de002c003823b003a019c8fc401d801a000c00880090c9e0b1c29f80930e520dca00cc0050006004403e4013819e07bc24c400b8022002c00440058022000c0da8013002200241b180030a16018c02480e90026004400483630006142c34b8005059a176c3ed8591002a005e06191f8802b000c00882c6800b004c008800906c6000c28580630092140c0c186ab000a1a0406b83128027000c00881b50022002400685cf00ea0912006c00300220002001c7190005002e0b585d28007005400b804700220024001853f001a061400980c3068e02341624003802a002c0018017003200bc00483690601006600885d30232011c00481450d120064230878880330d241a7847b05ba45cc01c4015802200241b5868d000600442a280090a7e14f4005836b002e00540178019002606141a681ac803315e4a108614802b002429f81428007005c0088009002a00bc00c80e501120cc4200845f0e26000c29f8205001900660048015005e0da400b800b00221a34004802f00320da4008853d0a7e08bc11b839d0299006620180890661005600b80110012050c29f801501ca0dac34640178042006416c8009003a0d8c0a3836b021e007c29f801708be02ac04f80290ac2071c22b819d22ee08b419c4029843600c200ec009003a007a010c009003e14fc00c82d9002e117c38981bd0419007e0a18019801200bc1b4801904aa0644145816b0e261c3400f87f10e82117c2cc841500a9007e01780090032002c12a87130456024200cc009005e0da400c828b0e821c343a380b28033002401783690039005600883a50011002e0088009001614fc00f80210c8e005401f8085025e16e47ac40158042191c00a86ad00320044004800b0a7e030c27a917500d208b402582850e1a050c04d80830b321bfc06e845e802b002c00c80210c8e002429f801123f21ac430084f70d0e00f4288850d0e261c340a184c5002a03ec081802723ba0a8c2a48599100601ea010c0110012002c29f8185003e14f400681e1004204ac004857903f6043200ac10700160024095853d002a45f42bc4021807e02142de8045050a0a4c029401f803209ca00dc011004e0c8c28a401980320f5c023860b018d006600c805701d9006632a80470c1601da005c0110012002c1b1868c802f004400d400b84e6004400c800b01fa005c08480ed0d261a341c68015020600241b5801f014e02c41cf80cc803f05dc8f086f0801700641c68017002a0044004832d004e402c8d1800b06020dac09d806f016245f406640198022002422f801904ea00bc1b4868c8033005c22f801502061964008800904e603b434986210a0617cc180836b021e033438283790d42047c86d812d096a026200bc659002e008400c845f0d2600440048323004e113413f82750e92007c01782eb07620da46e08d7d1d3a1b347658ed5019221bc30d812500821d642cf8a9a8043005c0088009071a00641918027089a402c01b87490052062c143823f20261c3403f815880371c4c188843a803309cc12240178022145401382730619004600b8011005d005e00d80190a12005c1e38087027a040c015800904ea24e4204807901f211648e486f50266146a00dc0190a1200d400b8087027a005414e81030012117c00d84af00e600ec09980710042096c383870f0e1646bc1c381390dfa0c5c1b586eb01cd006e00c801708be021c09e810300560024335801b02660b6c16c825b06061cbc0f640878a86006400b8509020603ec00480970432023c335801b013e0b6401881470ac2071c043408f881a086414e8035095e01cc2e8803b100a116c13c8031011e153c0ba831e812f174420380190a12005c08180fb0412116c1e380308057005c0154007812e001a04dc52d000d026607f80068127103c438408583ae001a03fd03b000d01be33a800680d7034c00340698d36001a032c40f030d016e207811a80a7148c003404b8fc6001a022c72d000d00fe109800680531104003401f87c6001a00dc017003200440178509078e040c07d802b0ba21c4c38c8fcd003600fc13a845f035e1faa00dc7190a3e116c0d5401180220024090813c802304f400b801100320a740818009036202f4035806f00ca0da438687410b31004614e801b002e00640818009064204f40d883550c1e004200dc019002e040c0048069017a04f200cc017003217a439085d10032005c13c802f0c4e014a00cc5d1003204540044019810a005c2f9801b0046006400f82070156150c2e885670096023c018845f081a13f409e802b0012016c0b682d905961d143a680290aee02bc0f2831b2286193c1a9835508d6041c06c81bb0e3a053c022807f019901161b58044805310340d9849b03e647e4014841706a5023e20681c70a9e067c2cc849b09ad016e17a896305e600c416b83be8097081c9fe8737079501161f8836c803f005c2f98023002a1a4c2a1813d0a6e0024017865f06d21b34432886f1ef2208400f84110b3602f444280e71eda03aa011c02301e9007e00a80f11eda15e200dc5d10209006600b85f3027a002412a801b003215842af8581052e151c02d84310e0601140474019802e) (q (ReplayFast.packedGroup 4 0x1454287821106be13e402681e9016e1604007817f0669002600885d3000e000c004800d0026049c017808b05c1004e00680090a7e004400585d303d207bc02f80fd08be004c027802c8027003400580110ba607bc0f4805f001214fc07e845f06721b5c19781e7000e001428a80370b0201e41368015005d003600885d30026001c002800904be009c00d844d0a2a1d2401b850f0ce6404c2f484f90ace01740c5804d0046003430c80bc8017004c0054015801214fc001801100d9004e0038005002600cc013868f00221f0c004401380260006003801100121f0c003800300221a3c0004013800a004400385150be617a410385670ba6093c01b80090026051402680708027001c008850f09ea16fc01b800300860052006c1fd0e8e01c2003c0030022001c28581b4800f00740028017005e006400380fb0206000c00885e90026003411480252536016c035401380060044004858d02d20b1a006c0050bd2005c017800d0032025400885d3000e03ec08180090046007c357806b002616542c980c30a5601c41a883d5081a07a403280588027006400885d3001a0014081800300123d6c163834d002604ca00fc005064e17a4003800d01f600248ea86b10102159c2d2864f21c6017200bc00d0032025400880050206000c004829d06d2) (ReplayFast.packedGroup 0 0x22000c00280070016174c00480a10002097c013801b089a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33539 : (runProg 6 (evenMask 217) (s33539,get4 s33539 0) p33539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h78 h87 h88 h91 h102 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have good : Claims4 f s33539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z627 45),(R Z4887 u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1427,Z6158,Z1427,Z1427⟩,⟨(R u113 Z2517 113),(R Z7330 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z147,Z3873,Z147,Z147⟩,⟨Z927,(R Z5067 u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6458 u30 30) u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2712 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4166 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1083 87),(R Z5270 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1976 102),(R Z6773 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2999,(R Z7773 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4688 u126 126),Z459,Z459⟩,⟨Z1299,(R Z5711 u96 96),Z1299,Z1299⟩,⟨(R u43 Z2213 43),(R Z6979 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4921,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1494,(R Z6234 u16 16),Z1494,Z1494⟩,⟨(R u113 Z2549 113),(R Z7356 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3976,Z176,Z176⟩,⟨Z991,(R Z5096 u78 78),Z991,Z991⟩,⟨Z1784,Z6538,Z1784,Z1784⟩,⟨Z2787,(R Z7588 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),(R Z4252 u127 127),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1127,(R Z5342 u96 96),Z1127,Z1127⟩,⟨Z2018,(R Z6809 u30 30),Z2018,Z2018⟩,⟨(R u45 Z3111 45),Z7805,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z495,(R Z4750 u127 127),Z495,Z495⟩,⟨Z1327,(R (R Z5773 u96 96) u127 127),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z7112 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z764,(R Z4956 u96 96),Z764,Z764⟩,⟨Z1516,Z6318,Z1516,Z1516⟩,⟨(R u49 Z2587 49),(R Z7392 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z192,(R Z4047 u127 127),Z192,Z192⟩,⟨Z1007,(R (R Z5148 u78 78) u96 96),Z1007,Z1007⟩,⟨Z1849,Z6606,Z1849,Z1849⟩,⟨(R u56 Z2853 56),(R (R Z7655 u30 30) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z365,(R Z4513 u96 96),Z365,Z365⟩,⟨(R u87 Z1187 87),(R Z5433 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2076 102),(R Z6850 u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4774 u96 96),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1350,Z5962,Z1350,Z1350⟩,⟨(R u109 Z2327 109),(R Z7232 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5015 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u27 Z1584 27),Z6386,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R Z2652 u60 60),(R Z7429 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4128 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1038 u88 88),Z5202,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1882,(R Z6715 u16 16),Z1882,Z1882⟩,⟨Z2946,(R Z7697 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z394,(R Z4563 u96 96),Z394,Z394⟩,⟨(R u56 Z1216 56),(R (R Z5508 u126 126) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3352⟩,⟨⟨(R Z591 u16 16),(R Z4812 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1367 27),Z6050,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u49 Z2497 49),(R Z7302 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 Z634 45),(R (R Z4903 u126 126) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1454 124),Z6182,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2521 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z158,Z3877,Z158,Z158⟩,⟨Z933,(R Z5077 u78 78),Z933,Z933⟩,⟨Z1731,(R Z6478 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2719 113),(R Z7522 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z304,(R (R Z4186 u78 78) u127 127),Z304,Z304⟩,⟨Z1098,(R Z5283 u126 126),Z1098,Z1098⟩,⟨(R u102 Z1985 102),(R Z6781 u88 88),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7778 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z470,(R Z4692 u127 127),Z470,Z470⟩,⟨Z1305,(R Z5724 u127 127),Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R Z7004 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R Z4927 u96 96),Z724,Z724⟩,⟨Z1498,(R Z6250 u16 16),Z1498,Z1498⟩,⟨(R u113 Z2553 113),(R Z7360 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,(R Z3980 u78 78),Z180,Z180⟩,⟨Z995,(R (R Z5117 u78 78) u96 96),Z995,Z995⟩,⟨(R u43 Z1801 43),Z6551,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2795 56),(R Z7601 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4306 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1138,(R Z5373 u96 96),Z1138,Z1138⟩,⟨Z2035,(R Z6821 u88 88),Z2035,Z2035⟩,⟨(R u45 Z3121 45),Z7843,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z505,(R Z4755 u78 78),Z505,Z505⟩,⟨Z1337,(R Z5805 u126 126),Z1337,Z1337⟩,⟨(R u45 Z2306 45),(R Z7141 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z775 u111 111),(R Z4965 u127 127),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6334,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2603 113),(R Z7402 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4082 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1017,(R (R (R Z5156 u78 78) u96 96) u127 127),Z1017,Z1017⟩,⟨Z1856,Z6622,Z1856,Z1856⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7661 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4528,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1191 87),(R Z5462 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,Z6857,Z2082,Z2082⟩,Z3318⟩,⟨⟨(R u107 Z545 107),Z4784,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1354,Z5978,Z1354,Z1354⟩,⟨(R u45 Z2339 45),Z7251,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,(R Z5040 u126 126),Z894,Z894⟩,⟨(R u87 Z1612 87),Z6406,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u124 Z2668 124),Z7447,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z258,(R Z4132 u78 78),Z258,Z258⟩,⟨Z1062,(R Z5212 u96 96),Z1062,Z1062⟩,⟨(R Z1888 u108 108),Z6725,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2964,(R Z7735 u30 30),Z2964,Z2964⟩⟩,⟨⟨(R Z403 u88 88),(R Z4567 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u56 Z1220 56),(R Z5608 u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2172,(R Z6928 u16 16),Z2172,Z2172⟩,Z3359⟩,⟨⟨Z602,(R Z4837 u127 127),Z602,Z602⟩,⟨(R u27 Z1384 27),(R Z6106 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u49 Z2505 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 Z659 109),(R Z4908 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z6198 u30 30),Z1477,Z1477⟩,⟨(R u49 Z2525 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z162,Z3881,Z162,Z162⟩,⟨(R u27 Z956 27),(R Z5082 u78 78),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1756 u38 38),Z6506,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2731,Z7529,Z2731,Z2731⟩⟩,⟨⟨Z318,Z4228,Z318,Z318⟩,⟨Z1105,(R Z5301 u126 126),Z1105,Z1105⟩,⟨(R (R u102 Z1993 102) u110 110),Z6788,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u124 Z3087 124),(R Z7785 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z475,Z4734,Z475,Z475⟩,⟨Z1310,(R Z5742 u127 127),Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R Z7055 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z4937,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R Z6274 u16 16),Z1503,Z1503⟩,⟨(R u113 Z2557 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z184,Z4006,Z184,Z184⟩,⟨Z999,(R (R Z5125 u78 78) u126 126),Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z6570 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7644 u88 88),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z348,(R Z4367 u127 127),Z348,Z348⟩,⟨(R Z1142 u88 88),(R (R Z5381 u96 96) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2046 u111 111),Z6833,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3163⟩,⟨⟨Z509,(R Z4761 u78 78),Z509,Z509⟩,⟨Z1341,(R Z5842 u127 127),Z1341,Z1341⟩,⟨(R u45 Z2310 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 Z812 112),(R Z4989 u126 126),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6354 u88 88),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2614 113),(R Z7411 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,(R (R Z5164 u78 78) u127 127),Z1024,Z1024⟩,⟨Z1862,Z6662,Z1862,Z1862⟩,⟨(R u49 Z2902 49),(R Z7674 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z380,(R Z4549 u127 127),Z380,Z380⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5471 u96 96) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u112 (R u102 Z2090 102) 112),Z6870,(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,Z3322⟩,⟨⟨(R Z559 u91 91),(R Z4797 u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1358,(R Z5994 u30 30),Z1358,Z1358⟩,⟨(R u128 (R u112 Z2481 112) 128),(R Z7261 u30 30),(R u128 (R u112 Z2481 112) 128),(R u128 (R u112 Z2481 112) 128)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z907,(R (R Z5056 u126 126) u127 127),Z907,Z907⟩,⟨(R (R Z1647 u30 30) u64 64),Z6422,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2677 u120 120),(R Z7453 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4147 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1067,(R Z5237 u96 96),Z1067,Z1067⟩,⟨(R u45 Z1905 45),Z6740,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2972 u60 60),Z7742,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z429,(R (R Z4586 u96 96) u127 127),Z429,Z429⟩,⟨(R u27 Z1255 27),(R (R Z5616 u96 96) u127 127),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2178,Z6942,Z2178,Z2178⟩,Z3378⟩,⟨⟨(R Z613 u108 108),(R Z4858 u127 127),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1414 27),Z6126,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2509 113),(R Z7317 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),(R Z4914 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1490 u30 30),Z6214,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2529 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,Z3885,Z167,Z167⟩,⟨(R u87 Z981 87),(R Z5091 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1772,Z6522,Z1772,Z1772⟩,⟨(R u56 Z2749 56),Z7552,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z330,(R Z4248 u126 126),Z330,Z330⟩,⟨Z1114,(R Z5317 u96 96),Z1114,Z1114⟩,⟨Z2003,(R Z6797 u30 30),Z2003,Z2003⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7792 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z483,Z4740,Z483,Z483⟩,⟨Z1317,(R (R Z5759 u96 96) u126 126),Z1317,Z1317⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z7065 u16 16),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z752,Z4946,Z752,Z752⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R u49 Z2576 49),(R Z7374 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,(R Z4042 u126 126),Z188,Z188⟩,⟨Z1003,(R Z5141 u78 78),Z1003,Z1003⟩,⟨(R u107 Z1830 107),(R Z6582 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2846 56),(R Z7650 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z357,Z4444,Z357,Z357⟩,⟨Z1146,(R Z5401 u126 126),Z1146,Z1146⟩,⟨(R u56 Z2055 56),Z6843,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4768,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1345,Z5903,Z1345,Z1345⟩,⟨(R u109 Z2323 109),(R Z7193 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5010 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,Z6370,Z1576,Z1576⟩,⟨Z2628,(R Z7424 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),(R Z4118 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1031,(R (R Z5182 u78 78) u127 127),Z1031,Z1031⟩,⟨Z1873,Z6690,Z1873,Z1873⟩,⟨(R u113 Z2930 113),(R Z7679 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z386,(R Z4554 u96 96),Z386,Z386⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5480 u127 127),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6889 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3328⟩,⟨⟨(R Z586 u16 16),(R Z4803 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1363 27),Z6010,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u49 Z2492 49),(R Z7294 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,(R Z5062 u78 78),Z922,Z922⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6438,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2688 49),(R Z7457 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4152 u78 78) u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1076,(R Z5258 u96 96),Z1076,Z1076⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6766 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2987 124),Z7761,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z443 65),Z4652,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1279,(R Z5642 u127 127),Z1279,Z1279⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R Z6973 u30 30) u88 88),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3392⟩,⟨⟨(R Z617 u108 108),(R (R Z4866 u96 96) u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1419 27),Z6142,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2513 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R Z4888 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1430,Z6162,Z1430,Z1430⟩,⟨(R u113 Z2518 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z149,Z3874,Z149,Z149⟩,⟨Z930,(R (R Z5071 u78 78) u126 126),Z930,Z930⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6466 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7504 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4168 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1093,(R Z5271 u96 96),Z1093,Z1093⟩,⟨(R u102 Z1979 102),(R Z6774 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u43 Z3016 43),(R Z7774 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z463,(R Z4689 u127 127),Z463,Z463⟩,⟨(R Z1301 u91 91),(R (R Z5715 u96 96) u126 126),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2214 43),(R Z6992 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4922,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1495,(R Z6238 u16 16),Z1495,Z1495⟩,⟨(R u113 Z2550 113),(R Z7357 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,(R Z3977 u78 78),Z177,Z177⟩,⟨Z992,(R (R Z5100 u78 78) u126 126),Z992,Z992⟩,⟨(R u43 Z1789 43),Z6542,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2789 56),(R Z7598 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4274 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1128,(R Z5351 u127 127),Z1128,Z1128⟩,⟨Z2020,Z6812,Z2020,Z2020⟩,⟨(R u45 Z3113 45),Z7833,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z499,(R Z4751 u78 78),Z499,Z499⟩,⟨(R Z1330 u30 30),(R (R Z5777 u96 96) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2300 45),Z7132,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u111 111),Z4957,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1517,Z6322,Z1517,Z1517⟩,⟨(R u49 Z2588 49),(R Z7395 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,(R Z4048 u127 127),Z193,Z193⟩,⟨Z1008,(R (R Z5150 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1850,Z6610,Z1850,Z1850⟩,⟨(R u56 Z2856 56),(R (R Z7656 u30 30) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z366,(R Z4514 u96 96),Z366,Z366⟩,⟨(R u87 Z1188 87),(R Z5441 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u112 (R u102 Z2077 102) 112),(R Z6851 u30 30),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4778,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1351,(R Z5965 u16 16),Z1351,Z1351⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7236 u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5019 u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 Z1585 27),Z6390,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u124 Z2662 124),(R Z7430 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z244,(R Z4129 u78 78),Z244,Z244⟩,⟨(R Z1040 u88 88),(R Z5206 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1884 u108 108),(R Z6719 u88 88),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2952,(R Z7701 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z397,(R Z4564 u96 96),Z397,Z397⟩,⟨(R u56 Z1217 56),(R Z5598 u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2155,(R (R Z6920 u16 16) u88 88),Z2155,Z2155⟩,Z3353⟩,⟨⟨Z592,Z4827,Z592,Z592⟩,⟨(R u27 Z1371 27),(R Z6066 u30 30),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u49 Z2499 49),(R Z7307 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 Z637 45),(R Z4904 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u124 Z1455 124),(R Z6186 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2522,(R (R Z7336 u16 16) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z159,Z3878,Z159,Z159⟩,⟨Z934,(R (R Z5078 u78 78) u96 96),Z934,Z934⟩,⟨Z1746,Z6494,Z1746,Z1746⟩,⟨(R u113 Z2720 113),Z7525,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z305,(R (R Z4188 u78 78) u127 127),Z305,Z305⟩,⟨Z1099,(R Z5284 u127 127),Z1099,Z1099⟩,⟨(R u102 Z1988 102),Z6783,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7782 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z471,(R (R Z4730 u126 126) u127 127),Z471,Z471⟩,⟨(R Z1306 u91 91),(R Z5736 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2225 43),(R Z7005 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z738,Z4931,Z738,Z738⟩,⟨Z1499,(R Z6254 u16 16),Z1499,Z1499⟩,⟨(R u113 Z2554 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z181,Z3984,Z181,Z181⟩,⟨Z996,(R Z5118 u78 78),Z996,Z996⟩,⟨(R u43 Z1802 43),Z6554,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2804,(R Z7633 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z344,(R Z4312 u127 127),Z344,Z344⟩,⟨Z1139,(R Z5375 u96 96),Z1139,Z1139⟩,⟨Z2041,(R Z6822 u88 88),Z2041,Z2041⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z506 u78 78),(R Z4757 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1338,(R Z5806 u127 127),Z1338,Z1338⟩,⟨(R u45 Z2307 45),Z7146,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z776 u111 111),(R Z4981 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1567 u96 96) u126 126),Z6338,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2604 113),Z7405,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4083 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,(R Z5158 u78 78),Z1018,Z1018⟩,⟨Z1858,Z6634,Z1858,Z1858⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7667 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4545 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),(R Z5464 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u112 Z2084 112),Z6858,(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3319⟩,⟨⟨(R u107 Z547 107),Z4786,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1355,(R Z5982 u88 88),Z1355,Z1355⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7252,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,(R Z5041 u127 127),Z904,Z904⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),Z6410,(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R u124 Z2669 124),Z7448,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z261,(R Z4138 u78 78),Z261,Z261⟩,⟨(R Z1063 u23 23),Z5213,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1889 u108 108),(R Z6732 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2965,(R Z7736 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R Z4568 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u56 Z1221 56),(R Z5610 u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2175,Z6933,Z2175,Z2175⟩,Z3372⟩,⟨⟨Z603,(R Z4849 u96 96),Z603,Z603⟩,⟨(R u27 Z1385 27),Z6110,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u113 Z2506 113),(R Z7314 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z660 109),(R Z4910 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1483,Z6202,Z1483,Z1483⟩,⟨(R u49 Z2526 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z3882,Z164,Z164⟩,⟨(R Z959 u23 23),(R (R Z5086 u78 78) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1768 102),Z6510,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2734,(R Z7533 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z321 u23 23),Z4230,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1107,(R Z5302 u127 127),Z1107,Z1107⟩,⟨(R (R u102 Z1994 102) u110 110),Z6790,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7787 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z476,Z4735,Z476,Z476⟩,⟨Z1311,(R (R Z5752 u126 126) u127 127),Z1311,Z1311⟩,⟨(R u107 Z2238 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨(R Z749 u16 16),Z4939,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,(R Z6281 u16 16),Z1506,Z1506⟩,⟨(R u113 Z2558 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,⟨Z1000,(R (R Z5126 u78 78) u127 127),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R Z6574 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2841 56),(R Z7646 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z353,(R Z4429 u96 96),Z353,Z353⟩,⟨(R Z1143 u88 88),Z5384,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2047 u111 111),(R Z6839 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z4762 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R (R Z5852 u126 126) u127 127),Z1342,Z1342⟩,⟨(R u45 Z2311 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u112 Z821 112),(R Z4990 u127 127),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1572,Z6358,Z1572,Z1572⟩,⟨(R u113 Z2616 113),(R Z7414 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4114 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R (R Z5176 u78 78) u126 126),Z1025,Z1025⟩,⟨Z1866,Z6674,Z1866,Z1866⟩,⟨(R u113 Z2921 113),(R Z7675 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z381,(R Z4550 u127 127),Z381,Z381⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5472 u96 96) u127 127),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u112 Z2093 112),Z6871,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3324⟩,⟨⟨Z565,(R Z4798 u127 127),Z565,Z565⟩,⟨Z1359,Z5998,Z1359,Z1359⟩,⟨(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R Z7263 u30 30),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,(R Z5057 u78 78),Z908,Z908⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6426,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2681,(R Z7454 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4149 u78 78) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u87 Z1070 87),Z5241,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1913 u38 38),Z6742,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u124 Z2975 124),Z7754,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4588 u96 96) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1258 27),(R Z5623 u126 126),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2201,(R Z6959 u88 88),Z2201,Z2201⟩,Z3382⟩,⟨⟨(R Z614 u108 108),(R Z4859 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1415 27),Z6130,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2510 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z689,(R Z4915 u78 78),Z689,Z689⟩,⟨(R Z1491 u30 30),Z6218,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2530 49),(R Z7350 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z173,Z3886,Z173,Z173⟩,⟨(R Z986 u91 91),(R (R Z5092 u78 78) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1774 102),Z6526,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2770 102),(R (R Z7569 u30 30) u88 88),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4249 u127 127),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1119 u30 30),Z5321,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2009,Z6800,Z2009,Z2009⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7797,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z485,(R Z4741 u96 96),Z485,Z485⟩,⟨Z1321,(R (R Z5760 u96 96) u127 127),Z1321,Z1321⟩,⟨(R u43 Z2244 43),(R Z7098 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z753,(R Z4950 u126 126),Z753,Z753⟩,⟨Z1513,Z6306,Z1513,Z1513⟩,⟨(R u49 Z2577 49),(R Z7380 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,(R Z4044 u126 126),Z189,Z189⟩,⟨Z1004,(R Z5142 u78 78),Z1004,Z1004⟩,⟨Z1833,(R Z6586 u30 30),Z1833,Z1833⟩,⟨(R u56 Z2847 56),(R (R Z7652 u30 30) u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z359,(R Z4465 u127 127),Z359,Z359⟩,⟨(R Z1147 u88 88),(R Z5407 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,Z6845,Z2056,Z2056⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4769,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1346,Z5923,Z1346,Z1346⟩,⟨(R u109 Z2324 109),(R Z7227 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5011 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u27 Z1578 27),Z6374,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u56 Z2634 56),(R (R Z7425 u30 30) u88 88),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4119 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R (R Z5192 u78 78) u126 126) u127 127),Z1035,Z1035⟩,⟨Z1875,Z6694,Z1875,Z1875⟩,⟨(R u113 Z2934 113),(R Z7682 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z388,(R Z4556 u96 96),Z388,Z388⟩,⟨Z1213,(R Z5492 u126 126),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6892 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3337⟩,⟨⟨(R Z587 u16 16),Z4804,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1364 27),Z6014,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u49 Z2493 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3546⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z923,(R (R Z5063 u78 78) u96 96),Z923,Z923⟩,⟨Z1678,Z6442,Z1678,Z1678⟩,⟨(R u49 Z2694 49),(R Z7459 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4154 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1077,(R Z5266 u126 126),Z1077,Z1077⟩,⟨(R u109 Z1931 109),(R (R Z6767 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2988 124),(R Z7770 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4668 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1286,(R (R Z5652 u126 126) u127 127),Z1286,Z1286⟩,⟨(R Z2205 u108 108),(R Z6974 u88 88),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3393⟩,⟨⟨Z618,(R (R Z4867 u96 96) u127 127),Z618,Z618⟩,⟨(R u27 Z1421 27),Z6146,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u113 Z2514 113),(R Z7325 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 Z631 45),(R Z4892 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1439 u60 60),Z6174,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2519 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z151,Z3875,Z151,Z151⟩,⟨Z931,(R (R Z5072 u78 78) u127 127),Z931,Z931⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6470 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7506 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4182 u78 78) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R (R Z5275 u96 96) u126 126),Z1095,Z1095⟩,⟨(R u102 Z1981 102),(R Z6776 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7776 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z465,(R Z4690 u127 127),Z465,Z465⟩,⟨(R Z1302 u91 91),(R (R Z5716 u96 96) u127 127),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2222 43),(R Z7002 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z696 u30 30),Z4924,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1496,(R Z6242 u16 16),Z1496,Z1496⟩,⟨(R u113 Z2551 113),(R Z7358 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,(R Z3978 u78 78),Z178,Z178⟩,⟨Z993,(R (R Z5101 u78 78) u127 127),Z993,Z993⟩,⟨(R u43 Z1792 43),Z6546,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2792 56),(R Z7599 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z341,(R Z4276 u96 96),Z341,Z341⟩,⟨Z1130,(R Z5363 u96 96),Z1130,Z1130⟩,⟨Z2021,(R Z6819 u88 88),Z2021,Z2021⟩,⟨(R u45 Z3115 45),Z7834,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z500,(R Z4752 u78 78),Z500,Z500⟩,⟨Z1334,(R (R Z5778 u96 96) u127 127),Z1334,Z1334⟩,⟨(R u45 Z2301 45),(R Z7139 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u111 111),Z4960,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1518,Z6326,Z1518,Z1518⟩,⟨(R u49 Z2591 49),(R Z7399 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,(R (R Z5151 u78 78) u96 96),Z1009,Z1009⟩,⟨Z1852,Z6614,Z1852,Z1852⟩,⟨(R u56 Z2859 56),(R (R Z7657 u30 30) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z369,(R Z4515 u96 96),Z369,Z369⟩,⟨(R u87 Z1189 87),(R Z5454 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z2079 102),(R Z6852 u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3237⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4782 u126 126),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1352,Z5970,Z1352,Z1352⟩,⟨(R u45 Z2335 45),(R Z7239 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5020 u96 96) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z6394,Z1588,Z1588⟩,⟨(R u124 Z2663 124),(R Z7435 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z247,(R Z4130 u78 78),Z247,Z247⟩,⟨(R Z1041 u88 88),(R Z5207 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1885 u108 108),(R Z6722 u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2953,(R Z7703 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R Z400 u88 88),(R Z4565 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1218,(R Z5606 u126 126),Z1218,Z1218⟩,⟨Z2169,(R (R Z6923 u16 16) u30 30),Z2169,Z2169⟩,Z3355⟩,⟨⟨Z593,(R Z4828 u96 96),Z593,Z593⟩,⟨(R u27 Z1374 27),Z6082,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u49 Z2500 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u45 Z638 45),(R Z4905 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u124 Z1459 124),Z6190,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2523 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z936,(R Z5079 u78 78),Z936,Z936⟩,⟨(R Z1754 u38 38),(R Z6498 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2725 113),Z7526,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z307,(R Z4214 u96 96),Z307,Z307⟩,⟨Z1101,(R Z5296 u126 126),Z1101,Z1101⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z6784 u30 30),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7783 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z472,(R (R Z4732 u126 126) u127 127),Z472,Z472⟩,⟨Z1307,(R Z5737 u127 127),Z1307,Z1307⟩,⟨(R u107 Z2232 107),(R Z7007 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),(R Z4935 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R (R Z6258 u16 16) u30 30),Z1500,Z1500⟩,⟨(R u113 Z2555 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z3990,Z182,Z182⟩,⟨Z997,(R Z5120 u78 78),Z997,Z997⟩,⟨Z1807,Z6558,Z1807,Z1807⟩,⟨(R u87 Z2829 87),(R (R Z7634 u30 30) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4330 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1140,(R Z5376 u96 96),Z1140,Z1140⟩,⟨(R Z2043 u111 111),(R Z6823 u88 88),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z507 u78 78),(R (R Z4758 u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R (R Z5816 u126 126) u127 127),Z1339,Z1339⟩,⟨(R u45 Z2308 45),Z7160,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z808,Z4982,Z808,Z808⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6342,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2605 113),Z7406,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4084 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1019,(R Z5159 u78 78),Z1019,Z1019⟩,⟨Z1859,Z6654,Z1859,Z1859⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7668 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4547 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),(R Z5466 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u112 (R u102 Z2086 102) 112),Z6863,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,Z3320⟩,⟨⟨(R u107 Z551 107),Z4788,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1356,Z5986,Z1356,Z1356⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7257 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,(R Z5045 u126 126),Z905,Z905⟩,⟨Z1630,(R Z6414 u30 30),Z1630,Z1630⟩,⟨Z2670,Z7450,Z2670,Z2670⟩⟩,⟨⟨Z268,(R Z4145 u78 78),Z268,Z268⟩,⟨(R Z1064 u23 23),(R Z5220 u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1890,(R Z6736 u88 88),Z1890,Z1890⟩,⟨(R Z2968 u60 60),(R Z7737 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z406,(R (R Z4582 u96 96) u126 126),Z406,Z406⟩,⟨(R Z1222 u23 23),(R Z5611 u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2176,(R Z6934 u88 88),Z2176,Z2176⟩,Z3373⟩,⟨⟨Z605,Z4853,Z605,Z605⟩,⟨(R u27 Z1386 27),Z6114,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u113 Z2507 113),(R Z7315 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R (R Z4911 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1484,Z6206,Z1484,Z1484⟩,⟨(R u49 Z2527 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,Z3883,Z165,Z165⟩,⟨(R u87 Z968 87),(R (R Z5087 u78 78) u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1769 102),Z6514,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u56 Z2736 56),(R Z7534 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1108,(R (R Z5312 u126 126) u127 127),Z1108,Z1108⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z6794 u88 88),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7788 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z477,Z4736,Z477,Z477⟩,⟨Z1315,(R Z5754 u96 96),Z1315,Z1315⟩,⟨(R u107 Z2239 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,(R Z4942 u96 96),Z750,Z750⟩,⟨Z1507,(R Z6282 u16 16),Z1507,Z1507⟩,⟨Z2574,(R (R Z7367 u16 16) u30 30),Z2574,Z2574⟩⟩,⟨⟨Z186,(R Z4010 u96 96),Z186,Z186⟩,⟨Z1001,(R (R Z5138 u78 78) u96 96),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z6577 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2843 56),(R Z7647 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z354,(R Z4430 u96 96),Z354,Z354⟩,⟨(R Z1144 u88 88),(R Z5388 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2048 u111 111),Z6840,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z4766 u78 78) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,(R (R Z5862 u126 126) u127 127),Z1343,Z1343⟩,⟨(R u45 Z2312 45),(R Z7185 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5002 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u27 Z1573 27),Z6362,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2617 113),Z7419,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4116 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1029,(R (R Z5177 u78 78) u127 127),Z1029,Z1029⟩,⟨Z1867,Z6678,Z1867,Z1867⟩,⟨(R u113 Z2924 113),(R Z7676 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z383,(R Z4551 u127 127),Z383,Z383⟩,⟨(R (R u87 Z1197 87) u88 88),Z5474,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2102,Z6872,Z2102,Z2102⟩,Z3325⟩,⟨⟨Z573,Z4800,Z573,Z573⟩,⟨(R u27 Z1361 27),Z6002,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u49 Z2490 49),Z7280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,(R Z5058 u78 78),Z920,Z920⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6430,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2682 49),(R Z7455 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4150 u78 78) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u87 Z1071 87),(R Z5245 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6758,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u124 Z2976 124),Z7755,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4617 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1266 27),(R Z5624 u127 127),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6962 u30 30),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3385⟩,⟨⟨(R Z615 u108 108),(R Z4861 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1416 27),(R Z6134 u30 30),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2511 113),(R Z7321 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4919 u78 78) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1492,Z6222,Z1492,Z1492⟩,⟨(R u49 Z2531 49),(R (R Z7353 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,(R Z3902 u78 78),Z174,Z174⟩,⟨Z989,(R Z5093 u78 78),Z989,Z989⟩,⟨(R u102 Z1775 102),(R Z6534 u30 30),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2779 102),(R Z7572 u88 88),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z333,(R Z4250 u127 127),Z333,Z333⟩,⟨(R Z1121 u30 30),(R Z5325 u126 126),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2015,Z6801,Z2015,Z2015⟩,⟨Z3105,Z7798,Z3105,Z3105⟩⟩,⟨⟨Z488,Z4745,Z488,Z488⟩,⟨Z1322,(R Z5768 u96 96),Z1322,Z1322⟩,⟨(R u43 Z2246 43),(R (R Z7109 u30 30) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z755,(R Z4951 u127 127),Z755,Z755⟩,⟨Z1514,Z6310,Z1514,Z1514⟩,⟨(R u49 Z2578 49),(R Z7388 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z190,(R Z4045 u127 127),Z190,Z190⟩,⟨Z1005,(R (R Z5146 u78 78) u126 126),Z1005,Z1005⟩,⟨Z1837,(R Z6590 u30 30),Z1837,Z1837⟩,⟨(R u56 Z2850 56),(R (R Z7653 u30 30) u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z360,(R Z4467 u127 127),Z360,Z360⟩,⟨(R u87 Z1185 87),(R (R Z5417 u126 126) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2059 56),Z6846,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 Z521 43),Z4771,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1347,Z5943,Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R Z7228 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5012 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u27 Z1579 27),Z6378,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u56 Z2640 56),(R Z7426 u88 88),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4120 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1036 u88 88),Z5193,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1876,Z6702,Z1876,Z1876⟩,⟨(R u113 Z2937 113),(R Z7688 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z390,(R Z4561 u96 96),Z390,Z390⟩,⟨(R u56 Z1214 56),(R Z5497 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6893,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3339⟩,⟨⟨(R Z588 u16 16),Z4806,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1365 27),Z6018,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u49 Z2495 49),(R Z7297 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z924,(R Z5064 u78 78),Z924,Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6450 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2700 49),Z7474,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z285,(R Z4162 u78 78),Z285,Z285⟩,⟨Z1078,(R Z5267 u127 127),Z1078,Z1078⟩,⟨(R u102 Z1972 102),(R Z6769 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2992,(R Z7771 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4672 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,(R Z5708 u96 96),Z1287,Z1287⟩,⟨(R u43 Z2210 43),(R Z6976 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3394⟩,⟨⟨(R u45 Z622 45),(R Z4874 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1424,Z6150,Z1424,Z1424⟩,⟨(R u113 Z2515 113),(R Z7327 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 Z633 45),(R Z4893 u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1453,Z6178,Z1453,Z1453⟩,⟨(R u113 Z2520 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z152,Z3876,Z152,Z152⟩,⟨Z932,(R Z5073 u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6474 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2718 113),(R Z7507 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,(R (R Z4184 u78 78) u126 126),Z300,Z300⟩,⟨Z1096,(R (R Z5276 u96 96) u127 127),Z1096,Z1096⟩,⟨(R u102 Z1982 102),Z6779,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7777 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z466,(R Z4691 u127 127),Z466,Z466⟩,⟨(R Z1304 u91 91),(R Z5723 u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2223 43),(R Z7003 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4926,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1497,(R (R Z6246 u16 16) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2552 113),(R Z7359 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,(R Z3979 u78 78),Z179,Z179⟩,⟨Z994,(R Z5116 u78 78),Z994,Z994⟩,⟨(R u43 Z1793 43),Z6550,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2793 56),(R Z7600 u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u87 Z342 87),Z4290,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1131,(R Z5372 u127 127),Z1131,Z1131⟩,⟨Z2022,(R (R Z6820 u30 30) u88 88),Z2022,Z2022⟩,⟨(R u45 Z3119 45),Z7837,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z501,(R Z4753 u78 78),Z501,Z501⟩,⟨Z1335,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1335,Z1335⟩,⟨(R u45 Z2304 45),(R Z7140 u30 30),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u111 111),(R Z4964 u126 126),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1550,Z6330,Z1550,Z1550⟩,⟨(R u113 Z2602 113),Z7401,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4080,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1010,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1010,Z1010⟩,⟨Z1853,Z6618,Z1853,Z1853⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7658 u30 30) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z372,(R Z4516 u96 96),Z372,Z372⟩,⟨(R u87 Z1190 87),Z5455,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u112 Z2080 112),Z6856,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3317⟩,⟨⟨(R u107 Z542 107),(R Z4783 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨(R u45 Z2336 45),(R Z7248 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,(R Z5028 u127 127),Z883,Z883⟩,⟨(R u27 Z1591 27),(R Z6402 u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2664,(R Z7444 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z249,(R Z4131 u78 78),Z249,Z249⟩,⟨Z1042,Z5209,Z1042,Z1042⟩,⟨(R Z1887 u108 108),Z6723,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2963,(R Z7733 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z402 u88 88),(R Z4566 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u56 Z1219 56),(R Z5607 u127 127),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2171,(R Z6926 u16 16),Z2171,Z2171⟩,Z3357⟩,⟨⟨Z596,(R Z4836 u126 126),Z596,Z596⟩,⟨(R u27 Z1383 27),Z6102,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u49 Z2502 49),(R Z7310 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 Z657 109),(R Z4906 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z6194,Z1466,Z1466⟩,⟨(R u49 Z2524 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z161,Z3880,Z161,Z161⟩,⟨(R u27 Z945 27),(R Z5081 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,⟨(R u113 Z2726 113),Z7528,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,(R Z4216 u96 96),Z309,Z309⟩,⟨Z1102,(R Z5297 u127 127),Z1102,Z1102⟩,⟨(R (R u102 Z1991 102) u110 110),Z6787,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7784 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z474,(R Z4733 u78 78),Z474,Z474⟩,⟨Z1309,(R Z5741 u126 126),Z1309,Z1309⟩,⟨(R u107 Z2233 107),Z7010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),(R Z4936 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,(R Z6262 u16 16),Z1501,Z1501⟩,⟨(R u113 Z2556 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z183,Z3992,Z183,Z183⟩,⟨Z998,(R Z5121 u78 78),Z998,Z998⟩,⟨(R u107 Z1815 107),Z6562,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u87 Z2832 87),(R (R Z7643 u30 30) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4332 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1141,(R (R Z5380 u96 96) u126 126),Z1141,Z1141⟩,⟨(R Z2044 u111 111),(R Z6824 u88 88),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R Z508 u78 78),(R Z4759 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R Z5841 u126 126),Z1340,Z1340⟩,⟨(R u45 Z2309 45),(R Z7175 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u112 Z810 112),Z4985,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6350,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2613 113),Z7408,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4088,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R (R Z5163 u78 78) u126 126),Z1023,Z1023⟩,⟨Z1860,Z6658,Z1860,Z1860⟩,⟨Z2893,(R Z7673 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z379 u16 16),(R Z4548 u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1194 87),(R Z5467 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u102 Z2088 102),Z6869,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3321⟩,⟨⟨(R u107 Z556 107),(R Z4789 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1357,Z5990,Z1357,Z1357⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7259 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,(R Z5046 u127 127),Z906,Z906⟩,⟨(R (R Z1646 u16 16) u30 30),Z6418,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u124 Z2674 124),Z7451,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4146 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1065 u23 23),(R Z5221 u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1904 45),(R Z6739 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2970 u60 60),(R Z7739 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4584 u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R (R Z5615 u96 96) u126 126),Z1254,Z1254⟩,⟨Z2177,(R Z6937 u30 30),Z2177,Z2177⟩,Z3375⟩,⟨⟨Z608,(R Z4857 u126 126),Z608,Z608⟩,⟨Z1413,Z6118,Z1413,Z1413⟩,⟨(R u113 Z2508 113),(R Z7316 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4912 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),Z6209,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2528 49),(R Z7343 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z166,Z3884,Z166,Z166⟩,⟨(R u87 Z969 87),(R Z5089 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1770 102),Z6518,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u56 Z2745 56),(R Z7535 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4246 u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1111,Z5316,Z1111,Z1111⟩,⟨Z1996,Z6796,Z1996,Z1996⟩,⟨(R u124 Z3093 124),(R Z7791 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z478,Z4738,Z478,Z478⟩,⟨Z1316,(R Z5755 u96 96),Z1316,Z1316⟩,⟨(R u107 Z2240 107),(R Z7062 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z751,Z4943,Z751,Z751⟩,⟨Z1509,Z6294,Z1509,Z1509⟩,⟨Z2575,(R (R Z7368 u16 16) u30 30),Z2575,Z2575⟩⟩,⟨⟨Z187,(R Z4012 u96 96),Z187,Z187⟩,⟨Z1002,(R Z5139 u78 78),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z6578 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2844 56),(R Z7648 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z356,(R Z4432 u96 96),Z356,Z356⟩,⟨(R Z1145 u88 88),(R Z5389 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2049,Z6842,Z2049,Z2049⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z512,(R (R Z4767 u78 78) u127 127),Z512,Z512⟩,⟨Z1344,Z5899,Z1344,Z1344⟩,⟨(R u109 Z2322 109),(R Z7190 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z6366 u30 30),Z1575,Z1575⟩,⟨Z2626,(R Z7423 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),(R Z4117 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,(R (R Z5181 u78 78) u126 126),Z1030,Z1030⟩,⟨Z1870,Z6682,Z1870,Z1870⟩,⟨(R u113 Z2928 113),(R Z7678 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z384,(R Z4552 u127 127),Z384,Z384⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5479 u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3327⟩,⟨⟨Z579,Z4802,Z579,Z579⟩,⟨(R u27 Z1362 27),Z6006,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u49 Z2491 49),(R Z7293 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,(R Z5060 u78 78),Z921,Z921⟩,⟨(R (R Z1650 u16 16) u64 64),Z6434,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2687 49),(R Z7456 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z276,(R (R Z4151 u78 78) u96 96),Z276,Z276⟩,⟨(R u87 Z1072 87),(R Z5246 u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6765 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u124 Z2986 124),Z7759,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4619 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1267 27),(R Z5636 u126 126),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R (R Z2203 u108 108) u110 110),Z6967,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3388⟩,⟨⟨(R Z616 u108 108),(R Z4862 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1418 27),Z6138,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u113 Z2512 113),(R Z7322 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z4920 u78 78) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,Z6226,Z1493,Z1493⟩,⟨(R u49 Z2532 49),(R Z7354 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,Z3974,Z175,Z175⟩,⟨Z990,(R Z5095 u78 78),Z990,Z990⟩,⟨Z1781,Z6537,Z1781,Z1781⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7574 u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4251 u127 127),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1126,(R Z5326 u127 127),Z1126,Z1126⟩,⟨Z2017,Z6803,Z2017,Z2017⟩,⟨(R u45 Z3108 45),Z7803,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z489,(R Z4749 u126 126),Z489,Z489⟩,⟨Z1323,(R (R Z5772 u96 96) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2251 43),(R Z7110 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z4953,Z758,Z758⟩,⟨Z1515,(R Z6314 u30 30),Z1515,Z1515⟩,⟨(R u49 Z2579 49),(R Z7389 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,(R Z4046 u127 127),Z191,Z191⟩,⟨Z1006,(R (R Z5147 u78 78) u127 127),Z1006,Z1006⟩,⟨Z1841,(R Z6594 u30 30),Z1841,Z1841⟩,⟨(R u56 Z2852 56),(R (R Z7654 u30 30) u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z363,(R Z4468 u127 127),Z363,Z363⟩,⟨(R u87 Z1186 87),Z5432,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2068 56),(R Z6849 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4773,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1348,Z5958,Z1348,Z1348⟩,⟨(R u109 Z2326 109),(R (R Z7229 u30 30) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5014 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z6382,Z1582,Z1582⟩,⟨(R u56 Z2647 56),(R Z7428 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4126 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1037 u88 88),(R Z5198 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨Z2942,Z7692,Z2942,Z2942⟩⟩,⟨⟨Z392,(R Z4562 u96 96),Z392,Z392⟩,⟨Z1215,(R Z5498 u127 127),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6895,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351⟩,⟨⟨(R Z590 u16 16),(R Z4811 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1366 27),Z6022,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u49 Z2496 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3550⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,⟨Z926,(R Z5066 u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6454 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7502 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4164 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1082 87),(R Z5268 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1975 102),(R (R Z6770 u16 16) u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2997 u126 126),(R Z7772 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,(R Z4686 u126 126),Z455,Z455⟩,⟨Z1290,(R Z5710 u96 96),Z1290,Z1290⟩,⟨(R u43 Z2212 43),(R Z6978 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨(R u45 Z625 45),(R Z4875 u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1425,Z6154,Z1425,Z1425⟩,⟨(R u113 Z2516 113),(R Z7328 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33539 ok33539)
