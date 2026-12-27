import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 1062940778772791334) (lf 57349)) (node (lf 1053944578863022218) (lf 131952334995520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 1135009369000722472) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1062972118612672548) (lf 16577847527) (lf 16577847527))) (node (node (lf 109961364447364) (lf 3260741) (lf 1071971067906097212) (lf 109961364447364)) (node (lf 26941055115281) (lf 900814488306286608) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523123217) (lf 9150666019036560490540) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 1044951125180874820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 774702701744554008) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728711) (lf 9298167921729048674362) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 855758700152324104) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033680024) (lf 954870333990141982) (lf 15033680024) (lf 15033680024)) (node (lf 105015911309471) (lf 9150359766565317345310) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 9150593980134220103758) (lf 1810637) (lf 1810637)) (node (lf 8389500989) (lf 6494019603950962294798) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335435) (lf 3178789) (lf 855777391849996330) (lf 1335435)) (node (lf 59927477755949) (lf 1080976073842098252) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 954875276826345512) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 950360687853895722) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 8781713156148537688168) (lf 9887797121270128132100)) (node (lf 16107577516) (lf 102258876825616) (lf 16107577516) (lf 16107577516)) (node (lf 101553901350691461164236816) (lf 1135017065582231598) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 6789041405042750504968) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159239) (lf 102265520603152) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 9150359763266782461976) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973286937) (lf 954876376337989696) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028069) (lf 8560226073697495678984) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15369347237) (lf 878304193461829676) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568176) (lf 927828389891932190) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942187) (lf 950350789967396872) (lf 942187) (lf 942187)) (node (lf 1024121) (lf 8781713106670514438158) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 1062946276330930224) (lf 13221568645)) (node (lf 26941189349415) (lf 1135030262339436640) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 1116987273641312300) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1044951123838697520) (lf 7449960491) (lf 7449960491))) (node (node (lf 113260302033030) (lf 3375457) (lf 113260302033030) (lf 113260302033030)) (node (lf 12416606373) (lf 954873077803057168) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 918834384642506806) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 747672308961034248) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416393353) (lf 131954482479120) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610995) (lf 927825091357048856) (lf 138001528610995) (lf 138001528610995)) (node (lf 679963) (lf 7822338331533634011208) (lf 679963) (lf 679963)) (node (lf 16577880247) (lf 936838887815544844) (lf 16577880247) (lf 16577880247))) (node (node (lf 22542605918217) (lf 13086752814) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 9150539910550412492830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 116009885581324) (lf 1876069) (lf 1876069)) (node (lf 8121098337) (lf 8707628904894762926116) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1044936275599523896) (lf 13356032135)) (node (lf 34637770711055) (lf 954849988058529808) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 8855337969871575646252) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 1071972722139840568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 1117009263874179088) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 918836583665762362) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 7231916385199915925512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14765211796) (lf 1080953530968047640) (lf 14765211796) (lf 14765211796)) (node (lf 1564735) (lf 8855392002071987912728) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 7822347340931912024140) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 1044931877552914444) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727649128457) (lf 927848738104918074) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 1116987273641295912) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 950357387439915022) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8560226089090658467876) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8560145025396877279270) (lf 155659)) (node (lf 26941055131661) (lf 138549404860480) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 116553870213160) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 950357389050527782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3408201) (lf 1099005860212703292) (lf 2885804043)) (node (lf 62125695672337) (lf 1080958476085461008) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 100059853537326) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1062977069569114216) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 900803493189976088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 927851479636181056) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 1062924286098374664) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 1116999920575774750) (lf 417827) (lf 417827)) (node (lf 12819316894) (lf 86865713938462) (lf 12819316894) (lf 12819316894)) (node (lf 1826975) (lf 9298276019115222040654) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 8781442890692871716878) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3309861) (lf 1062942977796046890) (lf 1089541)) (node (lf 59926403915789) (lf 954876383787122766) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1080980466318344232) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 950367284923760682) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 3375445) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 1080966172666970128) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1117009263874179118) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 8781289765007005958152) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330428896601853558792) (lf 4496818192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622839) (lf 6863008534118911098904) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1135020364117164096) (lf 16711885013) (lf 16711885013)) (node (lf 16712114389) (lf 9003056017858387312648) (lf 16712114389) (lf 16712114389))) (node (node (lf 88859811120685952419553314) (lf 900827139401121836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 1116979577060065310) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 950360685572194312) (lf 1990885) (lf 1990885)) (node (lf 991345) (lf 792714902304587796) (lf 991345) (lf 991345)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 7674701315354766327856) (lf 1006706695)) (node (lf 34637904994343) (lf 1135043458626453624) (lf 34637904994343) (lf 34637904994343)) (node (lf 990906280989769924) (lf 9150422824656682041388) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846266603) (lf 1098994319367241776) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443138213) (lf 1135017065582231568) (lf 16443138213) (lf 16443138213)) (node (lf 1990867) (lf 1116992771199598646) (lf 1990867) (lf 1990867)) (node (lf 7584210993) (lf 8560036922513145774088) (lf 7584210993) (lf 7584210993))) (node (node (lf 7969822186296669536392) (lf 734173610880778264) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 1116976278525181976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827037) (lf 9298077857433082495048) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 91263491948556) (lf 8121131065) (lf 8121131065))) (node (node (lf 57727649128487) (lf 138549404860462) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 9150666011339979096094) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 116010422517772) (lf 7047258149) (lf 7047258149)) (node (lf 14167657960940944228416) (lf 8707655926492527198244) (lf 14167657960940944228416) (lf 14167657960940944228416)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 882809985133166652) (lf 40133852274697)) (node (lf 91277957943850287122169870) (lf 94560953106448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 8265060173910305767468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824868412175078228012) (lf 122608700391484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 3211631) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135030259721961488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1080966172667019322) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 8781442887394336833544) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288063580369010702) (lf 1135014318682636312) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592303) (lf 9150666008041444212760) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 9298086866831360507980) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 855785088431357964) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400875) (lf 1080971125435793466) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 131948911902760) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1062965520066510862) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 7674638259462424887334) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 7010555475006696325162) (lf 1204357)) (node (lf 59926403964965) (lf 954873085252239432) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 138546787123240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 1004407181648838694) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3375437) (lf 7674728344649111994430) (lf 11476885643)) (node (lf 62126769446929) (lf 112155286683664) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395921) (lf 112155286831150) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 1099008065611399276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563219) (lf 3211649) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558569) (lf 1080947480969150488) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 1117002666804314176) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 7674701293364533772296) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1466531) (lf 107213926793256) (lf 1466531) (lf 1466531)) (node (lf 35738356260913) (lf 819741997895434270) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101272273) (lf 9150666041026793046100) (lf 15101272273) (lf 15101272273)) (node (lf 139105000063196) (lf 1062927584633257998) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 828759092486406192) (lf 1409392645)) (node (lf 130303739125925) (lf 1008922877850550356) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1135030259721961512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 1071972721200316458) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81604190059559036492267526) (lf 3359063) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11289920815357025861650) (lf 113254932676624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 1117024657037197358) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268750) (lf 6125057697579801018376) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10330573028832560988168) (lf 113260637044752) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 8855256894083166552088) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 1135023662652096576) (lf 15101272217) (lf 15101272217)) (node (lf 9298276040563618513108) (lf 78069352218636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 127005875298439) (lf 927848737165393964) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734143692805) (lf 9298059819944828796958) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 936823494854443016) (lf 1990887) (lf 1990887)) (node (lf 925761) (lf 6494001601647080685604) (lf 925761) (lf 925761)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 8560172052492199690288) (lf 9597689991)) (node (lf 61027123601455) (lf 954846689523597328) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062970472298815684) (lf 954857684640202796) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943819) (lf 1044951123972915250) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3342691) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187349) (lf 1117004865827602448) (lf 16443187349) (lf 16443187349)) (node (lf 64327672045589) (lf 9298077847537477845046) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722695729) (lf 7231889363602151653384) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 89620398735384) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 8855337958876459368472) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 9298086864632337252424) (lf 1810587) (lf 1810587)) (node (lf 136905775456441) (lf 882798990016725004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31339370061861) (lf 918841538581725238) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 819749693805658152) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 116011630624780) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 855774093315112996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 1071961172301299772) (lf 79791760605864921497911300)) (node (lf 26941189365777) (lf 109955994943504) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092016033906830) (lf 8855364991469339918380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 129756532932668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46730922074131) (lf 3178869) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 711652306692849688) (lf 101717107957911) (lf 101717107957911)) (node (lf 581655) (lf 8855337977568157040698) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 7674647250169005228040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546511) (lf 89620801388574) (lf 10671546511) (lf 10671546511)) (node (lf 4228341815) (lf 86865713889310) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 9298113888429124780108) (lf 15101305045) (lf 15101305045)) (node (lf 16980598971) (lf 127550328635404) (lf 16980598971) (lf 16980598971))) (node (node (lf 90068884478223274941366282) (lf 109964249595968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 100059853537320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 116008409333780) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 7010591501604692099110) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 8707655929791062081578) (lf 1204359)) (node (lf 33538393350181) (lf 1117002671837872200) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 1008916274136809512) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 1098994318696153126) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887652990688889487364) (lf 3539277) (lf 8707908142365311565886) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 138546786975760) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843385361) (lf 131948912050222) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 855758700151930888) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 94568939094032) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 7379472332187444281368) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 1008918473160097856) (lf 5973385241) (lf 5973385241)) (node (lf 136905641320661) (lf 7674728314962298044424) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274378863047984037892) (lf 123156241842216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 7379535385880762466334) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 7674728318260832927758) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 855780690384879664) (lf 4630683653)) (node (lf 1062946280693907620) (lf 1080987066810892384) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114897932) (lf 837764092583591980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621449416) (lf 116010288382000) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 86871016292486) (lf 3391835) (lf 86871016292486) (lf 86871016292486)) (node (lf 12550824083) (lf 136347495432208) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360118984) (lf 7527109351664846848054) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 7674584199774221926408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 123151745310736) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064422427) (lf 8855274908481676066840) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187708924056) (lf 1117024657037197376) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 974903) (lf 81367887151116) (lf 974903) (lf 974903))) (node (node (lf 1035927981061849222) (lf 1080971124496269356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1098994316682887176) (lf 1925283) (lf 1925283)) (node (lf 8389599297) (lf 8560036937906308562980) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 9003056039848619868208) (lf 10134610055)) (node (lf 61026049810471) (lf 1134990677302771728) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322785372643846045710) (lf 1135001672419377196) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9224444023324234301610) (lf 116010825252920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152768077972) (lf 1117005965339246608) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762974726248130400632852) (lf 9150666024534118629430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 8781415865796572561416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 927831143637172248) (lf 12550660251) (lf 12550660251)) (node (lf 1423172670715281452) (lf 9150503878454858579992) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 9298167929425630068808) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 96761050169356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57728185999397) (lf 107214866481210) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 918828887084204072) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 134154579509260) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 1062939679261163556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803497552822404) (lf 3506497) (lf 1062957271447273532) (lf 900803497552822404)) (node (lf 35737416622097) (lf 123151745089552) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434573) (lf 9150539918246993887276) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 134155384815676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3252619) (lf 10268876947) (lf 10268876947)) (node (lf 135802505339063) (lf 7600770210677578252312) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827033) (lf 8855392020763685584954) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 7231952413996934955016) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302681) (lf 918823944785068062) (lf 1302681) (lf 1302681)) (node (lf 34638307647519) (lf 7527046288075924013086) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 9150666036628746534988) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 1062953972912341004) (lf 2072701) (lf 2072701))) (node (node (lf 837764100167843978) (lf 113262784528448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035269) (lf 102258876825640) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1004399484933111844) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 855775192826740774) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 1071947978161750054) (lf 90117)) (node (lf 1417261) (lf 131954482479168) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 109955995140136) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 950352991003951142) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3293509) (lf 1098992666072973372) (lf 1138699)) (node (lf 62125695672361) (lf 918828887084204048) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 9298239971626505338924) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1062965523690389572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 105015642742935) (lf 819738698689347608) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 9150666026733141884986) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 882780298319200264) (lf 16846332147) (lf 16846332147))) (node (node (lf 303139) (lf 1008913529518686238) (lf 303139) (lf 303139)) (node (lf 105015844192414) (lf 9297933719155262193694) (lf 105015844192414) (lf 105015844192414)) (node (lf 2072797) (lf 9298167932724164952142) (lf 2072797) (lf 2072797)) (node (lf 8389369917) (lf 765690006005432334) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597579) (lf 3195173) (lf 882798990016872490) (lf 1597579)) (node (lf 59926672416781) (lf 1117004870861127756) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 1080976068271767592) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 116009885728810) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121270329483268) (lf 3539279) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16107577516) (lf 900822184887795728) (lf 16107577516) (lf 16107577516)) (node (lf 114912858317001) (lf 1117004865827602478) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449731119) (lf 639585917903945736) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 107214866432016) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 9297933715856727310360) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901657) (lf 1008919572671742016) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028053) (lf 8707800026287440527368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1026915284114751620) (lf 94568939257900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 954849988058808350) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 950352988990685192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024113) (lf 747678906030800916) (lf 1024113) (lf 1024113)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 1071953475719888944) (lf 11074183301)) (node (lf 34637904994347) (lf 1135030264486920288) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960662733) (lf 1135001672419229740) (lf 130306960662733) (lf 130306960662733)) (node (lf 8255266859) (lf 1062965522348212272) (lf 8255266859) (lf 8255266859))) (node (node (lf 927828394254614662) (lf 3408225) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416606357) (lf 1008916274136809488) (lf 12416606357) (lf 12416606357)) (node (lf 696403) (lf 954863182198341686) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 7010510420318724866056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563877001) (lf 136350381572112) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 954846689523925016) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 8265060189303468556360) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 1044925280483049484) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 123158389325870) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9298113863140357341214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 122606955347980) (lf 7315726437) (lf 7315726437)) (node (lf 8121098305) (lf 792723698397610020) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1122313) (lf 3473719) (lf 1062950674377441336) (lf 1122313)) (node (lf 61027123585063) (lf 1080950779503951888) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858267791) (lf 9150485875051465343020) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630988) (lf 1098994319904112696) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422724115) (lf 3260781) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 1135023662652096528) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 927843783054721082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 7674638242969750470664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 1080971123154092056) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 9150539907251877609496) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 8265069198701746569292) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 1062946276330831884) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57728185999369) (lf 954870335869190202) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1135001672419213352) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 116008006680590) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 765703200144965670) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 8707718977986822127654) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 138551552344128) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 123151745286184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 950360687585460262) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3424585) (lf 1071986461069115452) (lf 10403045515)) (node (lf 35737416572945) (lf 1116987273641295888) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843418185) (lf 102258876825646) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 1062977070374420584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 918817891967893528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 954873077803057216) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 1071931485487333384) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351843) (lf 1134996726899245086) (lf 1351843) (lf 1351843)) (node (lf 12819284126) (lf 1116979577059917854) (lf 12819284126) (lf 12819284126)) (node (lf 1843297) (lf 8855446078252865290324) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 882783596854083598) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1071950177185005610) (lf 872488965)) (node (lf 59927477723149) (lf 1008919579315667022) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 1135023662652096552) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 950373881993625642) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43432789811215) (lf 3391829) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289668611578869858322) (lf 1116994970222805008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595529) (lf 1080987063388209198) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 666607515668217864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 13086752784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136901614297241) (lf 819738699360550936) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 1008922871206674496) (lf 14564368537) (lf 14564368537)) (node (lf 139104664461525) (lf 9003074032256896827400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811084653856798556166) (lf 918828892922937388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1134993975837982750) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 116007604027400) (lf 1876163) (lf 1876163)) (node (lf 991329) (lf 8560081965106489327636) (lf 991329) (lf 991329)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 8781505959779352690736) (lf 2617319431)) (node (lf 26941189316623) (lf 774702701744422928) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 900814488306450476) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726091) (lf 950360688390766642) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 3539297) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443138197) (lf 927853678659469328) (lf 16443138197) (lf 16443138197)) (node (lf 1728659) (lf 1135007169977516086) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 6494019600652427411464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 878288798956634136) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 1134990677303099416) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 8265069196502723313736) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 792726996127137804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 138551552344110) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 9298239963929923944478) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 116010825220108) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 9002803831672416895012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 936853181466918972) (lf 40134926016521)) (node (lf 91277957943850287122137102) (lf 3087335440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 8855355984270085161004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623227781164) (lf 116012436029500) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1117024657037197328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 1116994970222854202) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 9002803816279254106120) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288063580368977934) (lf 774708756708950046) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 9298239960631389061144) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 8265096220299510841420) (lf 6241820749) (lf 6241820749)) (node (lf 1007675) (lf 104457765879820) (lf 1007675) (lf 1007675))) (node (node (lf 32438747504683) (lf 1116999922454822970) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 136347495284776) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1071972719321268238) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 7231916403891613597738) (lf 1335429)) (node (lf 33538124898317) (lf 1008916280780783688) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 918844280247222312) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 950367284655325222) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3391821) (lf 8560172060188781084734) (lf 13624500363)) (node (lf 91880723694654925561987088) (lf 123151745138704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418129) (lf 113254932676654) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 765686706262343688) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691241495) (lf 89620398407696) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 1116976278524985368) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 1135017065582231616) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 8560145008904202862600) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351717) (lf 10939269160) (lf 1351717) (lf 1351717)) (node (lf 4362592317) (lf 8855256897381701435422) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 9298239993616737894484) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703836) (lf 1071934784022216718) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 7231952435987167510576) (lf 2483134469)) (node (lf 130304007577765) (lf 1080980469741125716) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1117024657037197352) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1098994318964588586) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81605370723237347941498886) (lf 3424599) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550856883) (lf 116553870213136) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 1135039055815114798) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436235982) (lf 6493992579054663139336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10330573028832560971784) (lf 113262784528400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638710399027) (lf 9150404799263056248856) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 1080987063388209216) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 855761998686830604) (lf 2023543) (lf 2023543))) (node (node (lf 100066766635142) (lf 1008900885470511148) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681079912863791333380) (lf 7822338308443889827870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 950373879711924232) (lf 1892547) (lf 1892547)) (node (lf 794689) (lf 747687702123823140) (lf 794689) (lf 794689)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 8560226095687728234544) (lf 10134560903)) (node (lf 61026184060943) (lf 1008889885857349648) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1008900880973955116) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1062965522482430002) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443023509) (lf 1135019264605519888) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 8855392018564662329398) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 7674611221371986198536) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269899) (lf 107212584779800) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 9150485864056349065240) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827019) (lf 8855392028460266979400) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 1044928579017981964) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 26940786647049) (lf 1080963977066709046) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 837764092583575592) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 116012436029452) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 882795691481989156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209030) (lf 3326269) (lf 1098982770468175932) (lf 79791760605869320014209030)) (node (lf 62125695688749) (lf 112155286634512) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 9150512896649229615148) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 129757338239036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46730922074117) (lf 3228021) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802102669491) (lf 711652307095502872) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 9298059835337991585850) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 8560090965708674318344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819095695) (lf 107212987432990) (lf 12819095695) (lf 12819095695)) (node (lf 34638576082975) (lf 900806791724859422) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 8855446073854818779212) (lf 15101305037) (lf 15101305037)) (node (lf 16846315707) (lf 129749620326412) (lf 16846315707) (lf 16846315707))) (node (node (lf 90068884532266470469812234) (lf 112163272884288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 918834384642424872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 122605479100436) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 7674674288259443916838) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 8781442906086034505770) (lf 1335431)) (node (lf 26941055082509) (lf 1135017070347386952) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1080973869248479272) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 950356289807319082) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797105876965343236) (lf 3359055) (lf 8781695118660283990078) (lf 9887797105876965343236)) (node (lf 91882494649641645491159056) (lf 100059853537296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192721) (lf 136347495432238) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 936823494652559368) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 107213926793232) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 7600833261072361553944) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1080976068271767616) (lf 6510288969) (lf 6510288969)) (node (lf 16712114419) (lf 8560172030501967134728) (lf 16712114419) (lf 16712114419))) (node (node (lf 10773348921001831055364) (lf 131952334995496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575929) (lf 8855274911780210950174) (lf 4362575929) (lf 4362575929)) (node (lf 827427) (lf 9298276029010826690656) (lf 827427) (lf 827427)) (node (lf 974959) (lf 8781587005880947834894) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 882802288551755824) (lf 4630814725)) (node (lf 129754184655018) (lf 1080987068958376032) (lf 129754184655018) (lf 129754184655018)) (node (lf 114912724082885) (lf 94562295332908) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 122607358148656) (lf 1925227) (lf 1925227))) (node (node (lf 927828394254614662) (lf 3440987) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308986035) (lf 138546787123216) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898670284) (lf 8855274924974350483510) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211053) (lf 8560027915313891016712) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268876937) (lf 123158389325840) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232299) (lf 9150422813661565763608) (lf 67624059232299) (lf 67624059232299)) (node (lf 761931) (lf 1135039055815114816) (lf 761931) (lf 761931)) (node (lf 16712130803) (lf 765702099425329164) (lf 16712130803) (lf 16712130803))) (node (node (lf 1035927981061849222) (lf 1116987273641295907) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 9150512888952648220702) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 116009482878988) (lf 1990851) (lf 1990851)) (node (lf 8389533793) (lf 6494019616045590200356) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 8781713125362212110384) (lf 11208351879)) (node (lf 34637770743823) (lf 774706000279355408) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 7600959372857044434988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 950367285863284792) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 3342697) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152365310100) (lf 1135020364117164048) (lf 134152365310100) (lf 134152365310100)) (node (lf 134704738771093) (lf 9298239977124063477814) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 6789194527430081380360) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767532) (lf 9298077831044803428376) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056403) (lf 9150666034429723279432) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 855780690384781324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 900827140340645946) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 927836086473162792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 950352989393338382) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 1071946878650122276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3547567) (lf 1071964470836232252) (lf 109960357789828)) (node (lf 62126769446959) (lf 131948911853584) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523155985) (lf 8855446056262632734764) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 1071979319612260414) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220755) (lf 3449251) (lf 1220755) (lf 1220755)) (node (lf 101717107859607) (lf 8855148807692109463576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777863) (lf 9298113878533520130106) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 7674674271766769500168) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1843359) (lf 918841536971112478) (lf 1843359) (lf 1843359)) (node (lf 4228309039) (lf 7600833264370896437278) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 9298239989218691383372) (lf 16980353237) (lf 16980353237)) (node (lf 8389615677) (lf 1071961172301299724) (lf 8389615677) (lf 8389615677))) (node (node (lf 1053944578930204834) (lf 116561319460928) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455598217) (lf 900822184887795752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 116009483075620) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 882796790993616934) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 1098969576328626214) (lf 90119)) (node (lf 26941055131685) (lf 136350381572160) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 112155286831144) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 950356289538883622) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3342661) (lf 1062977062656868412) (lf 1006739467)) (node (lf 35737416605713) (lf 927836086473162768) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412305) (lf 9298276000423524368428) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 1098994320709419076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1745045) (lf 3383707) (lf 1745045) (lf 1745045)) (node (lf 135802505322663) (lf 837753097467265048) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 9298276008120105762874) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 936823494652952584) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 1080953531370700830) (lf 319523) (lf 319523)) (node (lf 12819316918) (lf 819741997224280094) (lf 12819316918) (lf 12819316918)) (node (lf 1843423) (lf 9150666037728258162766) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 792711603769704462) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3227941) (lf 936842186350624810) (lf 1597587)) (node (lf 33538124849165) (lf 1135019269370642508) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 1117004865827602472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 122606955495466) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 1966257) (lf 954865381221548048) (lf 1966257) (lf 1966257)) (node (lf 123709085573325) (lf 1117005965339246638) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 7010402333927667777544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759301641) (lf 4295254032) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511308769138242404392) (lf 83567179055128) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272277) (lf 1080977167783411776) (lf 15101272277) (lf 15101272277)) (node (lf 16980582645) (lf 8781587002582412951560) (lf 16980582645) (lf 16980582645))) (node (node (lf 1368103) (lf 107213926957100) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1008893184392560670) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 950356287525617672) (lf 1892581) (lf 1892581)) (node (lf 1024097) (lf 6494019607249497178132) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 1098975073886765104) (lf 13221666949)) (node (lf 26941189349391) (lf 1117024662070427760) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 819749694476828716) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 1062972119417978928) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187379) (lf 1080973869248479248) (lf 16443187379) (lf 16443187379)) (node (lf 1745107) (lf 1008906378532094006) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 7231871349203642138632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14564139161) (lf 136352529055760) (lf 14564139161) (lf 14564139161)) (node (lf 138001528610987) (lf 1008889885857677336) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 8855355999663247949896) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 1062939679260966924) (lf 2039929) (lf 2039929))) (node (node (lf 31339370061863) (lf 131954482479150) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 8855446048566051340318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 116010288283660) (lf 7852597349) (lf 7852597349)) (node (lf 8120967233) (lf 7674638258362913259556) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 40133852209157) (lf 3506487) (lf 7231979461982978293816) (lf 40133852209157)) (node (lf 61026049777679) (lf 1116979577059786768) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 9298059827641410191404) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 116011227922492) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422740499) (lf 3309933) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930791) (lf 1080987063388209168) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 954865381221597242) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 8560081958509419560968) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288046537603203086) (lf 1116982327987077144) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592315) (lf 8855446045267516456984) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956932425629850) (lf 8855365009061525962828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 1098975073886666764) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 89462576903014139050622984) (lf 1008913531397734458) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874309) (lf 4295344168) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1004407180038225934) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 8560226090190170095654) (lf 1106053)) (node (lf 33538124898341) (lf 918844288233209928) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 131948912050216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 116009617293350) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3457353) (lf 1099008059235991612) (lf 11476787339)) (node (lf 62126769446953) (lf 1135001672419213328) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388905489) (lf 1008908577555300398) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 1099005866588143720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677910023) (lf 3539327) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 954846689523728408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 1008916274136809536) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 1098953083654209544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 1135014319085289502) (lf 1368227) (lf 1368227)) (node (lf 105015844192414) (lf 1134993975837835294) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401323098192) (lf 9150593983432754987092) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 139105000128748) (lf 936826793187835918) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1098971775351881770) (lf 2483101701)) (node (lf 97318390292645) (lf 1117005970372755534) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 1080987063388209192) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803273) (lf 1044951123436044330) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 3473749) (lf 43433863553039) (lf 43433863553039)) (node (lf 11289920815357227327522) (lf 109955995140112) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 1117015860944044078) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268774) (lf 7674512142180183867400) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560988180) (lf 112161125400592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16711622809) (lf 7379517368183718068248) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 1080980466318344256) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 765690004797243404) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120682653817520134) (lf 918841537910636588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 8855337962174994251806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 122604673794056) (lf 1876131) (lf 1876131)) (node (lf 991297) (lf 855765297222090772) (lf 991297) (lf 991297)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 9002866888664269963312) (lf 2617368583)) (node (lf 61026184060967) (lf 837753097467133968) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472298815690) (lf 918828887084367916) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726059) (lf 116010422599730) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416491669) (lf 1008918473160097808) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 7527172402059630149686) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 765686707470549000) (lf 7584194665) (lf 7584194665))) (node (node (lf 3959676955) (lf 878301993096364056) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 7822320290746845429784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 8855365006862502707272) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 93462515236876) (lf 8121032761) (lf 8121032761))) (node (node (lf 57728185999399) (lf 107214598045750) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 9298275992726942973982) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 14160461836) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 828752495416639524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3195197) (lf 1044939574134423612) (lf 40134926082057)) (node (lf 1450033) (lf 102258474024976) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 9150503889449974857772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 122609505796156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1135039055815114768) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 1135009369000771642) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 801715504489578504) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551816850382935736334) (lf 878296495940796446) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638576148527) (lf 9298275989428408090648) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 8855392030659290234956) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 107756703416332) (lf 16980599027) (lf 16980599027))) (node (node (lf 90067113590792198824411146) (lf 1135014320964337722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 138546786975784) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 1071979316391034894) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 801731997163995174) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 7674638261661448142890) (lf 1597573)) (node (lf 59927477723179) (lf 1080973872671359048) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 927851479636181032) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 950373881725190182) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 909820593553129611) (lf 3440973) (lf 8560226103384309628990) (lf 909820593553129611)) (node (lf 91882494649641645491191848) (lf 131948911902736) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192777) (lf 116553870213166) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 792708304429219848) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893331) (lf 89620801110032) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 1134990677302902808) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 927853678659469376) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250566740) (lf 8707718961494147710984) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10773096719422698307588) (lf 13086752808) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356228145) (lf 9297978755151535980574) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 9298276022413756923988) (lf 843877) (lf 843877)) (node (lf 139104597410012) (lf 8707718964792682594318) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7674674293757002055728) (lf 4630618117)) (node (lf 96768634470564) (lf 1080980471888609364) (lf 96768634470564) (lf 96768634470564)) (node (lf 100344827885064449117683724) (lf 1135039055815114792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020816129425608) (lf 950357389721616432) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124955787) (lf 3539287) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388627) (lf 123151745286160) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 1135043453861691438) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407344877774) (lf 738665109706276872) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893321) (lf 116559171977232) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399019) (lf 837753097870065688) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 1117015860944044096) (lf 14564270233) (lf 14564270233)) (node (lf 991351) (lf 765693303332175884) (lf 991351) (lf 991351))) (node (node (lf 126456052375714) (lf 1008913530458210348) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 8855355976573503766558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1004417075240370184) (lf 1990891) (lf 1990891)) (node (lf 8389599345) (lf 7010510435711887654948) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 8707908134668730171440) (lf 11208302727)) (node (lf 34637770743847) (lf 1080947480969019408) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 1080958476085624876) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1071972721737187378) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (node (lf 101167016476820) (lf 1008919572671741968) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974726248130400632900) (lf 8855446061760190873654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 8560054936911655288840) (lf 7584161873) (lf 7584161873))) (node (node (lf 1532059) (lf 918823944382414872) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 9298059816646293913624) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056415) (lf 8855446071655795523656) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 1062942977795899404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128485) (lf 1080971125167358006) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 94562295316520) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 127557509644300) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 936838887815741476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 936856480001851452) (lf 79791760605869320014209028)) (node (lf 35737416622121) (lf 113254932480016) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 9298086849239174463532) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 130856044576828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243006692703223812) (lf 3277173) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091751) (lf 711652308303462424) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557378146326) (lf 8855355991966666555450) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8892402629997261095088) (lf 828737102253850632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014032031887) (lf 900809546275553310) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 774706001621647390) (lf 4228341807) (lf 4228341807)) (node (lf 16980386013) (lf 9150593979034708475980) (lf 16980386013) (lf 16980386013)) (node (lf 16846250171) (lf 130849266171916) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815948431499) (lf 113254932676643) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 1080963973643681832) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 950352990869733412) (lf 7047274535) (lf 7047274535)) (node (lf 3211535) (lf 8560118003799113007142) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 9002803834970951778346) (lf 1597575)) (node (lf 59926672416805) (lf 927853684363739212) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1117002666804314152) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 1004399485335765034) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 3408207) (lf 8781713133058793504830) (lf 81000834017446539126980612)) (node (lf 91882494649641645356941328) (lf 954863182198259728) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 101553901283135817486237712) (lf 138546787123246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210991) (lf 6272532570977943535624) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671546503) (lf 13086605328) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 8264916047727113371672) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 1117004865827602496) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576213) (lf 8707745983091911983112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348923200854310916) (lf 94568939110444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575921) (lf 900806791725056030) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 9298276037806919712880) (lf 876647) (lf 876647)) (node (lf 909375) (lf 8707908115977032499214) (lf 909375) (lf 909375)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 936845484885508144) (lf 10000343173)) (node (lf 129753983303844) (lf 1117015863829921888) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323595) (lf 1008900880973807660) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 1004407182319927344) (lf 7449976939) (lf 7449976939))) (node (node (lf 113259295359110) (lf 3473755) (lf 113259295359110) (lf 113259295359110)) (node (lf 133603213631667) (lf 918844280247222288) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670280) (lf 9297996782744185028662) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 6494001586253917896712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393365) (lf 131952334995472) (lf 12416393365) (lf 12416393365)) (node (lf 34638576115755) (lf 900803493190172696) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 1135043453861691456) (lf 761883) (lf 761883)) (node (lf 16712130791) (lf 792723697592205324) (lf 16712130791) (lf 16712130791))) (node (node (lf 26940786663461) (lf 1116987273641484332) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 9298086841542593069086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 122606552645644) (lf 1597603) (lf 1597603)) (node (lf 8389533761) (lf 765702100633337892) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 882806686598266936) (lf 13355835527)) (node (lf 61027123585067) (lf 837756396002066448) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758518798) (lf 7822320301741961707564) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930605) (lf 1044951124375568440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134152767963284) (lf 1008922871206674448) (lf 134152767963284) (lf 134152767963284)) (node (lf 134704470204565) (lf 9298276005921082507318) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 792708305234821128) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627467) (lf 954870333587488792) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114732) (lf 9150512885654113337368) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728667) (lf 9298239987019668127816) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 882802288551657484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31339370061833) (lf 918841538850160698) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1008900880973791272) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 950356287928270862) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1098968476816998436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803497552822404) (lf 3195205) (lf 1044949469739221052) (lf 900803497552822404)) (node (lf 62125695688721) (lf 138546786926608) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 9150593961442522431532) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 950373883738456132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253525) (lf 3187075) (lf 1253525) (lf 1253525)) (node (lf 135802102669479) (lf 9150296712871999160344) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 8855446063959214129210) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 15100797081) (lf 927848736225869854) (lf 15100797081) (lf 15100797081)) (node (lf 4228309023) (lf 7822194193255813709854) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 9298276018015710412876) (lf 1810645) (lf 1810645)) (node (lf 8389566573) (lf 738668408241160206) (lf 8389566573) (lf 8389566573))) (node (node (lf 1053936882281627786) (lf 123156241842240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668906181) (lf 954865381221548072) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 122606552842276) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 936839987327369254) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 7674701309857208188966) (lf 155655)) (node (lf 33538393350187) (lf 136352529055808) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 113254932676648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1004399485067329574) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3375433) (lf 1071984262045827132) (lf 2885787659)) (node (lf 62126769446957) (lf 1008900880973791248) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434513) (lf 837769590141796398) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 1062965524495695952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 3441023) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 83567179005976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 918844280247222336) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 1044909887320457224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 1080971123556745246) (lf 352291) (lf 352291)) (node (lf 105015844192414) (lf 837756396002197534) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827023) (lf 9298239990318203011150) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 7010555459613533536270) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1044928579018129450) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 954876381639639118) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 1135019264605519912) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 950363986388828202) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 17043571204107) (lf 3293521) (lf 17043571204107) (lf 17043571204107)) (node (lf 16107577516) (lf 1008908577555300368) (lf 16107577516) (lf 16107577516)) (node (lf 132505178595533) (lf 1135020364117164078) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 7674485120582419595272) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 10939269136) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 927825091356901400) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1117005965339246656) (lf 14564368585) (lf 14564368585)) (node (lf 16712114405) (lf 9002947931467330224136) (lf 16712114405) (lf 16712114405))) (node (node (lf 30239724216359) (lf 900814494413422636) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 1080950779504230430) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 950357387037261832) (lf 1925349) (lf 1925349)) (node (lf 1024065) (lf 765693304540315668) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 7231979457584931782704) (lf 13221798021)) (node (lf 61026184060971) (lf 1135039060579942512) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132676) (lf 8855274919476792344620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1071979318672736304) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 12013838485) (lf 1117002666804314128) (lf 12013838485) (lf 12013838485)) (node (lf 1728707) (lf 1080963973643763766) (lf 1728707) (lf 1728707)) (node (lf 7584211025) (lf 7674593206973476683784) (lf 7584211025) (lf 7584211025))) (node (node (lf 119309428007049) (lf 138551552344080) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260109995) (lf 1080947480969347096) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388744587329562) (lf 9150503904843137646664) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8121131113) (lf 1098968476816801804) (lf 8121131113) (lf 8121131113))) (node (node (lf 26940786663433) (lf 136352529055790) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 9298167906335885885470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 122607358050316) (lf 7047258181) (lf 7047258181)) (node (lf 7584096321) (lf 8560081973902582349860) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 22541666230281) (lf 3211577) (lf 7674701319752812838968) (lf 22541666230281)) (node (lf 61027123585039) (lf 1134993975837704208) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717199) (lf 7822338316140471222316) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 116011630624828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422773267) (lf 3342701) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680295) (lf 1117015860944044048) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1008908577555349562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 8707655911099364409352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1288063580369010710) (lf 1116999920173121560) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592311) (lf 9298167903037351002136) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 9150512914241415659596) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 101159096745996) (lf 2056315) (lf 2056315))) (node (node (lf 89464347826477860678582280) (lf 1080966176089964602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120437257) (lf 123151745138728) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1004417075643023374) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 792724797909237798) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 792726996932493354) (lf 1138821)) (node (lf 24741897609229) (lf 927851485340483656) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 136347495432232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 122606687060006) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3539273) (lf 1099009158747635772) (lf 13624270987)) (node (lf 62125695639569) (lf 4295344144) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192781) (lf 109955995140142) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1071986467847127148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3691192343) (lf 3178881) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 1008889885857480728) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 1080973869248479296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 7231979435594699227144) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1400995) (lf 94568939094056) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 6863008537417445982238) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305041) (lf 9298167936022699835476) (lf 15101305041) (lf 15101305041)) (node (lf 139105000128732) (lf 1044913185855340558) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 7674728333653995716650) (lf 4630585349)) (node (lf 130304007577771) (lf 1135020368882270286) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 1117015860944044072) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 1062965521945559082) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863667727) (lf 3539285) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920813158002606098) (lf 112155286831120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085556937) (lf 1135030259721961518) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 8559955857719852957704) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84628054252196339615170568) (lf 112163272884240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136351858475160) (lf 7527091320773662916632) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711950553) (lf 1117009263874179136) (lf 16711950553) (lf 16711950553)) (node (lf 16980549845) (lf 792711602964119564) (lf 16980549845) (lf 16980549845))) (node (node (lf 88859811120685952352403462) (lf 927836092177694764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 9150485867354883948574) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925351) (lf 950367282642059272) (lf 1925351) (lf 1925351)) (node (lf 925793) (lf 1062930883168141332) (lf 925793) (lf 925793)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 7674728336952530599984) (lf 2617434119)) (node (lf 34637904994319) (lf 83567178874896) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472097464516) (lf 927836086473326636) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 950367285460631602) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 3309923) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443187365) (lf 1080976068271767568) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045637) (lf 9298059833138968330294) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695761) (lf 7010528434717234380808) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302683) (lf 878304192119652376) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 8265042148516679974936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 9150512912042392404040) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 855777391849848844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241161) (lf 900827140072210486) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528711) (lf 94561087356968) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 14965768204) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 7674674287159932289060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3244349) (lf 1062953972912341052) (lf 79790579942186610048679940)) (node (lf 35737416622125) (lf 4295294992) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 9298077842039919706156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 127557509644348) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1135043453861691408) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 8265042167208377647162) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 7231925392399170682888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579279) (lf 878304192522305566) (lf 10671579279) (lf 10671579279)) (node (lf 34638576148511) (lf 774706000279437342) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 9150539935839179931724) (lf 8389369933) (lf 8389369933)) (node (lf 16980599019) (lf 114354578489356) (lf 16980599019) (lf 16980599019))) (node (node (lf 90068884532267570048622626) (lf 109962102112320) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135164195684672269221896) (lf 837769590141796392) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 950352989795991572) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 828753594928267302) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 8560081977201117233194) (lf 1138823)) (node (lf 59926403964941) (lf 1080973874818842696) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181279307) (lf 954873077803057192) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820840) (lf 1062965521677123622) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217707533) (lf 3457357) (lf 8781587032269226901566) (lf 42334217707533)) (node (lf 91882494582086001678942224) (lf 136347495284752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750363153) (lf 123151745286190) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 74770817318920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282175639) (lf 107212987154448) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 774702703086764056) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 954875276826345536) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 8781505937789120135176) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773348923201055662114) (lf 113262784528424) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362592305) (lf 837756396404949022) (lf 4362592305) (lf 4362592305)) (node (lf 876645) (lf 9150666047623862812768) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 8781505941087655018510) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 8560118009296671146032) (lf 2483200005)) (node (lf 1062946280693907620) (lf 1117009268907638868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 1135043453861691432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465800) (lf 950360688256548912) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 113810124955783) (lf 3359067) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308953267) (lf 131948912050192) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229322191048) (lf 837769590544482358) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 7010501413119470108680) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 116561319460880) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 7379535382582227583000) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 1135030259721961536) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 792714901499052044) (lf 8121147447) (lf 8121147447))) (node (node (lf 126455045701766) (lf 1080958479508570156) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 9150503881753393463326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1062965519663857672) (lf 1925315) (lf 1925315)) (node (lf 8389599329) (lf 7674593222366639472676) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 8781695110963702595632) (lf 13355786375)) (node (lf 25841409253391) (lf 1116976278524854288) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758551622) (lf 1116987273641459756) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15772246187) (lf 1098994319501459506) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 3228009) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152768077988) (lf 1080977167783411728) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762089264516544363790356) (lf 9298167919530025418806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161841) (lf 8707628889501600137224) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671579275) (lf 918841536568459288) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311917) (lf 8855355973274968883224) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826971) (lf 9150593976835685220424) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 1098971775351734284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31338833158153) (lf 102265520652346) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 900814488306286632) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 129756532932620) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 1044925280483246116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 83572078723204) (lf 3375425) (lf 1044942872669356092) (lf 83572078723204)) (node (lf 26941189333009) (lf 116553870016528) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 8265096202707324796972) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 134154579509308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1243039678052057092) (lf 3309941) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091735) (lf 7379409281792660979736) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777875) (lf 9298077849736501100602) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 7010591485112017682440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 7379472335485979164702) (lf 4228341791) (lf 4228341791)) (node (lf 1843421) (lf 9298167931624653324364) (lf 1843421) (lf 1843421)) (node (lf 1135045111048913082) (lf 134148203708428) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 129205167038635) (lf 113254932701248) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 1116992771199516712) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 950356289404665892) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 9002839861568947552294) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 828755793951522858) (lf 1204363)) (node (lf 33538393350157) (lf 1008918479804039244) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1135017065582231592) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 950357389318963242) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797121270329483274) (lf 3440975) (lf 8707800059272789360708) (lf 9887797121270329483274)) (node (lf 1450156) (lf 1080963973643681808) (lf 1450156) (lf 1450156)) (node (lf 101553901350691461298454544) (lf 1117002666804314158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856700463) (lf 6493893499862860808200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282224791) (lf 107214597963792) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 8855211858086892765208) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901705) (lf 1135019264605519936) (lf 8120901705) (lf 8120901705)) (node (lf 16980549875) (lf 8781532959386884407304) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611185285) (lf 107213926809644) (lf 11611185285) (lf 11611185285)) (node (lf 4362543153) (lf 918821190502973470) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 116007603634184) (lf 942183) (lf 942183)) (node (lf 1720442135784570942) (lf 8781695092272004923406) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 1044931877553012784) (lf 11074084997)) (node (lf 129754184655012) (lf 1117015865977405536) (lf 129754184655012) (lf 129754184655012)) (node (lf 130305886871749) (lf 1080958476085477420) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 950367285326413872) (lf 7315742763) (lf 7315742763))) (node (node (lf 113260302033034) (lf 3318163) (lf 113260302033034) (lf 113260302033034)) (node (lf 8929061901273685835922) (lf 927851479636181008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898653896) (lf 900819985864589366) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 6789149491433807593480) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 131948912074768) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 918817891968090136) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 7600977402648716738632) (lf 680011) (lf 680011)) (node (lf 16712130743) (lf 90163980304396) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338833174565) (lf 107214866432046) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 8855392005370522796062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 116009617113100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8389402689) (lf 8560054952304818077732) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 936849882932019256) (lf 11208417415)) (node (lf 61026049810447) (lf 86865713807376) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920480632667160590) (lf 8265042159511796252716) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722466349) (lf 1062965522885083192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605734408) (lf 3195245) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 1080980466318344208) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 900822184887844922) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 7010555456314998652936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269909) (lf 1008913529116033048) (lf 1269909) (lf 1269909)) (node (lf 1423205656265465900) (lf 9298086838244058185752) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056395) (lf 9298276015816687157320) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 936845484885409804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57728186064937) (lf 927843788759089210) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453701) (lf 1080958476085461032) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1004399483456716814) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8560145024297365651492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109961364447366) (lf 3227973) (lf 1062963868517138492) (lf 109961364447366)) (node (lf 35737416605737) (lf 94562295316496) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 9298167914032467279916) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 1004417079266902084) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841255) (lf 9297870665461944008728) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 9150593969139103825978) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 9002839845076273135624) (lf 7852679219) (lf 7852679219))) (node (node (lf 1843353) (lf 954852741804097566) (lf 1843353) (lf 1843353)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 8855446074954330406990) (lf 16980353229) (lf 16980353229)) (node (lf 8389566525) (lf 747675607495917582) (lf 8389566525) (lf 8389566525))) (node (node (lf 8633913990596238000266) (lf 123158389325888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 1116994970222805032) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1062965521542905892) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 1044926379994873894) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p28270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c141cc80f51e4e3c8c3c28c670342172c1af886f10e21f4c3ea88f311c619a433585a122211b4607a8f271e0a3c8c3c285cb062a3b8c334866b0c761adc36890a51e4243ee2fc86ac91030c547718f05073203d47938f230f0a319c0d085cb1d363c641d18035085e43ec75682c71de21bfc44083b307ba446c3ea88e30cd61adc36890a51e4217e4319511b9e323a6c79180f51e4e172c18a8ee31e0a0e643c290fb1d5a0b1c77886ff11ea1d24388488181ea3c9c7828f230f0a172c18a8ee310fe22043e987d511c223d433591118e221adc36890a50e8a3c84887c5f90c6143fe47588f4a1f710bc01a83a30f0a172c269835f076e43a44374c679e0a03d479390e505323c640218ead09a6319a87cc337220a43dc1ad486d91e620163e9886f06bd1f4633282952242237a14cc3151dc6062c0d185dd0bc63c8479186d103be1bec5ef40f59e0a43e418a90ff0462444474d911b05320c5477182d3059e0b247568efb1de200c41cc818901c60d64435886d10de1f343e887d310aa213440290fb052a0c5c07a42998662446c18a90f921fe08c48888ee303160a6404686b304023c942d790e11d8e06142fb82cf05923bec7788399038a447c88742999d360c547718ea7018e021416982cf1d5a3bec018839901320a64892c7e9224323fc426511ba1f20c54771818b22360cc48928ec7224206dc00b805b0d663a9c1298f24a24b0c54771818b049a092c891cf251d4e02343595121862a3b8c0c585af0c060804792808d04a63a9a88fc2df05c63b1c88ec1b3036a005c2d78200a23743e487f8e9b062a08c48888ee303160b4c16782c91d5a3bec778803107320624071835910d621b443787cd0fa21f4c42a88d5100a43ec15880f505be0b8c2cc859f062e0c6c7638617223306d488bc5ff1e4143fe87c85e7062a3b8c0c581a305a60b3c164800f1d5a3bec77883990312445c1ac886b0f9a43fc42a8ec705c643ea88bc18b066207e287cc3151dc63b4c0c388e7059e0b2477d8ef11e0a3a6c1cc833721f1239e76983151dc6433412288e700b63a9a473ced3062a3b8c0c590cd048e06dc3018f248fb71f6c473510fa21e0a5288ac8fd1059444e86e81f2a2233c8c3698ee2a21f213c0d488318fa620c2468c5a30fb62342886c68d221719243258564a20b0c548828ee2a2133b4c77190cd04860bfc7885107905a23f442551059d36021c10481eca20720bc880c8ff107911460c590ff034616942d38450a1ff003400781b70b5e07f287ec64d03f943ee07182aa84c309541308ed2a1e7062c87948598faa216234bc1550699098613182610d2d43e6043821306b207b487bd0dd10d543d60c581a2a15f062c32690aea1e7003c0d150f1874a011c2f483c2a1df0e9402385e90789202619f86b2862b0c5414f47d98fb22022633ce9b1e3236cc791844b085e08ac633857d09cd437647e883a88a306dc00b81fc889711442a6844aa18f103c1ea8803a18e058218ad0dd1e3217a41198f231e0a3a6c1168ed3033e021c31f8203062a3ab44018ef105923c9c2e58f270f0a3ab401880870c7e080c6d990ef0cd2239605088e50fdf22fc3f750ef874a109c1e183c721db149c478c57d09c5200e01883a5010e061c19b80e303e620ec3e687e71006028407b8427099a0f1a18ac63f030e0b3416382d31df63bc479383370b961e1437f81f3107620fc3e687d310d623c442b835b0e220c5415650dd9d3608b4769808704663c8c31f81871e0a080c2e6842f006a43b4778833703e6437441d50ed806a0e8c16382c91d5a3c9c26980a1076e43ae3f590e991f221fa86ec7cd21b9439e0438217014143960c580470bd2068a871c8f91049438602d81b6a1bf195c04981fea1bb1f9c05048cd8fa623342d146979d4e3c94046865303f91a4e34985a70d2d43660c3804d04ae06aa69fc7f9157f241440a40c189ea206447d88b2817f02fc00b80c088ff2afc86c847f091611d456b4abf9a7e11fc5628479157d34fe69f8d4508f6353269fc493090e34fa581c31f062a0c84581431986320c8c59550db9e0a0e6c77d50d9893212342408d6488ff2b2c567847f15793b663a386cd0efa3672767cecf1db23b7c12e8ee89db3091c1218f169d9f3b2c76c82511d9d435e0a990d58126159274ed0d51d3a3b3c1228ea49d3b093c1218e9ca1ab3b7c74f825b1d95434e2df86a90d214346046864d0401433e477888ca19b3b1c77182411da518e631c85a50c6d3aee0e481bd1d7542f62c284a5083611aa1fec58721790fd61fe83f50a1d432e32986ae88231dd43b985be8817104427d840aa1930e9426e85e5078d2be60548af88ca31944327856495f32bcc0568af8a18f05440a98026a18b230c30fc9011155187630f85950c39055e0ab80948867105421950c3884611c2860c76f0b7d42fe2c383d10836128c23550bd87a211ba85dc585095e15cc2c950b98836111a85bcebd1db6073477246b38ca60802358c6b30b5e1ac285ac13121672054482880a92172074464890a914b07e40fe81550caa195c2b2434b90fa23fc45243498696158c1a450b18c7e1992857c1a3001e07f2856c5ef0c821a92342c5d90c5d19ce33986850b7d42ae33a86870b7d42a636186bd2109429e0898166a14b3c9479186bf1dc5428e0c3825d066a07ba0ccc1830331) (q (ReplayFast.packedGroup 6 0xafc008802501c203ac07b84cd09a63c6417985db078a0fd41e3c5fb0b7d0bce2d38813084e0f1a178c0291d720b1479385d305863ab401b8db31b6a0ca417882f30c720f741fa87d28c6f0b0c7568f0511ea00a475c8183058a3c9c2e98037033a209447c88e1104223f4416804f032236d4888911b223e17b42fa85f71e423c9485190cb0402108c00f808d08d60afc1e883290c6d447e0c880291d72060c100801f011a0afc75382df009a06b288dce9b107600a475c81831da6021c88d81f10c7e19047918f250dc20a9288dced30052096479282a5053e1b8411e51119d360b0c7568f0511ea00a475c8183058a3c9c2e98037033a209c4758807104a23e43f588e1104223f441d882d009e18ec40984272222446c76981f104b23c94323823d053d446e31d80291d72174c3268f230f0a199488cc6b7054944462db85a700523ae401b819103060014004808701ee3b4c26684d30ca63c6479283c70bee00440d682df057d204e31d80291d72174c05080871da6193440950c98d72447a47ac04f05863ab478282c51e4e43240148eb90306174c01b819d104e23ac47a882511f2238488887471e41432637e80291d72060c2e98037033a209c47588f52191444637e85b10b5200a475c85d3214618c43a290c98efe1c42851c0291d72174c35b86e50dd63c947918785223d1f4e78c83a309a60ed2027cee300523ae402781bd1d8e0bbc0c881d522310b9e41f82a991f220940ce404f9dc6013c85182ef032206cc19880291d72016c7538f050552208441288fd11f220ec43787d31da6091404482e68fa700a475c82190fa5428e02782ef032236c42d881b49b63064417782bf003206ca404c1910b5e16d40dd8019057d1f3e7928f110e27190485144d19046448414a433b8322005c00f81bb0b620afa027cee303223b1c027824b219a09341248ea71e4a3c440468808809f3b8c02788fd10423c14154c0291d72086415482c51e4d0ba60148eb900663a6a154c1830ba6065a027cec71dc60c3c154819100523ae40c1882d10760b0c1628ead1e0a3c9c10c91110f9e3b4c864833b066a0ce43bf80291d72060c01b8195104e23ac47a85d31b62446c0f8859d0b4219140d481ab0e221c4c027873709a20ba42a3885f120222e288dc0871d351f3e0148eb903063b8c7828219006e065441288f911c2174c88d86530c9a1f3c893511b80523ae40c18ee31e0a086401b8195104a23e43f58e9b22363a9c0468200a24f3c8c79290a5223f18f4332511b810a031c04c511180523ae40c18ee304323ab401b8195104a23e44378ec7066243243e98ed2a19320ec41681ef03da167400281aa8fa70cc419f8f1107220d622ccc82511f221bc1ac42e7830608140f642e1810e00a475c80330306208417081f10b2e0672170c82100523ae40198f11030620fc3e9885705c23b1c0ce81950b32174c0df8f271df63c1419a82c51de20b9c156433d8a4e143a170c82100523ae40198f1122223c8417081b91de10c0636e8632837317fc0c680291d72060c6d98db5033a17042e785d30baa3c8c7938f190e0a0e942df86710c6218cc3a783f50602017c0dc42e1a2223c842ff818d104200a475c803303060cf40ce85990b82173c2e985d5055a0ac47918f271e320b7c17080e303723bec756800d0eaa43243418630a22320840148eb9006644160c185c9033943e603081b88ecb0114864475d8eba13f43b248d791f2235a86cc15d02b6009a633cea70c06016c0dd48f78dae185a473c5f90c8e1b743564881830e20b441d81ab000a07c23f4c8ff0fd121ce3698f2290ab15fc3c748139e461e1433447ed907e20c486c47dd90d60d623ecc5b50d591f3e3c28f228f971f2c005478d84a20a52335c18505c60ab2222c82d11fa212c149443f8f9e002a18ac5e30d1d0a6647c88e081eb111421f856480530c54771802900633a6c10f8f0480533c1407a8f27053200c401480471e32010c756877f0cd51b4647e88548cd7134c2e88efb0da21f34071866a8da31bfc335c2c11de1172e098839d8fba204a018c2991df63c1407a8f27062a3b8c3358ead0f1a3c8c2e587850b361b4c1ce82c11de21bfc07187d91d3600c41af87cd10e61f6c36847d98bba068437d8c828fab157c22647cd8e2603dc3ec88f68da31e343358ead01ea3c9c26684d31e320e941e384270da11e363358ead05323bec78280f51e4e062c2f181a304620b0476988e71de2061c19b86ff01c60ac4882885711f220fa335c299059a3bea2cdc78d0a9e1e5214ccf0501ea3c9c18a8ee307323a6c33582990b2e166c2e88f1921ca08c476988e7010e07c441d87cd10d63c14793877f06bd0a6678280f51e4e1dfc14c471580ba143a14cc66b0bc63a6c18a8ee31e0a0e6407a8f2711021c5414c8231058e3b4c4738ead030e021c018835f10d621bc43887cd0fa61f5441d88f30fda07c405085a1084e1c4c26684d31e32238e1d283c68e2b0c547718f05073203d4793804700863c6475684d306be21bc3e988f30e921c52440c30f01ea3bc4440829900860b62440c1890cd60c547718f05073208c476988e721f121b6030850e8cd7220402383a5062a3b8c782839901ea3c9c791878518ce06842e5866b084e0f1c87884cd0a4e238c1638ef10dfe21b438948e39b6623c2335c3151dc6) (ReplayFast.packedGroup 6 0x3a9c769819d1e4a180c0da459780b606ca018c0e100623b8a1adc04f1df600a475c80e11dc607441ad44d1809e3bec0708ee3072a00a475c81d105e23b4c10282430372208c47f884d052a13443648f2489a3013c77d80291d72038477181d105e23b4c1218395040a06e441188ff109a0a54439860301c23b8c1788ed30486013c77d839500523ae410281d10372208c47f884d052a1adc32386ac85e3013c77d80e11dc60e540148eb903a20bc42688ea71d360d6e10d80c703720d6c14944d184b6013c77d80291d72038477181d10322023486881f90d66080c85284d103710d6e890882285e3096c0708ee303220944127912284b7013c77d80291d720384771833104b63c441ca8f05043216640dcc04f1df600a475c80e11dc607440dc425b8662013c77d80291d72038477181d103060cfc76982050372208447e883b04b63c94123864103dd096e0278efb00523ae478280e11dc63b4c102839903a206e441288f910de0d6c3bc882311fe235441088fd10760bc42cb859d0c7e3c8c3e7823504b51f3e0278efb00523ae40708ee303a21adc36e8f210e271d3430b42f181c23b8c0148eb91da608140c8818303e607bc04490cd2212319a12dc04f1df600a475c80e11dc6074431d85970b3a18fc791868f0bbe175c7938f210e9623da070cf0505e2096c02790db01c22f521c7c6c10c2d0d7e30186ac855302442b2425b84b6013c77d80291d7206fc0ec8ec705523c8212dc25b11ea3a6a174c5330a1d096e12d8f1101c2013c77d8f05071e0acc622837b1875098632681fa84b73c44070804f1df606440148eb904c206fc0ec82e91d8e3c8476982e11d4e096c78282f1066a30e2130cf1101c209847698f0505e20cd45e942619e2203840c880291d7209840fd864d1d3608a4791426181c206445e781f903f6098400b85af036e3b1a174c0e1009e3bec0c880291d7206fc0fd8ec70b5e0ba2178c02905e23ae21a0c50d02910ba60fc8017036d0aa60c882ff0bfe06d20cec64104be02240f840e181c23b1c0ce805b06823b4c1018f05055206e441088fd107606440db81b30c060bfc3e742e18bfe4382154c04f1df606440148eb903b2445c0db419d81c23b1c1a08ed31d4e067412d825f05c23c420cec3411da602240708ec7040600a475c81831e0a0aa40ce81b9104223f441d81f10c820b86792860306bd06e60148eb9030606e20cec20300523ae40c1819c8553013c77d80291d723c140708ec706823b4c101818303b23c842ff835f033b3c4419a81ed107623f41708e9a81c30d047698203009e3bec0148eb9037e03840ce8ea7009a095c0c182e9035616542ce819705521f4a174c183105a20bc47e88ff104220f40cb85970fa503860148eb9037e080c0c18f1105ca3c1407088fd104206e61748194833b013c77d80291d7206fc38983411da6067479281b90406013c77d80291d72436c4038f210dca43ea31bc805104906760278efb00523ae40df82030306190412c85f70c6e06a447e882f104223fc41e81f100060672438c0590a1d1c4e16f871290cf23ac4384807830617243a68197064a208c47f8866837306e474d47d38112095c0f8471382e60e2a31bc2590bee22021afc19105fe06d20dcc63b06823b4c10180291d72060c019808706be3c8c3238f051e4a067441088fd107607cc0f88713066209647888ec705fe20220cec203009e3bec0148eb9030606740ca85c9037e3c840dc8ec68b8315c4271435f80520d0432d823c86833a6c7828203045e3c8c3c080291d72060c2e78033009e3c140ce882511f221bc86d835e85cf02340fe42c58b061e3a07bc57b0f1d0386416883b01ed013e0148eb9009e3c8c07082271e0903860278f2300523ae41628f270ba6038419881831e0a1e1431b80290fa63ae2154d0dd1041013e070804f02aa0aa2027c0e1009e00a475c8183068e0d047828ed31e220b0c162820d1d5a3c9c01b85d3033a208447e883b0e263c9437088068553013c0c880291d7236cc6da82e7084e03d478c8e9b0baa00ec2e088f50551220e45f888291eb00a475c82251e090aa60148eb90306028415487ea8b83020c0438ed3045e43f2173c0e10662013c17385c1100f0a9402745c1845e3b4c74d808700523ae4019820303061bac3708f211e4a1704320911310410b9e070804f00523ae4173833f1e0a3c4474d82250066201c370879d1e49201e78280e106621a4c4038779104a23e41c9886f06b5204e88a8820900f00a475c81830b823c842eb86910b5e18c43aa8f270ba606723e9c03705863ab22e0c029220a3ae2179c18303390b9e7698e9b00523ae4782820d01c20cc402781830066021c17986930dd61b847908f250b920b9a179c0291d7200cc782820d01c20cc40278db31b6a1de417985c10d22192c334c5830ac91706070833100523ae40c185c10c6f067441288f910de0d72179c08700523ae40198f05041a060c37086790cda3c9417982e78c820b9c0f942f380523ae46d98db50baa172478c8f2101ea1bac34840e180523ae478280e105e3089474d40f784aa0cd40f781ed0b3a00140d740eb8c7e19a2070c8f500523ae40c182c51e4e174c1618ead006e067441488bf1106209c4758807104a23e43f588e11e0a013c0c88db31b6a3a6c6d88ec70c6e070c79090a305e2))) (q (q (ReplayFast.packedGroup 6 0xc477842bf83220afa170c18d05c1203e0c790de88a308b422847d78a5a42ea26fc825162e268c26f8c570fae29fc2bb8be3189601b429183230b0a05ec62c8b7510162044085912b120a23bc2c98815111a13ec292911b18a2313c4078c4d091a44ea407d0bd014a30ec0b547d789be315c3d48c5489bf15dc2c28b17104a14bc2c98a7f02f611cc0338b7509be2f8c5e984ad1896313462785210796105405584591136241444387f910160fc406e81df18b1137e58b85770b0a14bc0bd8b750216209453f80670b263154153828f22ae312c03f86111dca137c1878317188a450c39f875f0bb218cc2d785f90d1e3ba435d8ee689bf20942bb85850a5e29fc62a828f162e019c153859302f62dd4085915700fe369462586111dca14842398c592242203c408875511f623bc3fe888d01ba0fcc05583ab189e137c25287d6a2af11cc85d84a9189a313c20a80ab01ba1fe44828815113605ac3ce845a98b305ec8b581308f171d7c3ae91130e761e2a4d2c5330c5a1d824d1d15d1346455a0bbc58902ed268e62987af18aa268c4d287a518b22f662c1872517b21d728b5c10b16e9138e29484e28c57160c29987250ebe1d743c7873d0c564522271c57d098a0414271515da2ae314c8ae91698f4a31628b3c3d30a1d45961d683eea2c705948b0c54308b1138e39484e296df043c28e813116de16628aed15d22b5457e20d844ca2bb2c5c412915d189601b4294875718a2159c187851d065231142cd810f0262203c3d788fb18aa231433f8599091231328aec53322b7268c4d287950f5e31528acc5330c5a1d6a3cac5830e4a444c3c787952291455e62991558f56315a86dc57d098a041486d51538bf618d23cac6790e5a1e5243fc66705330a6443f4bd38b0a2f4a8a8c5dd0c65453e0858166a29b1c943af514b960204c28a4c76f0eda16fa445c8fb111521e633c9148903b207443c83a0a2131c9488451498cda16fa8a3c57517c531f63d687b318f9215e47c8856a28b19fc2cd51438e7e1c94194875ea2831cfc1958762a27f1c94196875ca27b196c3c8513b8c2601ac1d683f297bf14ac5ef5139a252221a26bc4c309ad44de26f8e9b07761a4289ad1290ff144ae2398be3095a12cc89a8c4b189e313444380ab07961054482912aa26b2f8c2568c4b2236313a440c529110144ce2f1859aa2130cb4884513183160b5a61dc37f18751f5e62683ad18a1068e16b81a305b10bae43082ea8017002c45f87d697bf1cbc5ef512f8bae16fa43dc37d214d068e02181a2900321ec400512d96021ff2895c89b08b144a6482889aa24f1dc4392878ea2470a341458a88a243209403f8edb21fb019c0358b188267063c87e4129826613ac094511f86f643ea440c4c511013a6e2628e9aa237184c28f806b079612041f8511789fe14343af51138e7a18843ad51098b3644243af48818e462202888d001085a3d225efc4c50af62f7a85bcfeb03c642da884c6790cda29a2424c87b109143ee0d382eaa1f312ac1fe4847921223bc42350ed8a9e15441a650db8e5e138a868c465017d430626290eca147130c1d684d490bb241442e4db5879622c648288b109e923c626288f097c7161425a852d0b252f8648488a191de22825eac069026103de39780f6904b20945f087ad17a92f7e08084e297bb13242b24bdb8bfe18ca5ecc6210f161db43c74bd38ae612cc2c9478b8c4e1e2c2df4bd189e204aa4c8c06902551e2e336876f0f15263e028807a910315ec27145c1898a170240fc87b103d20965ea882511021d744c789910f4e1ecc3d88be317ba2f7c2ba85850a5e189c31085930ebe1ba439d90c10f15218647d886096df2314580c8fb101d29a639e873b0b7d22065ea888116de2f645e8832b1602042c41287a714d22f8c4508bd711de2f4c40d883c97b320943d38a6917c622845eb88ef17a6206c6da488191022f525ebc583214529a63d387b30f622f8c5ee8bdf0aea1614297859308e612cc25684b514d22f645ed8bd7219b105405590a587961162851c7710f1d23ce47c88f290ef21dc40a4f278bae18ca77dc25f20853b4e262857909c53ab626284e29d370ee426f4db5822620f26d8c4c509bd319e859812c8103042c41e407f80fe00340404c398aea1e3a180c5f90bae0c025e7c60b061e1d8a481c06907dd23de38d87270b7d23262c1879090ef2414460482590ee2092403c5190986201a43cc8c910f123d6299862d0ec52356482890291571dc4444c57f0cfe1e42440c7b302f62f72183c73f023e0acc194830690ef1e9c5ea487387a2103a41ec363029a059a41dc3f3105b22ac4808888904b1c945f1480789b204b4402c8ab12022032390c7170e4216fa3efc8c910391f3e40a890510ed167639485290ebd166628e858c8b2f0c84291813089a301c441688fd0fbd0d6e30386050a1d0bc632986ac84b717143a386168373063430390f881c316e42d78055036d013e2eb86908063013c77d80291d72038477181d109a200c40dc90cd046a2f3a0dcc35b1d4e1344763825b006206e441088fd105a013c77d80291d72038477181d10322060c178808d1e221acc792824d0bee06a416f838486b71344763804f1df60384771824b1d360e7c1ad44d184b600c40dc882111fa20ec0c880291d72060c2688f1105fe202419d85970402) (ReplayFast.packedGroup 6 0x3d0e7a1820704323efa7a1cfc7041a405a108c2111fae3dc410d903e842308447b082191e850846112821f1f8d03a616e80e9057d083e10792051e9a084479f5205842e4812107cf731fb2083c8144fc1a426084c1128fc0a4273d541068f448307070c0c15211838607247e1520f827601da36ac6d50c311abe23286aea41b06340dd801d215546162899184a417200446548778a2621da904c4a50b25481e7ea8f6f043640f2902c2291f79480e32981fa9f63073c7d8520188b614ec2c651ff816e02d401351fd8df6119437951fb8b4e1aba8fcc57d1b61476e8ed88c28a7f206c450881901560f2c459853f08b147de8558790a3eb108c01351f38c3247c645d882aa3df15fc8f6c68b0f2123663f288d8a3d7105422d51e984e23d628f3c7a915c9047634087908233047408c51e591161d1c1f648658b6a1a423efc7df10c931462b583ad18a145e61e59178a3bf438c3f54fbb9f7647948ef900f044a3d2a8f2c205043608647a651df841a083c7ac4fbba3be3f0c79e82131f75477e8ef8f3b043e3ef28f1c205043a086481451e1841a084482051df8412081c79f501da08a3d94109901c990f477c643837f06ea2e3a643cb8506ee321a8efc37b06e20df45c34c678216319c8a7517980d245e28eec5fd0bf6143a8edc893086d470e2ec91c28c6f18dc0c1412d821e04b226bc3ad09ad47660fb85bea203440442651d780d247561d68f0ea3a70f44255840ea3a31d742858727081e46de8db8406a39f1cb42cd51cd8d321bca8e5c6210eb921de43b91aea39315fc33f8446a38f14cc316840698ab145462a51c5811a009a8e1c5d70b35470623284bc862b193418a51bf8dda164a8dec54d0b2546ee165816090bb217440551b98b06449a8dbc04111c546d61d48564a36701ac06e51a786fe469a8d8c0ef02c146be2b3858ca35b0eb483a51ab82aa05828d4c379234f02a40b551a586e605a28d1c6470b7d468600785811005467e87583b2a2ff02ac8bf845a81b302ac06c519d8156059289dc14d2275314e03388fc89bf137c0bf8c52a33717841e143db87b6143a628c4d518a210e2219c56b0866314426a51998ed222da8c1d18302c9465e02e83daa2b717941df51558a16103a75dc3d108d1314e6298ebb22aa137c29b915aa32b158422651938bca0f128c8c0ab02d1115e1e58456a1730f142f0844c91a7129c85c47cb8f96234c30b518f90ee16328c6c2bd0e0d462e3848bd6a31317a44715187892216328c2c4d90c3e230c2c6518389e2116289ed13d086d46061b7814d214d45fe2a18164a2fb0f4425d517b8ee21e4241dc3ad0ad620ec26b513b86ee453a484d13b121145e608580ab025645de580911ca19712ac8655175879602ac8ba911c987730ec26c517591160fc25e8c3f307e2134c5e8517389e204c28b8c55f089d45ae0aa877122d545be0288078a2db228440d516b8f221e3c2b285df0c961a428b4c67f0faa22228b1c5e50b3545764028128856f1d0415b8706a2af16fc8a0c4210d4e11a289dc8a108b544de2bb8be2a25705640bb5123807a01e2890c5b10e6120b61f982b5905a135208dc11b0569447e459911d9032227c8b150e18aee3a6a86fc7230b35434e27883ee88cf19442338424a1970f4423550c9815a3e6a861d113217745243c74ef1883e112275dd16918a53ae62ef868e91df04844774e9b8a5e164a62cc46918af13ec2c94c55875a135c2188c51912e22b208cc119004d0ad615a80ec989f17941e14c4d883611a22d1c5c90331002e00585a2806300c401482d6989714b42c94c458bb60f0a61dc80502552dd62b885250b25115e20a8456820f041c1e14b6f8a161d8a482c045078524062ed83be91ff0f4420348fd862e2dba47dc0570a1d23e62ef85e10eb6142c20348ef8236009a476c43108ae44a444848eb898a44da46fc64721a522960c788a491b71ce488f48cf84fe448a45fc18f22391f4e2e190c884c3063c130431f830a1f4a18cc31f06310ede0e38eba855f062415742ad83120ab2158c18905610aae0c482aa835706140d541af830a06ba0d4c185035107c60c381f083db061c0f641f3830e07ca0f7c18703dd0ece1d183b2876b0e8c1da419787460eda0c1c183032d136626184d889ab130c26a419b8306066a0cac18303291f8e47c87e2887f23fc21f487d91fe21f2411c8ff104522f647f88de912f23bc44b47ff91de1ffa41cc8ef107122ce47d88b2916b240445a48939202224a45bc905116d21d643a88ec917721d446d488590ea2212453c8bf114d1fde45f87f68fcb22fc3f2486991d621a23e5c8fd0f951fce47e87f28b47233c2d14547917a151a45cc8bb0a8d22de45b8546916b22e42a344f5916a13d2459c8b309e92c5e2fa81ad830a06b22bcc5270af23a6a53fc537228106760c3819c85cf063c17349a3831a438244dc603219522362c390c28d67063c35943bf874a0efa1e2c3a507891c1e264870681db132c07641bb831a06ea0fcc18f03f1164e2c28592836f06340db41b5831a06d20d9c18d0365139e26284e689c3131427044e5898a1392212c3a908490f061d283c087870e941e1446b8b0e11aa1edc3a707b508060c7820083f7063c0fd41ff831e07fa0fec18f03f911b62c3846c88d3161c234446f8b0e11ba238c58708e120560148eb89023)) (q (ReplayFast.packedGroup 6 0x31161fc8c44a63716bc34647038e061dda98cc05100ed4c5e2d385b50e614c562be82cf09cd13e627c8564a1831a8c05691ea991b0ddc1bf8c8c89cf43042735313957e46a2628c57d0ac9275632d8c5082a319c42df411b82a2046a4e9c9d313aa009a8bec40d22fa102a988c05500f54c3e236847107a212fa986ca7b00d2306a273d0f109cd4c2e2448ac491d7149c4755309851a0a4453e469f8d3e47aa983c00d001e02e2982c52d095221ca93ac8cf050a209286dc415015605948b68458a0e744b406f4f65851a0a1c412459786c6042c95490b30b2d313e29290da85730e9c263850e81ff3ec42958c4f01fd03b615c80ec9e6f3d942698f3681db04540765069832206341844fada07641142698fa895ab3eb483484d320e50fb6249848f08f22b5215ac4c30ad622d203ac2b507d901ce039800100e946660a691989317262c4c6802681ff03fc4784ead8aee14940828eac89af15ac26b525f831a497a883c1c9220d119e2a684669077145441d48f98bae23e2907c37f24e9478601e920ea30b159c8c241838b92060a102c20523c146a608991a889bb179426e52098ae648220abc42302ad4c0e04681f89de3160477852b78a4a4ada980c5751d354bfe3b880f6a3eb11bc23683d923e90cf6262833c88cf023c23348ed882a23b244bc4910872225c8d7415982b216243b8857f0ac94bf61d2857d020a138297dd0631ece10bc82e52f98e4a166a8fcc52923f13ec62be8fb0a5ef14942b88db0a5eb26c434d89b8a5e71ddc2b24fc78d5a11c27dcc5630f210ede7588fc7076e3ee40e98ec8a5e3158c16252ef8326083c1138fc086870d0c2b252ed891a314296ec5830752131c96e519186ee4642975c4a723930e941d491c89f6314ac7d851db8ad211dc20a91db235d225e44b88c69cd31ecc73452e9874a0ea42bf867f089d4b9e340859a9fd7005400e80769f8f3ac47728fc703823faa8e3c3a5074e471a96dc7af25b54b9629b9142a5c715f427052e18a6e131c1d3873f022e143a43bc87702cd4b6e96d85bea5bf160c96ec77102aa159296dc7b113fd4b664f983ad13f54b5e25588fea56f15c427044dd89ba0f1294dc72317ad39162fc864f0b7d380694d8e3a9bf34adc6fc8219044e39126fccdf90442380296acab51a324b4e2468d0c9cf327fc734c7ab140d37ce6f98e7909a639a2968cd2b0f5634ba967cc0f18121c3460852cd8f4a34a2673cce70f5633aa965d2cb195a1ea465552cb8f561ebc65849c99392272c2df52c98ca60b9a963c6a31a4d4ad60fc81fb001e4ad2962c0a9015a2ef2961cd970f4a3672960c191031e0d4295fc6590b7d4af6159838aa577155c2aa858925660d3295cd1f10c2d4ade7398e3b043a37f295ac5a721e94ace17a838aa5630bd4957c5ff036936f69578dc71b9e08646de52afa55e37e410f8dfca55f086c1128e3aa55b1ecc63f47e38fc620fa955c7b3185d4aa60a6914ea54f1774952c03f21e94a8e41487e500dd4a8603887e510514a7e2d78690a43f082490f529d8f66366294dcdad03a637f294cc40300f54a5e437885705594a563d58a42a5271e9469a5291a4ba0bca947ca0b0f4a27fa946c5ff03754a2e02a81baa513015403b5287992e1eac64d50f7866e07cc87b835ca50b1a6c65352838c0606d2940c75f0c6149fe02d81b2a4fb1e9455a527b8f4a1e8c6555279992602ac54752778c7a199a93ac36b06fa3222856c455215949ce3d08c9aa4e31e9464b4e0f9bfa38ec0de8e0ea4df00f403d525f8bfe497a936c055036d49ae02a81b2a487015473dc5ff036d391e72387a50f4230ba723d243186d38f606280989c0f0314024806e9027204c9264de59c8e37941288e069bcb379471e4e479bda39ec1278e46a4d31e945d252658ba61bfc3884b8f86d60d9c1b28b8e8a93155c2a4926502c1499e435877f06b9497692e8828a4cb16142c4926381fa0602930c2c702c1497e0db801d0b7d49763f78098836306c4184525b98221e94605522f94de1ecc53c4e118096491a703c26704c6377c9178e069bcb094c1268de5245e384292cc05524af180c0db525585ca06a2929c04b0359494632081f0a49f1b142f78618a49b01341329246a49318f4924524b80aa009a924c6bb0f021992923c5f70355491633b85be982b306460a84771825490e3d58c30a4831eac6cc52378ca648da91fc08d0d6548f61698160a47723048d752398ec61d7c31088f6a35f144c8d752378c061ad291aca790f4a29f2880c089048a440414952338c06268a918c033032948be2c38589011a016c061522d8a6e1d8a915c5330a6e01f2914c035076643ac04d522780c2016c23552258c9a08bc17351f38bde47ca90fc087243d47ce2e491f324451abe32386030dbe1aba911c033033148861fd90f0a43f19041238297220344040f85107809a441a892c297224a0272883c5f504960a5c88381aaa43b14a42bd87231b61486e35483d708d1055e05a8156a43310042ed80410789036623d80d898a3145462852178b02058290acf591f8608a48205213847e07ea335c6ff0cd5481602085db08020f0a8b1c64d0bc608c43484ff1834e0dec7f84fb181fe138275ec5e122c53ac675e81d5039207847584ebd9f62076c0e18ebc9f633ec47594fbf9f9608947b24f439e86409c7eb8205207d) (ReplayFast.packedGroup 6 0x2a541468a8e985f30bc3d887b31b2d4f0e3d687ab1a6530be9e18d348f771eec6058c2f0f8630b23ddc7bb0f821edc61a47bb98661eec61b53f1811a08029f7d3ed18661ebc61753ed8f561ea4616520ba416036a9f5c5810836129c9a453e9809200ac06280709e7b050403b4c179e7a305a092c52109e204941f853e7838a495290ac65503fd46d62c4814f236909ae0d3826a9f9315dc2c943d988d211b41ec80b89e8b14dc3af41ab809a092c0d5407d80aa01f279ecf3d1e8a086410d8f729e8b3cf47b1822524293cf61138229043a3d6260bcf45182e3cf41159214982f088460b4f459f923d1410f8fd887b70d6c1ed53e58caa07ea9f1c58322f54f8699a8790a70b44a455f918291ff128c47f4545892e4e12279c491231e46a20b4c16b02d213c427985430a8a117c5f0879ea7bf1e9c26f46578cae07f2975c7af198d234e97588d2a7bb045c39f832b20d14f3634d8ce8a7971ecc3d28d30a6fb1e949e644eb82d605a4275937ca71744a455f938aa4030a2c8d9518d9036480445084e908b923e69de87bf2795219600d80210171119e2b08466901314cc47c44d78e82463219fc51509ad0cee32b886485ff0bfc19f833b101208025e8c52117a145ae2c1916aa2d3160c8b4453f890214fa416c515105930ee28c8c3aa7b718943ad53d989de1e7a9ebd33505892fee0338bfa96df13ec5b753d1820a05829e7c7b30f5e2ada652c0ab01523292444c60305e10ee61dc87ab0f6616043b88889224e4f0a9dbc48524774f5c91d536387160d328bfc0fd23550ee69e887a507724f3c3d98a0b26c634a21dcc7a5276e1eac9e587b3157602ac24283b919961cfc1958a7f11ea182c60893cd00d6146c1e583f1110e44a49eb879d08b90ee624280ab0f66044c39c837d02d645fc46091af1a620ee49e6851b0a7d4d8e0aa85810836129c9b193830cf611329ebc48522c14f5634184b108994f4e0aa9216a7a31ecc9e053cf8f6628229e6c7b31a254f2e3d98d3c982f088c79f4a7794ee01a460b53c987520e9422753c7a3722da29e2cd3d0f7634e29e1c7af1a714f063d787a51a754efe3d28b4aa77b1e9469e53bb95d61eec57753b9901604c2989d313235d4ede0b1858b030145fe2428abf225245843ce917e91b70c5c46d53b180ce4ec29dac5291da54ece03688fc80cb0194079812aa7630c5c09853638eea1a9c9b153af803a008c1d380b908d545868948abf015605ac0b484f122c14eb6085816aa6c7161c20d84a726c631329d4c10302c118a631493a8861b13fc186437386e632da9d5c27701b94ea631185bea74f107c04a53a58d1608f28dac4c723694e8e14280daa7431214684539f818a3dc29cec44f0896106c25e539b8cfe12c42235399a71a05829cbc68b0f254e569c69216a727106c253844ca7230a141458824a71f02bc56d538d8b021584227517f890a45fa9c5c0ab2715046e07d811aa71745fc278845ca7130a3c0358ee4a34b05348d253878836128c75d48e98836160c34587910b36113425188e8a70b01a406e48d38b0619fc20d84a711a6486c4448ebd22914e0e2c3921b17b94c4e98988c0a7034d5c1658350a6ff157c22684b111d3158c2af88e902c1461e2b4918697bb16fc2088bdca6fb14f42c651838156460a0b2c16522fe14f489488c10b31480640d8abf1142230490051a5815246922dcc10501ee158c2dc490b921605b29bdd1dd0c614de62f088e2a6ef055496053758f56302a474c44f09bb011426e48bd90ea20da07cc8bd11d103b607c80eca6e7071c7085371879611d41f750fb82260de487d536f821642d40b2487180ba21c267dc02d033533ce6798cfb19ed056e5718ac9075a2b4a076c15b01d942e685c8448a6db4db413c827b15d94db654c8291196534fe69f80dca6d7329c0558a98a4eb09e406e4f65919e49d47b28a7aa6d307d41a85191829a46429b3c5d505e54d9602d80b8a66f0eb499b845788ea115a1dcc3b91f614d8e2808564877b0ef497b53498d0611321d5c3ab26914cde99b935ca6c30eb49ae535f882a4d429aec5170ad613528b3c74322cd4d56055841526a94d6e3b28bd6a6b317841df53578b0646aa593c0a9164d1cb6396871f0b7d2c9e0558b26913312b45ba44378926025c44c8436a68b14b49a2535582d645b49a844258cae10929a9d075085e3dba9a8c47b08b1433624690cc8b8314942e0534f8a5a0f442548408a69b123406f489981b6200444c534b8ff203729a4c0ef256d46de25483d10a5a46dc9824cfb875a33ea984d309186910de24980970cbe10da276c415015611ec86d816509da4d1e45a8816a68b12a42c9427384e62a3a86ad0d511494d0e2eb862ea683105415a533f8fca01c299ac54f26694cf68b691eaa57b0d4495e834ea67715840b0469f88f202bc0b6916d0d3d4ce6359886502a6159299bc8a11159151e4508546a66b158c0b0533380da04c2998d3210ab211c298dc5a526353f1e2d983a70b6e0ea47e3532f80d61234309883aa65b045c185532b80a202e2994cb0d00d629428c4c04723114c9e3268200a64b3af41df512da25a0372991c4030c7103a607482d68b7315f40b045ad8b5a16e43485321836606d402f835a90cb024c10045a98b52219298fc64d03fd10e60c5818f046910d621a853b08714c7627e84ff0611)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c085917717a92f668598bd4964705fc5904b1d82fe2152543c52100d245d2436c50b0e76455a1edc86d07b501d628a83ad08ea0f2c03a4a8596ea170497b85db008a31141fc84b30c652a0e20184be936b1cf43108762936726cc81a8ff3037a3f3a4d9c9b31f8a07147db49b3837e07447f448db821e236a42ac855255a137a42ad42709be1ec463d89b5136631f40838bd88b531db442a85a8950315ec29487230f1513ce2b484f294ef479444f4a4b80d20f2c056848101ba44d422e49b18b02111a467cfe71f0a095c807480585ea4a0a083c4df150e05fc3d887a7100a2a1c297830f020e320c5918bd321c205ec63784ad170631d41b5810b18fd041e5438805260211cc3d88b1d0a5e0c3c0bd88cf020e25ac4b68794820f20145438b1d061e14bc3d8930108e605ec4678bd3020e12b4412836b136229845258a8515062a0428a810b00da29dc09849b1904a4e4487e89b11632316c62e810b22c214649dc49b193622c6c05591610ff248024d8c10b225a02ac4d7c9b1135e1e52467c07f0b0a20946308b7f054e233c58f8a89021601b45ea912d1b4a202c0558abf18e20204904916b188d2c7654384df100a20943d387b102f62c74980914708e612a45bf817f18e2233c544836b163e02ac8b0806726952c7689b8c82950f137c3d98a87100a0cb458e4a8789be4ab440288250246509c4d989b50f6231ec39284e30f2a31dc299859b18be19fc0368c69264a0eb4543807f2722123477086ed1e31509e3d984dea763043c9d850c3a43a1c8c2bd8ebd21851f7e08788db0fbe469a87dd0fb0fbe46a275dc4ab1d7517662ec87310b6218d2402c80509be0cbc0bf8c7c989312446294ae38ad62b8a402d1e3100a0c9c5904805900a137c412830f0b7231e4a138b81021650a46248363216a2a2aa14c58317ae0b448d5542789be05ec63e536f81564e2c9a54805990a137a097c805025d437e033814d26dd32163d387ad1909041e90e90df0bc2041a896c069225a2f52956c7a7255931fe3d88c830f6631fc25a8a8d18ca29dc5ea417582ea022ca12c3d9017d508e64c87b319552fb65f68be50f7e2f9a331c46b0d69186e10190e48273014c09c807685330a64331459f8ba60fa40ed899f104e20ac87f88bb0e22167c30d404f8dd6013aa10c50b0eb5507e41193faa83b10ac0698abca837010c87a541987ba01e201cc4d30072038a9dac58323bd469607f83c0a31f14b425491bd1d7538161e5848108b907960d381e4909321244514cdb9c6e38d41718e0499b338e43c28e48856f1db415b4cd58afe1a2c8bd4cd38e524ed2663c6a30f3d32ee85592f8829314dc196814897eb1cf439d90aa97274694248918e8f9f088c78443a187421f3c0404b3180d22f541cf80dc953f2a7c66a87b3198d2a7ea0c8cdb153e1c9466c87ad198d2a7ea0d8cbb02f62e4ca0c8cdb198e0d946278cd302fe2cc454f941717e9506ea0c8bd719b523c608288f0a8331e9c663541782160c7485a541586ea1a8c3b5879ea82714cc20753e188ca1ac29e2c58327c14dee2ee937aa5231ebc3d18c30855f002400282e3055e49be2cf81aca4530dac0859354a3bf1a048bd50eb891246ba7b2c7a515cd09ae13b826a99f74f143db87c11a75041e44081072439203e407864d055207fa2bcc4bb0af212f2644c01b004202f2621d1df0141310602a926e85071ee452242819eca137c1408c0d051229ba140c28105062ada61fd0eb014130f61f49228845308a42e79290933f174c67d436f99162e241b78c8887030e0461e499d82aa0d1486a438187024f7c621438189be478c620852f133e26743ca87b1187d0c1e1c08306a3c71eb426f459780d2165a174c6330c621cfc17446cf8d9e42a483e86b920fd1b3e84090870d9e422a102d41323c6081480754139f863f641058fbca39f14a42bd940ca16b019c28c90b5255144260eb81cb1f652b8e246882d875a20b2570c679239d2b7e3538eba828b05cc05f4137828a04dc2874add827e00f498c4ab3849a1a92552d2f90e4a4f04a064a61926a2aca528c537221124d649a87b315b924de34092f8926b2b8c0bd8a61126e0d8c0bf8a512552206458087ad15c21ec449a8ade926f2a9449b8ae38f4e2b8aa08c4ad1d35503e1948bd8a81b1e3c3ae875f0bf645227dcc5831f712b0634592f8953b15d48934a7787961484085880b073a2afc894914f08ae15043cd84f4926f15d4893940c926b451c56085210aea24dc49a852f0e4a450c3c58a9d061e043c53b8130a81b1eb4570540b8cf616fa9e0c7270bae1d723f6c7ed063d4afe26384c90ab2156c95f5329a78234cc3d18d36969b2d3453bca7700da019c5604b4da6522d32a04c5db0789501e21483e7076550161018690a80701840db47cd8b4e1ab2071c6ff01c61f329e1c4ff05f64ffa617cc2f0f524f0a8b3c1170a6a459aa00c63f03e54ffe0dc81bb00be143a409c81303354b4e9698ab4a7fb005c007807a9f831eac3d08ae89e77005c0078076841f083c7e0822b042a3cea7e9d03b1fa606f47fd46bd8d7a49da044c089033a02cc3fb8842a7f717240cd53f9837e066a096c31302594fde089816a97ab14845ea53f3829e05da8aed15d067d45f69f9917d097d4fd61e9840ca7e714cc29784be952b1084238428d851a0a2c1478c98851b) (ReplayFast.packedGroup 6 0x2f8c5224a8986262f5250cca190646042454487ad14892a263d8832294531ef43e18a4894330c8c5148a190aee0e941d48a8909661122544c109151205fc3d6896695130424499817b0f5a0f2c5118945131211d44c54a5b8d02029a50cc109143228c63d6832294530c8c08487ad132b39a451f4323821224cc1d280150b6616ac00e8a07132a24ac5188a5b13e201ec31a84810c2601ac88d8f211e36223c1ce8a291cf20e9425992d9256e05f40778953064604a252dc109140e28a473487a113fe451c5054a3192e6042473c8109140e26544958933015627e4517c5230646437a516d2b705a64bda515c52525f928a650181090f52281a4fcc17f12a5262e0a6810b21b5116e056845a89db02b49d541099316042427689818f4a282a276c109130227cc27687250b6e16ec2de85b30b564b6c8a28a02930324cc4c0898b02120e943d78a030f4a282c90e89fb0e4a24dc2cd84df0cb6025c8ed498b821213b44ff4981821224aa4aec7a5128d255e2db85bb0b7a16cc2d5894ba5b6261a49ac0a7041f4bbc1074769874a00540128023003a260490e898a8adf00540128023003a1e944c544ed82fe0424276817b12e513b60848933126a15bc4a9892b074a48744fd856b029a1dac276456f941605344a987690ade24ac276c10b09d924d60a68109126624ac05589f3132e254c501810b090e467440d88a10ffe1f5c4f883cb00d2117436480dc8573207c486881b11421a6c1bb93d908b9042649983a5126a27e44a58a290f4e28b45158969129a487415c895d021220f440b8a31145e255a518c14d082a1dac15a4a2f95121ec44b14a2d926624d44fc894b14521e9c0bf814d074a25a490e895d23021dac40b87b112c6265c9a08956945705fc514c9f912961ecc4998a2b145113562b784c3075a14548cc8891115210c43be84d4945728ac3d3897c94571dac20a814d056a205c8c8893a94531ecc50f89bb14761e9c9748a4293f31ecc49a817913f1284649b80a6941b1e9c52149f982f6257a4a5c7b3130624d40bf894a926b1ecc2dd85bd0b5616dc2d9893502f64b6c51d89f91426048c00a801d127601e4034893b126616dc01185b3003a270c35a80bd0d4602b475449f982460e941d385330c5a3fac20649e1874a28d490e8a46936312d48e3493592661ecc3d887a706ca1dac19889b10102053440b881910362c043ff8935148625f451d87250b3619fc9a08a1e926b1e9c3d883a50aee43842398935148e250490e89f9146a285c3eb9341144124d63d383a517c6265c4f089f9125e251c20a921d056a24d24fcc10b01562cc24f0c3a51436283490e8415056a28424d8c123074a005400e898d1306261c90e852f1512451c4c0891700f225ec4bb8069075a3c3c8a18386932f14bc5e9497d874a290c90e8a3092b70e941d489b085731cfc15c493393f224cc3d98a2a9267296c4ad89f9074a16143d687a7145a28bc96e921d126605ec4f08a2912fa0d94a0b8996951312cc8e44a8782aa0e1a52dca5b0f6627e23c5c7290f152a062c292dc8f1714ac3c54a5b82fe28aa15cc5850a5e0ae24dec73f0b12047c15c49bb8b7616f42d585b70b664b6a4dcc55b0aaa143a4dbc64d05cd26be3608f9c935b482c2c649ab82162a1a0a8c67d02a126a62ba859290eb21d442249a782e64caa4b6c7ab195504be28a812f067d25ae167875a88b30f2c1d6841526e244e422c491b92360e9490e491b8a52430a48cc2cf226643d20d1d131034506160c285f711a1240e75a81c71f6521562979142856f1c7c15b478b820213922e2c10119a50e061d68902814f478c053410780d2147c08591750e9a3112053c85502f6029c1c081070b8a2dfa083c381020e4f7c5c141078702041c42a852f17a626ec5bb8b7912da25ac98085750f162a0423984ad0e122df452d8b7b0ad60eb428a84150796135421988a9115a44a48679351018a4dc21c0c8550a5e041c1c0891917a626b44d584df0f4e269c63749198702171458e88550a5e041c58f8c6b021615cc3eb92090b26318463884730a420f2c5448069015645d488e860b0ec61ccc29f88b30a8246721c0c3811232137c3d88a8892330e0442a852f020e137c3d3891b12322a344d3c5750e4a1e2a1c0c38110aa438426f87a70f62269c4d48c75095a320a4d4c8550aee14bc26f87b1020e26a44db89b9154926a642a852f21c212b44d749a790aa14bc26f836b0f621e9c87084730aee042c21384530156316c0b5881b114247ac4de8a8b1352269c3ca84b89517215426f87b1020e26ec4db92f50c5526f642a8c8317c631921c0c42710aa041c1c089bb09be21543d8817f163d26ee2978be3096a18b447a857123a10e0642a838102fe2c621c0c38110aa43840bf8b1b09be12b43d88b1e87034334451881f09be02ac42a858b06d605a43518380814f21545c080a718f215c45ba85c519022f8c25684b318c62a2c6398c6d1646316c26f49918a4226423e5c52122f1029e0538c810b8b1ec426f40a790aa137c642817f1642029c63684b322d1029e42a84df190a451c6318a8b00d2042c28a86b7137626f42c5856b075a123462e88171032206c30f888b16021ffc19f84d507e604c40328b3101e2171418e80a707de0f3c1e687ca98bb469c1c04c5b879648a2623c8b111524d82622c0ab0902)) (q (ReplayFast.packedGroup 6 0x274e0aa877127c648941a849c5854a05cc0bf90e1061e051413680a5053e4fac3d687a71389272e2468f18938b35f45778d5f179a2db4246810b22590f663d38d7082eb05cc0a282a50dd61bbc37289cb138e0b8413680a502ea2dd48c7857702fe43841c4838b0b26055427e84ff05660c24187816101de0f644e289cf9a5e1e8469849c58f5a1e9c6ca43d9938a0f643d689cf0f4e357a4e7c33f115a1ffc4e789d18f4e2bba4e7c48d01ba48040348b1287b30f646078d1115722d24035915c87b31e846898c11265e2aea0bac17302ea15341c4917f030105d60b9818102ea45fc1c44175828a05cc15286e50dde0f6404681750a9e4af41c449cb8836160422649c99a260eb469849c7a7c60e224e2c9c51a3a1e8468f49c58f4e1eb46be49c39a1e123455b49c1802e00840118802937f0d0c91f47418c8209643a049b18e7e0e2a3a0ce11220607c21a1c34506850f1e3a083c684f709ec13c8291195509ee549827b15c9269e79b8f5c933f267c82b86cd20b5267e35d86c120a926269b580a9271d1da63b4898913851da64e0899f134e036425693010ed1269e4e387ad138126860348f1a933f27043d889c4932f14349e1408984be02221b7cb8f06dd08a60198228932b00ac7034165840e05924c6c08d134d00e62e8803880eb15ac03a41098a4204224c1c569189126062e69406929b008c4a6431584620c524bdc1d7133d25de2108ade80fb00fc03e49478752251a233cfc701b110962ac84668127024c21246578126195a4b7c27904e2137a4b4c9a30b5e0b9a4aec6532671255e2a7937e886f0a2421b48978ad2225a032c51900c9253e2b58c54929b00848d0494b8afe4e6a4a3d3af01b104762ba811c928b041498a493397c23812463c73d0bfe48b2275c7f90ffe2afc46384ea89af1dcc26b4923982e08fe11f80a68f1b0e5c3c6491f8b0215f447147cb810e30fa2c4d291185915be2b785891f8a07247f04589838606f4829456fa01a3fa40ea8fb688ef11dc2b790b703be0774764456f88ee3afc7f281e11fe911de23b856f038e072477e456f88ee3b6c0e7903688ef07140e681cb1dc90a6623b8ad6832f173414c819683df4fb46194165848e190419b81ee82b3145c26183cb188d0426240917881b3042406c856f0f5a0362084c10902ca05649da80a682b316240b2810902b2058c06c89330046007405d87cb11561eac50f47cba5ba4d5c5eb93e30f560b4c49d8dbd015611ec3768de682cb162406c816514311626540810982b20364084893313b226044f287c30f7227a44f6914702fe276c4918481020e253a0b2c7a901b105660ac810902ca16240bd89e48b1305940ac858901b21f2c96e87a114851f2e0bd81588adf1e8450544e19b620b4c27041658f5603620acc0d913061614084896f01b24b744ca40d982b204240b2896f01b225cc2c292dd0f4e26320b2c0d90aee15bc06c81650a5e164c23987cb123e16144ae89330ade24ac05589fb01b205944a28997136227cc4f8851508b201a44fc47cb8ade059406c8933074a487495b8a0b01de05fc4a9892b128a26c43e589f0928b1e8c501491f8ade04244ec456f82ca03642c2856f021224cc3d887a7123e251496e8a46928b161497089b1132e2a044a38969144a316c50d491f8a5e450c4f6456f82ca03644998015004a008c00e856f123e1ec44e9491f932e27444d889cf123e0f2c914817f1299245e2ba91de8adf03642c281090ade26fc96e87698f4e272a2b7c933015e00742d9802302b2030c49985b70d6a0e2c4a240d981b227fc06c810913ca28340b4c54925b905660ac80d902f604244f2858925ba28320acc17b13fe03660ac81651266245c4a580d9090a16dc2dd85b30b561e944c68169139103662b7801d004602ec48b858b021224cc1d283a70ed212dc299862d081a018c06c80ab12ad036606c8957a37225ba06cc3a5243a46e424289dd13c646bc46088cb2716200434c80d901ba025c1368a2913411da61d2921d090a471c3b480ab1f32379c96e89dd13c60eb44ed47698ef20e944bd896f0ed225dc1d68e7f25b915be2c584bb003a008c05d8933122e16dc2d986ab0ade02ac4ab456f890a162c2db85bb0b7a16cc2d58f9b25b615bc4c3495da5ba282a4a5c9810b124b744b3492f8ef2259a48ec5330819245e0848923122e162496e895c922f24bc4998477122e24740b4c0af0d460dfc8c6816882b326041dc81588adf1a6c24287a50f3a48ec4f041598b1626040ac85b70b7616f42d985ab129622ac2b749898f6627020acc9810752131c0ac8966930304243d989d892cf1ecc4c0416582ca161408489eb25ba29243d38a0682cb05944c48589147e042454589ea928b1a8c1bd8f9682cb28dc499810913d6008c00e8163017625144b38a3f02ca1a645524165821602ac242918d02c92a964a280ab163237b4545d2dd151528de4a28933074a2a944c4817f147e12147d88a37235e23049c58b198d46271a552caa502fa28fa552c7b3140d2a363d28a3e95171e945244a31821642d2514c6810de528663d58a3a93071eac4c149958f42263234fc7a125290426518810886471f0c523410982122654084832302fe259a191c323021228645149147126629143eb817b144626241b1814d02161a7c4e34a2982120c8c50c85771452) (ReplayFast.packedGroup 6 0x35c01681d3032a20a43f284c50bf20a4c106818d0026380c025807107ba0f9ca048e28852709b42e942399b4600b40e981951046213441390ff04da0abc0c985f107ba219c716849f0bf21b8c2508ddb01960a4c701818d041a08e2149c2af0406092c14982970e9238b42fc80071c424d0c10687450eaa06443de8e3324ca387a250cda304da17c44338e2d093e1b8c1ee83252381127e6d1826d0be2219c71683dd005a074c0ca8821222a38c422f8e030bfe127c25086bf1c5d17c66d1802d03a6065441487e504da0abc0c981a51bb6370411c80d100e2012c70188690d5e38c436484a19c5a368c2f88e30864b368c192810d094238b4433878c90d3386c15782030326370411c86af1c621b148f94867855e064c2cf82388f1b0c946d1802d1c36074c0ca88290fca1fbc15782031b82034403885f3800a0262250ce1b005a074c0ca88290fca208488a84a1034a376c2f98e3108be0b8470145f383a600b40ca88290fca06946ed92331c06012c2f980708e931b4c71744a187ba386c25085f381a237022f8c02d03a60654411884d104244541578203000e388422f878d1c064ac471344a19c3604342508e310bf2127c2e9c2af032608da250c02d03a60654411884d10424454157820308be380c2ff849f1c5e1afc14b82531346376a24fc5d70dd218ca22fc24d26e504362a584f70b2501ce06b81d3005a172436c83eb034a186430e849f00e201cc25085ef0be617c42918415021a22cc44f845e864b368c19282a48b3f13141ee83e91c5211049ac425b8ab61324262854b0c32185c12d83dd07d21d147198e290bca456c39884410f210c96016859f1c5a076c0ca882b0fb60c9471785cf055e080c2a584f70b261b9c71892491c45167e2a584f70dde164a0cac2af0406065217cc5f904190bb617c82ec855f0a7c15743258a9613dc8df42af9c36388c10c80a6841b132426385d72345074670d8e230432064c11a80a6800f001c70d81d11c4608640c982351049001e71180071c06063426484c7055e38c430192591b46083432385bf0bae177c2f08e2d1c6638a43a5877f0b3d08367118193041a27aa157c2af1c46001c701839b064a174c2ff926d1b46075c36acbe50d46301a2e9c30f0a0613dc71687630e9a4b1c64d43258d32156428080ff08e10abe3ce8e26834b0124065807080df0fa460e4007800e06fc26281a510521f9415785d50ba617247148e331c5a48646e08da30066012c2ca807100de0f7409384dd1bdd0abe1578dc086171b9415242af834a209c43481bf1c461b5471982af05be0e6c3a48324855f06fc0d28829104244543688827061638a401d8e230326132c26487ef044a0abc70f82bf0662219c4f646d5832606fc0d28821222a1b4441487ef061638a401d8e23044a0abc36a8e1e93db0e6c1ac46d58aba152c8dd42af855e0284215842f1c5638bc36a82351c360e6426f46d58dda0a9224ec55d0a9646c2185c82b117620a43f287ef000e06fc0c984c51b8200cc24e8e23044a0c2c6d1804b0b2a01c41ee83c1084e028a185c4c5243238b42fa89ed1c560c2c1ee86d486171564262854b061527b626283fb078211044f5c23d014d16560628594893b001c0df8041008a368c6f7804b024e12744ca859581a2376c07f8e1a861742e41e041a5837e0692003c1bf000e20bc41181a59b8248c41128e22800f389c17281bf098a001c3688821034a2c5c0d68e2d0b2a4fe401d802d1c5248646d141a5837e1314000804b27f24fec6d185d51c5a486471440079c46389c1728503061e14140d2830b037e15742ad84c909960d3c15f8e1f06660aac156800724dd1c4e41588bb0e250836113820d1c5d13e627b84f8893b0704016812725464fe21a5c3b306961272352c5f7249a22f4352483588aa493441a87f7016527961038f7293c7278c4f28f4b042a3d624f2c22b042e403a4f1cf632032084c820420f85a6083a3e6c42f1cf90ee62d287cc82eb10b4741416b892e126c6a240ff82e60e2c0a280ff02d605cc1c483b902e9274e2628c5082eb0be40ba44eb803a008c05c42f98e8a0be43d584ea938b1454851452b8f4e1ec46ce42ed85f20bb20bac17307160e240a280ff02ea14ac15284ad0dda06049f189c491f302349b2452b82e60e2c1c480ff02ea051415284ad0dda06049f18a7f05db4a4c69e416b895a0a9207fc17306c2029417680ff030215dc87085930a5a14ac5d48ab916923444085816b10322c044c880ef23560e22295c17305da0e241c583b90a5605cc1c480ff030215dc2c9852d05da1e8455d8c9d1696344c08591a710322c044c880ef235514ae3d08baa89d71e8469b40ff82fe0bb4052836102e609b40a2930702ea0e241c58a7f01fe1eac3d08d3707730acc4e940ff97522ae40bf8d35077234744f184910e1213ac06e806311f234bc07f852b10e523e68c280ef26ae23e24f1cbd7277927764ee8493091e2b0a4eecabd0936350a176c173028a0e241c582ed13ba06042bb859309f613f427f82b306124d94047923308d127861f3941c93bb05cc1c58389056605cc1c4838b13a605fc0ba89c594fe0be63d987ad0f4e366a176c17307160e240a2858705da0be44e2818102aa04f48d5854b0a9e04dc1a8805d13b7023405c49c582e60e2c17683890aee164c4e9852d1389))) (q (q (ReplayFast.packedGroup 6 0x1e3a514c7252395289680e8a251eee08248164a25843e081c7ab49e58abe486c8a449e393c638ec6e382131c39278e4f18e25043e370a4f1c209040e373a105c9e30416289410489e4944b082c814821f1ea9082e110822304163d3250dc24b1fc52836534875e9167122c1d6843487bf0f7c45949f9a3ba18d24f6c6210e4127ae0858bd8932b1694890498180d22dca3f2c7e51329242e1ad926c914f158c2a891ec816b02d444647d98b621f62442c57f272d220e9868b108b1316243d28c3490d32c2c1d68b0c90cf0aec38348278d1615fc9ce437988d211ac34c80a512161e7a1b9c52f24110dbe0fe865703f605742b2436d86de0dcc1b68379172d0dce1b98b90904b0c6c581831d06222cca411c72d22920b122e0d2f7120a1702410c537065a45323e6c52111162c048b983ee8d731ae493b478d8b9a00d41d940bd811a02f218dc31b160e2c0c589431b8f1a2fc418d8c0e8f1b0c4c5818bf68e931b94373840e8db308cc87241998b92076c0cc46bf8c8209640f846bd8b4a4a7a357cd55075a362a333cd070f66350a2f8c5290a1d17562ee8630877b15fc22443bba5ee0ef41dd84b88ba73c343be8f088a7f14fc8ce45958b2a3b02008c01100f516562ca8ffe84af095c12f9002846b08d411bcfbb014d081611b8205014d167e76e81cf207d16560ed8fb282eb05d43e68e868a5734ec3d08d3889bf30343d38c34898f031c129829689431eb4295449f844639c224ece891d221d2c72f447d8462029a232c6bf0c7a10bc3334333831e13242638332888f37ec0ea8e6e888b1e1474643918ab213142a5918921de0fe422643338c9a44ba124c24927cd05d62158174864b0bd493f41a18342029a157c19f014d0a760e5874084b71e146d541d1848e49420cac03f1e7904fe44287f1014500de22f824d038e1112003c0371c36388c6e0821f000e37d409f800d033e00fc41284df1b4607840e38399072238b47018e211c4e0bd4946413f806e386c7118dc1000e37d409f8239058e0b347108399032a4a246d180d103ba29ba0cace211c3e00dc70d85030a0a380c1848183838a0b8c5f8413f81fa08e201bc13f000e37d40c182331c5e388c6e080371b4615742ad854b032a38cc3c9878503a208e41638e1f06a230041998e270b2a29f20e8c0071bea065471080371b46062c28184f70396078c7018e2d0bfe17741929280832b001c6fa81938aba152c91e4183800e37d42ae854b247a00dc11c80071bea010c7198da30a02140c27b90e5059a43d47148e210bba38b43b0840d0e96078c0374037847200dc02891e0806f04fc71080071bea156c281854b09ee08e41698e33006e4a9495385a50bc638b43b08e230f2638bc3a58785030630da01bc0071bea08e41698e33027e00fc0c5855d0ab6156426384c50996152c11980951c461e4c71780270f0a015401b8e031c5e370471080071bea156428185050a9638a4227842f058e0c2470f82e319a1060e0e6926d1c0504fe0038df500e70b3411c4037a31243bc1fd844c800f140c27b80071c420abc1018073053a38b401b8def027e00f41688add2512376c70181c3009a060c4109115162e0b7c3ad832e806f064c01b829d1c5a172403980071c4205040e8807f07ba096c70181c30bea065441588bb2232186212dc073000e38840a0807f053a1574280850509ee4a240208407054a12d4935818105ea05da0c9c2af0326096c11a80071c4201cc0a08051053a13dc79d807f017a4b5c152440980824de212dc0730082096a14ec29d093a37ba14ec073098a486471485d50076001c71082af040604fc03f83dd08060bcc715882911060ecc2158dc08527050403f425b800e38840a09318847315742a58160813b0f7403f40738ab214042a584f71b46027412d8e2b0526376c06680730bae176c71784471c52102421483e7157901ce04e8da3053a070470185ff031a01cc70d8239064b1bac37292be853b096c7158da30526376c06680490a0215642358325005a065453a8a79105211f499f42939b4602740398e1b05c2380c0e0802d032a20ac3ed88291106096c71582af0406156c2ac84c9098e131428082a50dd61b947178e3108d219642e789810d7a32243148e29084e240212dc09d00e6386c128c6ef054908e603982a51c3502761928da3005a38b42e481db032a20a441587e51176027411c83dd07d601a47158dc1132a167c6ed8e2f04a2096c2f685f51346380a128c6b70d7212f42328e30847338b46d1802d03b6065441588bb0b920a4c7158251047238c2149c09d1b46034c6e0425180e6386c106c6e7054902766d1802d03b6065441588bb10521f943f785c900e6386c19282af0406083471582511c62027403880490096376c9198e02813b1b9c1ee8dc10526109c04e80852382376a149c3dd097d09466d1802d0b92076c0ca88290fca20ac45d820d1c5617bc11c859f1c5e1ae412d42398bde1b0430c420d87d601c4024804b1bb6380c4d192330bda38c4361861880e7368c01682af0406001c71081d3032a20844158823222a22ec42682391c56035c0398e310d96117c14b8e0304a2389c9588e2d0b920fac92740739b4608e471580d7005a074c0ca8823109a20ac45d8829114e1f9415782030982083471686d907d601cc30e87c5053908366d182391c56) (ReplayFast.packedGroup 6 0x602587cb0f0f4a2e62587c7a5161d37c673b8e6709a637c2754cea303c23e3a746c28b1d0f1e9c5764c5d8f72317273fcabb15721edc55a4e7d896a0bb273cd271193938f655b8277051938ce7198f0703ba4182719c1e103be3bd26b7cd6f1819373e2ff87591b9d38c61d68f0296332c6412382451f2538be81f81d9206138b63ce903883a7074c75a81e11fad074e0ea81d31e0d240e48181d3037a3b02715c24d248d38a69f182ec9c4f05fc03f4e25849a094c7bf4e239ff63b041fd91a522dd38862c088a49027204c8004e1f87ba0f0a70ec0d701963e3270dc63d1179384636986c9211523268a488c89c0f032c14b4e0594de1e9c53e4e038dce4f826fac049019a02ca07bc0f7231100b6016925d033137be1fc90f095071ba45414ded85fa143a24ac49502d712440b5429985322b3a45ec45f117a2aca46cd3e911b218626f3c22d011a22926edc5e304664a9261fc03501aa10ac8cf80a2876700d461f83b2827f00d4111842f027e1e3261ec5f922a1125624a848f26152af62e1842f1879125656784951579373e3a893fe9b8f021471e4dc384ea0a326e0c5db120a05826d8c61f1389369668c8d2b075a34326d1c4d316992e660338b989833080c1534aa38caa4fc2245c48b159929b6551806d14d92bde5278b3d15e301ac583498193022bdc0358af09303019c4c040af983249e405480af1561306652f8ba1015a2e225ccc06918312d3e529806b169d22d620a88b494bb368c6d28365173235b452e4da59b362bd26d1c36b1b360ddc59a4b9b9b462e9c1b28b9a9b470dac1bb8ce89b3b05349a34d8580d214844458b011b0922d645a8817113a460a048c6b30ca6024497946618cc2197432f8d1e8cc334ec3308d1a911f343c1d68d1a8d371a6c4474d9b9b3629bc0368aac9b3701a40338c029b2701a47904c938d3a1a6c6494d8da79a338a6c2d0d3132135de1f5903c98eb3b7481e83e72075209e1e28826965f477c053478b8f162ba2414cedd018a3e12137c26f050a2a4a3f2c7e51051107e007841e94ef4cdc53b845694f331d4549827904ea29e2596cb2d075a2cba6b8c639207d35be13c8be893ab1c244ea4837830a20da20fc41f217134c6698881a9adb01a40358b0492af1a0c4ab4b938ad22e4a559c5f7156535ae56e91f48d73170c35c49c1801e27026a0c6c31a81265e28289969ac3318c9944199805a06623c6c42f0f19219e3b98866929b005c4a64977895625da212c5530849351639191ce85731dac15c486d8e7a21b24c5c47b131516a62d4859a9a83097c8564bdd86c6505a4d5c48113551a9622a82650d4905760ae841f17b934c64508d16994b1ee45764bbb8f622da25c5cca5171602b45dd4b8f8f6236125b6c7a716d91a9e3518b8e88431a9c0fb84209a2f105468b4869874e0ea44344d1788ea429263bc7b318ed0406196872902012f2e3d38bca99af1d7c3ae873d0c65040688b81008f170a2c61845c580ce0c74098426b8d4609aa080c7290b8a04043c5832d029248143ae4cd38f4e364a656c7a72796363a644cc890f8e1efc6bd4c899ae61ef46bb4c8588d60362641c73f06521672640d10b0d1d2ece34180a688b3145423a84588e8715cc5d941f5895625dc90d872c836307dc0fa85bf004e1d0c0d84c7f95ba29a263eca69247131ee39e873b02a131e639f852f0ebd31de3d38bc6970b0da45c24c75851609e45f34c738f4e1ecc6bb4c718c5a4b5a637d07d1faa070c7fe450d89fe14343ad4c6d8c5a14cc96b4b678f4e2d9a635c7a70f66335a5b3c7b316cd2e161b3920f170931a62528c4c98cb143c1ad9402937315cc11e844f089a12bc87740eda1b2045c15980ed0612009c93681f50c0e26e41a84121824223bc86c936898c71ec43d3929c98c318441f94c5f8d12491262ec7bf15cd31562b984a522bd314697380a6989343cc0fe4c478f7a366a610cf851df6403a5f8c23b014d09ae056826a97c3484c1024bd986262a7a48bc917014d2ece259934881bb01a424080dc97234b443d687b31b192e3e0568e04911f11e48f54659837a3f522e5c5cb111d10862108658970743348b6919097030f4c35a4b7fa61e12ea1a6c55f0ac20d325bec54d0abe1e3a42ed3b110ba236a499ccd5014d0fc624c852100d202ac1f889aa913f505435180ad12650fc636084990796381444f88a3111620041f886d701b919be337940a961317742f3876090d311c406c41078902041a1eccd1707b21ecc6b543d987b229840bd8bb310d20a2c610486990d21eb46b7486986d64c0423987b11ada451c2568d411842358403580ab22c24d2a1edc86916110c16049834286070c0c18283da89c343c42704b7b85fa0bec1ed4b798d3a4a125bbc0930ac92dce92d87a70f6630c2599d3bf16892cc69e58d2a96471eb49554b218f661eb46564a3d8f6628f24ccc7b3133128f63d68a3c963f4dd46074b1d963a2c7c10c821b1eed2c7e7df9044963b3f747e5821f1e8d2c6e27d84fd0c112c6681582531f052c5e3b88350960740ec7ae82132025030e35480c295bf3b34815845f1fc5214674b8f7508be3d223fbc7f710a12b761d383a908d20362105c20b014d2a9690a87909517291c2344a8189f65082523d2c90cae11aa4e2c56b138928de13093e50f211c7637b85f90df515ee2bd876d0e3a)) (q (ReplayFast.packedGroup 6 0x177437b904120623ec425a817f21e240ec31a807f0bda17fc76e8fe703960c6c16f9253105e21f47ac842f0f1a2c2c0348a7284970bb4464819f9cd227fc3d68a3e814731a427d9208813f011c227402f805e248c12582f7033d000e04f800301450bde25082f70fae0b34271921721de4e3201cc0bb00721c52250cefb0a550cbe250858904ee0cba250caed0f4a2b920cfc24b005e1604491818b279212843eb819f0e0614bc3ae87630bce29a420e8631089d1c0e70887d70bf610120cfc7d70bf6160470885dd080a14bc1408cd709c6067c16983c5273118c627190ee8823104432a8703141917ee2c0859b278a1e4426e91708943248c1258be91ac10e5e7438ab6851b1c94617424b8dee00bc25380d9096212cc379892300eb2fa4176862100bb177402e85810316138c877844f271a10740b08a690b7e23dc163870680bb16042af9335089e010c08283c4805f248c017805d00ea05fc01f86f31c224c6403b805504960a32197d27b196501d63798be900ea0bde166839680eb384403a84a1072d01d67768f55073e322491092fa80bb00bc379820b12462fa4708805d156e3a3453d405d9c222fa42fd8d610a5e18c40bd8f0d011a23e403a918f0176017417b840c80eb43c4197845300e918c671984de8bf72fa4295ce1108091286169875c88ff138c8c44405894214aa197d0f108fe12e483e90751ede41fc01483e91e95064e55b8ca515d500be491802f065e384420292f90326100c3dd41938a9200fc2ee863300f601fc2fd8053065a14dc7a2819323b910169918639185e10147e4432f924600bc37b803f080617740c58631065d1d469be8d0c8c63263c434807b00fe015c0bf8537065a12dc54a8c7c865f100c03f817f01fa0cba232cd1f0f4a3462231c5290afa1382125ce252006092c7c94397a78a3582197d3c505d90bde4a29188832f1e747b540f9885e00d4269819680eb386c74b8f091e161f3c7818ec10c7a173455980f908c900be491802f00ea036423183dd0a6618b419787550b360bdc478918885ef0a041018e1105ee0e5c53d8dc3156d0e5e7088f0d01a20b847ba8f731eda3ddc7a4863d0b9a3cf40e3824d26121f42197c62d07ba17740c5839723120cbc3c543979c220bdc1cb80d11ece0e7c0ee8c0c88c701d4017892321e2118c3aa8759059a166c272875114c21f146f9863110fe071c702487fa00a3fec2698fa28ea343c43ac85dd059a1d54272875110fe18cc25c847f0bfa00a47368da290ff3c343ac875509ca166c3a886f70c4212dc2c291971855118e49190f100ea0e5c78682e11ec61bdc25b90f11e1a0b847df8f9c80eb00bc491845308c618b48c780750eaa166c6b040758bba062c03a83a523121e2e6a28d6088c7114c87880750eaa1d643a882cd0b361394231878b0f8b3c0c2e9815a8f171d543ac84e50b36161c2298e110c6222f470281c720023fec3be815a8cd349f455d46318eaa1d642728a611be20ca46e7446388a643c403a82cd0b0e38447868c2b05c2118c7cc407580ea0e5e09b8e971e123bd4781839f085e2aba09bcfc7073e4bec5398275152101d67088f0d05c2386c7ce402f924617741058e1100ea18e431885ff185e463c1978137059e166c01787b8865f46241fc8b74826f18e429685851eae3d7478680d1011a37340bd803926f501d6491820b1c221bdc33482cd1f6e01d41ee83f9096a0bdc09b93c51cfe31743c587c515dd04de78682e1026d0bde74b8f091e161f3c781878d0c7a10bc2e6887e826f03447a481c7028a3dac1cb8b1e80eb1774166860b21e218d48a984b70bfa161495b82cf0b3630ac530813715722ab45578ab115761c3403a41379be2161431a85fd22a60e5c56a81370b220cbc17b89f89857368c74b8f091e0630ac2e9842f0516347a6d1c0d11b9a3db479c8f77026e368a7dbc4ad1df60bb2334c5dd03163edc06c80931f820f741fc84b50c4619a478682e11f3a03447a48f67038e0e7c58f46699f960e7c73f8fc71f7245246d58dad0cd13f2e7b39063027e41727e3ca6f155e077497d4fc18bba43c431a84b70bfe3e747df8fc103ba0e7c5374fc19fde4bec0e38a729f7f43c40688f491ece3db40e3839f0b22163c6018c051b3613841d6817f16193ede2568fb197d20bb27cece971e123b0477a8f03038a0e7c2178c049f373a5c784842f1e053e6670d8f659d2e03540144f639c223d5c7ae8e1b01ae034422984b91edd3d765678ab7073e4bea7abce971e123bd4781839f085e346a70dc0d11eea3dcc70d8f489e1b3c3474b80c71d4508ee0688f6c841708ec1054f559dda0e7c6448f6720c610b482f4f4b81a204fa3e7c7cf1d2d3d1e7e08f6515dd3c3606580d11e6122f6846908f0c7a3c3484788bd20093cf62e9877d1e6f03447b94be98b360b4c9e2428d851a2fa24b6c96d19613bf63908a690ec613ec30447bb8f7643846b047bb8c7210147e487bb0f6e0a2c77647b9986a30343dc8c329ddb33ec6994eab906238aa071c1e1038e3ffa01cc059017500be0178ec11e06071477a82cf059a0b042e98f0d1d5600e4776402f838e07748008ffb1fde00bc2e682cf059a0b048028fa31fda134c3be80e29df70b3c2cd4ec995ca1eac5754ebfa5861e8492047b795da2b943db8aea98573aac2e98f0d1e06134c6154b9982e6) (ReplayFast.packedGroup 6 0x174057806f0aea0c14102903f0b124104366817f1df601fc8188edd0942220a2c4c57512d508162ba8e3b1c723ee4328859b0bf21aac9a287250d0901be057805d012200bc2ba8791141a081437d84b3141a15d43c882050df612b406c91470ee2166c4e985e72292180c39290f1207640fc0bf8efb00fe40c476e84770e9a01ba102c76d0dc6470c72280f982f6251a057c05d02fe02bc0489041005e03e4870817b040a162481f85b10fae3d648688a931f0916c607c90410b1240fc3668397040a05ec8708f5921a23e140628edd244240ec2178d1b09c31e9c6bd44df8e2a0c0e3d187b11695081607c9041040a23bc81f86cd040a43840bf86b105e212a4301807f076e137a07cd04101f2138481f86cd060513862bb85f90bba18bc182d3450d6103e6820820501f223bc81f40f98d9a1012057c05d01f214bc0bd857713a21bec25984ad096a024401790d11f0a02bc18284e10e7e2322270c38b09c10c1671c8e3b040a274c32983050b620ca4270cb85207103e602e89d10df6024481f802f02fe15dc25984ad096a410449190f1207601fc76e83e909c203e43a3877d1abd138629284e081f3411498b80f893a30174529802e8327064c3d689d094a715dc5f186e321c20bdc49145898bf20bc4105405d80ba16245294a958a662322549c63100fe40ec76e87d1810a031455e405d80ba00bc04887d114a52a4621783b28fa34be41058f59124641043e88465085e11fc81d4a79a6fa356202ec091005e1b8c81e904114a6248c3168631207610a497c84650cc60172539c1c11db920a64148f5894a700bc7d88e2913a528fe0668f849437050c09a850e941b062c0c7820493a708143298be08583062c5348c7d11ee0b024d8c42f1e9125be06b8f6487ab0f540db4091805e25bc0484995a5b614aa4b7cbe90b0625ae3c8864f27c62f824b3c7ad186525164a281bd03923f5a4a2cfb303aa3ffa47ccb21250d0a1e4e983c484e70a24143827290fb21f46e18e3c90fb35bc53d47c7840607ea231c5a523f50cbe3e38cfa848b1ed469b4091812200bc491820b10fa23bc231832f02fe43840bd839721a23c3401f807700aa091426f48bd8f462aea43ec923117a21f2477c5f905e123264b58762917b1774887487d880a118e36986d721090246017809108c61604491820b279201743e8c6530f8a25349e982008f9f2a643d28a9284df09bc334896f1cf109be05387b304dd1f1616982cd0eb91c1e52c87a514a5118e1058923012200bc38386fb08c612ac32986b50f7714cc38e4463805e118c048478b8ea20eb459844639246118c38386fb04161adc3c5817f095a05ec03f923721a23c3470280e31d521f3c76091071e0d1e2e49190f10df6119425b91fd0f161ee63d98a788f171d445988669075a3db40638f8a8e0f1b8c87086630bf2082c3298923031623dc491818b0c4e082c32986e321c2198c53485f90b7e1e2c166933505830b04383478b8ebe13ec433815e8e9f1cfc19488f48e3b26d416791128e070ca43ae466392ce05de52187a7251d046608c81768c03180435a45b18d6a12dc29789b481230244017858105da12cc38e844d0836107435a42458b62031c12245b19ee207247a442459f1e07247bf4137826e3e0c1208f7e826f091450d40d781ae03447b7409185da00bc491857717c60bdc37d84ad02fe01fc87885850416194c04992370d6a16c409b923f0402024478680831b9a39c47378e67157a36aa09bc2ed0aee198c8d580bf059a3c3409b8f9c8cc705ec17642f78bf2177431a419395761e8455c415fa47e194c19d8662819f387478280cf1d4503e64ca86b4805f03e40c9815f005e248c17b92f9032600bc0af80f902fe1f5c82090430d7601fc76e88830e2a366c0338e8685ef1f5c2fd87d72082410c35d83031ae1064e0af858902be00bc4918be905ee410207cc19325f2248c017815f03261624297817b21c205fc82090430c7a1aec38180f9059e410c3ce903913621d6a07cc0f91bde40ea381c4df2062128481f8def20761c0c1698fa925c61c5418e81271a5a3b74201888e8e2b2d1c3d38b6a8e0740c4822875f0efa1cfc5b58bd91a75162697c8d608a57280c3d98a3a8943078c0e68edd1fce104601f92888327057c017904120861aec4918193207e30bc0bf83031df640c43a6841118650c0e0bf8ed9208a1ee418184118e9a34e418e8b6886070b3c81842f7a0861aec75f419382be00bc82090430d76248c181817f0aee18e4296859326463b747ac8be905ee1ee40c9806716ad0c0e0af802f2082410c35d830312450f6e477830886073d6417b8d790f5635ca17bc42f085a40ec6f7903c82bf248c37b86f305ee057c25380d900bb1884316805c82bf1bcc17b89230dee00bc82090430c7a1aec6f7903b02be03e63aa82cd208a3ea47ac877d01f1057e379862d08c61bdc6f7903b0bba062c25090310de6188431686f7208638e471d84ad02fe15dc29780d900fe232476e8b4d06063ea40af820b012610442b243039c7238ec09384d307b641140e5879d0e9e3f9c81c830327fd128637b86f31bde40ec8208f5917d210bc232cc7308c90bde37986f712460bdc25984a70962036403a42f792461bdc01782f7059a3ea477d82ed096a05fc878807f20764adc1678edd169a134c82242f78de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d60c585812792177403a86230c5a092a041c02f0b024e4c02e847f010612c4226844b0de215642a9855f0ac210743c8816109b647841fb83ff00a61804287408380ba00bc23f85fb01062dca26dc59516e511fe2c086ef089a112c2af85610f2205842d8804508fe0bb2041c5950526020a0dfc96b0ea1020e332808320c206fc7eb447f89c650221d7d07b1ff609947c5431f91ca1ae2133cf051d2e0324751406f80de3ff212bca53210e3e3c133906c840b24d4785407d8b9e11fa017c4db005e01f41d786e50dce081492c92330cce095c83e802920fe3dbc7c687d120e9095e2058257063e193c23fd07707d63c0a18fc40b04ae173c327420589b600bc03e83af0dca1b9c35b861d040608b4102803f08fe41f483f90251ffa0c7c84182cf20be07345b9431f8bea18fc2e187470efa42c446e88e121ba235c18f86151f1a0f744c7447f88ca095c23f82ec84af095c83c82570c2d0816333820516e5199e0c583a50bd2011c8789189123e149c08290c6840b081435245878b9e3052102c40b040a161c327cd071a861efc6a445878b9e161c83e45cf87ca0f9c78345878052073c7fe44db805e01f41d7823d09b62dcc30192590ca61b943738199250606dc40282ef002e1acc1a692270d69136e017807d075e2dcc1d786e50dce31bc23285872222136c0e1842d1fb1161e842842d1ee114e634284db01923e3c0e18f7c89b73cfc0e18f7087ab0ca40cc43af97d2160c3c8864f27c61b949e2823d0402005c8f092f9060a495c2ca408387aa199203ec07d17d201f42c187910ede157c9f1859b01061bc49e2823d0eca0804551801723c20ebc0db86070b120c141688198875f16543928304833306647eb8eb503c63f320ccc19903ae076478342f397ca1ecc5f34199a0c2076c77a40a1a10e409c12f8f8e810700bc03e829f0406160c3c8876d0ede15542ad93e30b36470c377925f15ba4f1411e818f04022a8c31489ed01064ff447c819909b628341688033060a166c9e287650a72199c05087eb21c616e41ec82f30b9e0ebc83c45399f36442497d44db870a0e2408f817913f2136c29c43d5839a070c7e6430596462c7a0ccc3051e9102be7ba8f4904b23d3203ec199005e187411682ed08ca1e2c23f807d0dde095c057907880fb0bb423f878b0de2194403e878b05da1aac3e98587246a220c477853327ea0f5420646ab807e49b402a922b0e39161e3c582ed0fa6161c53f873f152a1c1a2c3c2ed036606d400687bb0b0d01f623282ed24fe268c53f87bb00fa43c438a42058d4a08144d890008ca3024431ec0ff0ca1187614f802e815f1bc412b80af0c2f10ac7b94229995a2cc2102c6a51f36073c842842f1ee1066635b802f040a1bc411e829f04060bb40cc89d3045249ac53f85f18e9e01fa114c78b08ca0bb41149235110617c4783939f1f1d17c63a289d10be23df40628eb48be31d142e49223105622ec30b861d0bde0f744778f0a845317c48428fd71e0e3e3c7b880c5010a08a22f8c74513a2294c31e81db03b236b46d58f9b1dea0bd40d981b503724c84006805f0e7a17c429983c08c7b37f46fd8fd91fb63df475a8085018a078c01580991f9a1fc417a87db264218f43ab86aa94a728340ed8f0b1d46099c7804a0d9fb63df41338fd093a33dd479f89d11d2d274e23282ed24fe016c4d18a7f017a169427184ab00fe0efc38acf9b07871c1c91a8b0f1105066617687450f16119438a83c31ffe40047a490031f6610bc2f781991ff63b041fd8041234a01fa1e1c9d307851c56176874508ca1c547ff90011e92400c7d9842f0bde06647fd8ec10082388a38ac2ed0e8a1e2c07f8a0d0e2a070c7ed82631fa12836843826320d91c5650682631fb61c547ba4a0d9fa21c547b549d18bde06621e1c3050786274438ac5f50b92185c8f892228b2b1c542ca49d38786070c4e8d08704ca3e3a38ac7150386073c75a498993122e324b5c7a714f106662e481db2572066249acecd033a3a8a2c3c4b70b0e1c1c53f8537234a06e499085590b111c1e49a870700da4df4561493580d6019c9be8b4e920b1cfc17a876291df12dc2c38b0f14fe14dc0dc9330910730c43d98c108fa73b34785825f1d451e2e73c87a70f6632ba38acfd71e0e07047ff46ab8efa174c7ee81db211117c626285f08d4b41dc78181cf1ff5194635286512006095481546a5a04241c412c8ff88ccb3ffc7d981d91fdd1946131825d1fc518f631e86650fa6173c7eb458988e2247425b44a18f160eb46564205840a08f21e1cfdb04ca3df2182cf7504ca3cc211ec23d12690816377820520fe3dcc1828f9101923d1c313862d08ca10ac83c84e3077d0c16377907f1ee60bb423286270c5a10ac83c83bf078624142be9307029e0582102c6ef0942194410283050b11081635b820508c91a167a480c91efd081612b842d240a3dd479f8e971e623d2431e82048ca31bbc25090811faa3ff4328806f04c603fc835465197da07042328f05240a095a2c4c08d017216242d8c62d05d916260a782ed08ca189c12b8dc10afa0efa250ce7b060b003417684650c4e18b41e18257a6a610b42148f6c840b070435240918122400c7f1825f1efd02be840902504be09647c682e11ff90246048825704b23e4a048d02b04ca3e0a037d08104ca3e32017c02f0122) (ReplayFast.packedGroup 6 0x8c48574083865e1eb4122404f809e06f46b0802f054e1a2c048822f0bae19345418add0db61acc041863d063d020e26d8d610922020a153c1bd0b86013c01785d7012216a4312873d0bfa0a9c140861d00fd0a9e15381bd8b86013c01780910dd21bac56e83bd0c7a193c32c8683240a11947e9842b03791966327802f0c9a175c34a86210dd22b74326818f0bae16fc32c85290e3223c232cc6e924323bc4099464f805e19340c785d70dd22b7432c45c3805e30bc37585c3009d06f67ac8f49037a3cfa2e1c3051c1e00bc61782ed0d02029c04883f70b3f160c2cf813b266a4d5c407459f9e7604ca1fbcdfb1c72086c6e6404f8b3e013c1fb831e8b533584326818f0d2216a44ca86728b3f013c1fb802f0dd2167c34080d72469167e2cf804f07ee0244017864d031e170c33f864f2469170e3748add0bae196434a43bd8c5a00bc37485d70c9a063c5b9867f12361d5c60287bf26b230248d68c02809f167c01785d7012219340c786eb045e4894027868f10d216a42df86250bfa170c01780910c9a08bc347857f146e195c099929b077a003c1e246678ee20dba06bc6670d8e40f406b8f048d8f034c06a8edc8ccf3d6406b8e968c9f19340fe808d0cc9167e0178c2f0dd60fdc18242458f662b9a057c7b70f75024605780911ac107be01f866681231f1412280af012207bc017843b00a2198c01f859f0c2f00fc2f1818b21ea48ac63d88c88b3f18b403d4245815e35840578091048a13960718b72887704dc3c54245815e02440f7802f0f8a1ba43168b73037e185c16687550eb20914341846521e231d42728229094221fc0e38f02848b0b345b980a721ca31d4272832d04fe08a4599829b00da10ea057c09103de00bc3e280af048a00fc16087c1007e44fc98c42c18bc61a0487a4245815e0244122831f01c7167c0718fe6848b1f140f7802f0d021f4a057c02f058219d43458091015e1f040f787c50bc6062c122803f26322a0c63f8820848b02bc0f7831f005e0b0433a868b0f8a02442f18617059a1d544409189048a1db416242458316193c36392db048a1c5a327c18b0d6614ac32782450b7d0b060f7802f0fa61f12057c1ef012200bc3e285e303161adc33f866d0d021ba431080a7254e2b74327887922920b043ac86170eae1efc057903c8fa7178c87a872500864f5a3ddd0430d8240fa3dbc6c90dae421a071c59f01c5017602e87b68877082476641ef887602443e887d327da07bc5f5827d0f751f4e3e887d304ee4b2a3e9c7bb2595038e0718ec085373ce47b684d31eed02be057829b109e20c4428820915bd185e30b8ec11fde07747f3464f92de3b747ac80d32079173e3278edc8877024421d87c4815f1eec05782090fa510ee01782ed0d02029c2f190f5060a010c01f843b059e4f5a21dc6170876173c1048fe68fab00bc119829e8fa73f8c126902a8fa31f4c3e846db8e2e1b1e36386db20851c5e81e86c9210116a638b85a88fa71ebc76447d1a3ce2b9a3e2c09104691f0609b850e8f7f0c143ab862d181630142448c028cb3160c32c427584ea09dc33447bb9fce403c12c90428eaf0c142c189990cb318844f690ba8c7b40f432c8ffc8bf725147f39211207d0fde2fd89031fcd024604883f70c7a143a1fbc02f01220a7c34083f6810730bc04184db091a160c6aa86250ea31c8485d471d82c2053c0c047158282160c0c0816f02c1024604887078e0e143ea1187b10a1d1c1e017878b0d731a0414f431f863e1ec43d98c2c8d674f3c57245c3887a170a030c061255d1aae58c8c208d4b25b40f78ec904ee30820f1ce33207e40c40f18edc8ca325b40f78ec904ee38bc7e141d383a63f0c76e81db207d193e81d83e9207d033e06786511db90ba6201803f2621099e327826680c317fc73d806105d11a1601f80550822459c03d4667a4562322102cf051d463b3478382051e1621d46a046659e1a20a2328ca3f2079193e3278f6f018a3e32327c0d3019a3cc2318c0cb2201014e02988fa826f04dc467461d9c7638e450d459f8b3e07240e38f068c2f185c0e381c51de9185e76e81cb2061180655d806b1a2517ee4818a731f85154e2a987908b9f3d247b381cb1d2d170e23884bc8b63153c3ea45538a9e45c2287c7af192d136e68d87b31ae511fe2a8919488773f8c80f81cb1d990fde31e878a878734643d58d1c865f2ae43d58ab4863f30343d78c0a836706cc75f42ff8a66504c4398b8085d3017c1744287918e1d8c299807e84af383472c82e31c99092e12590850d76421a125c6c10d9a422a122c4bf0c4a45f202ec05d0f821ed4574405da7762b9a017c02f054a01720d9c32f0366311c69a41b38f860912041ca390f66280203ac49913b900be0418be9005e01d412584b105da1604318844f0ac21f140b041998b0205844a6855d1149020e01785812726020c11e805d08fe0fdc05e84b10bf61b9c14f820316e61e2c18f843b0332010498841998332095c17a82ff256622fc0d981b52576053c1a2800d0b4a0a1a18fc581084e113c2b0816118820c7a05ec05b01790c7e5b98199027a0f0c74b8f071e163c247818ea3010a00d418f43f7a72648dc3784083805e160402e808307ee08b48728657089d0fde041805d17d200bc12586e70ca21e2a125c07517d21604226856102c20b4c166875d05d9)) (q (ReplayFast.packedGroup 6 0xb061e588ec857313c45ea42a79b0a1ff4034934c85471484034848d22c90a8639f811706560c22005c3cd079e002a143c7b1072d099e3d68b6c849f1ea4688423b8f46344a0f1c6b70f46078a102cc45179e26aa06ec0ab040a1fe406e42318f5a356a102d38b0f3a45820f7c735113d078e69e87a91a750756834924b07b5074e0918319062e33220dcc37706ea2e22097c06d025d06365d5837d199505b60a682b902d9033e0678a5e826f0ddc57a40e3893201a41518ee281c30d9c1b58b94819f0ddc55040bd86b6268a057c3190635024655c8d11091a347202eca7121f229d2027c23121c900be017804f00ba016c04882e1017a49b49358607053e0a943768681015d023e05f9365011e11a205ec0cf05da013c02e927f019e02f417083d516e5033e01780910d720a9404840bd8faa0246027805d00b600bc91980cf24fe39ec07180e11ac21be411a8091017a29fc255807e81c300bc027805d019e038c070868112d208d2070c04f00ba00bc06789a30b66038402d8e7b185e478438a828681c7268c30285a500b639ec95281ef05da1a0461740cf809e0174067805b1cf649fc1768b730652078a067c04f00ba268c2d9805b1cf600bc067823503a626dc340831e819f0f0c01781e3063e1a0429c40a187d208ea048c9b70d020bb203ec59508c9017e03e809080bb013c017805d00aa017c050926d24d639ec30382a50dda02be1768a7f00fe10ec03b40a180be0bb4027805d24da1814303860300aa39ec935805f14fe07bc03f8533046a24143b18b730f16379419782fa80bf00bc02f86b9054a017e027805d00aa00bc02f926d1cf6180c057867f0d02028405340af815e4fbc35292cb054e075432840a181060ebc07188f880bf013c02e8055005e49b4070926b1cf616cc3018607050e29fc2c482f505de01fc79d80770a6608d41008041026633541a684070d022dfa02ec02f0372017402f8f4703661bb4133405f837201743328f4680bb01740dc802f00be033c37682670dd61bb491a87cf053e080c1178233040a02840ed824e819f0a9402fc05d0372013c017866510d2063491a87cf0d5619341538e0103a617fc2eb8e7b255e497c19983c7002e017c63282010ea6135a02ec1b9009e00bc3018137019e1b84160805c826f013c301802f0c8e0a8409b835e85431b84356426f82aa0d3a067c6470d5a3d1c36f80ce826f00bc36f81bd0dba013c301864703720bfc0df813704de3b746bb903e826f06fc027818d005e1a0c63d815108ca0a842509359026d06e601784470d7206e43328082888f06e43e882c1854a19920dcc02f088e1a0414f802f088e013c33282c11cf606dc30181b885831a040068017058204cc11a4447854a199420542fb85f637b2197c4471c710a1e0c693c1065e29a41434589a27e10420dcc6f9009e00bc33f8681245e074c0f190e506521c940dc8b7d0b11165625081be8b0f0a645724539809e063401785e321ea00fc0f1830516e628a4336832e849f3f6c7be825f1f7907560e9926b05ea28341278f8503aa3e3a1afc04f005e191c1af45078f563442127c24f09cb38b4821424f84a6093c838432f8e421d72061c47b0922348a048d07d1e0a0fa483a404f81220c7c027832f018602442fd8d610e4a0f0c3ae446180fe4c6421dc5330082101a197c0910549013e01788e7009d030e0488c2e80af015c2034091805e013c36e809101861a0417686630876014430b802f009e030c34086dd0dc20cba21dc6810dba1b8427240c3812200bc02786e12592030c11a85e32549038e04b91e88187013c01786dd0dc2038c5b9804f005e191c2308091259210ec2f1818b0582003400780150086160c3a8816102de030a230c02f009e1b8436e80e3060910ee3708234826f3c0c83b83eb20e90246017804f0dc2024409b8681046210ea09bc02f0122178c02786e10c8e11843c58c49026d1186017809108c200fc1604461805e013c36e86e101c6199491742f38f4a2822150c5290e321d6a0fdc14f150d06f61d383a919090246027802f0dba1b842fd8b730d02024405385fb03f62dca048c02f009e1b7437085fb026e0bca037c64d0cce0982027c04f054202bc037802f012219340c78c2f1ac214ac0de8d61005e0c7c2fd80e3046200fc48c42a1805e0244117806f054106f69e081bc88171acc9e787b115690f0e16783bd859a4f5a1d7c3c30f5a1ecc6ba406f805e024403782a78462178c857406f854e00bc037804f0bf619fc5b942a7805e01bc341829e80df01bc02782a7065f17ec5b942a7805e0244326806f045e1a5491286ed009e0a9c404802f012208bc19793fd02650cbe048802f244a1bb4027859504ce48d2153ce4718de14e47a341fb87ee36f432681fb0ee2160c0aa90d4848b4b7c230809280df01bc0178681014e09146de83f70122167c0174245809e01bc2fd922f012200bc34080a70cca023498f8dbd07ee05a40178091009e1a049178665011a4c7c5eb83050c9a063c33c8a690ee21e24390860902aa0f5c5bb41bd9dfa1d72037c02f0dda2b74048864d031e19e402781bd14d2246c91286810cae04cc130870708da005c007877100de238c1d7824524561d6c3c487210c121404283836e848b16542058586837b4894376830518de14e4041404f805e024402785d7005e) (ReplayFast.packedGroup 6 0xb5a2eac5ff0ba9185e30b821f040e3a4a314ca4d160a01ac59b461da63e2a9230bce9504263b2a2dfd0630e96421214dca250b7e3eb414d82091f4e134c81145bf8c2e18744d3419ba542066a0dac6530645005600a81b48b7b00543274589802a16222ddc01523fd03a600a80e8874300541d041d5802a07521edc01507b5046600a81188b6f005463e415d802a0572076c01501d907d600a81f48b67005462f4121802a04822d5c01513c9165e00a866e8b0f0054411451d802a29a20a8c01502a1145e00a887889d70054396449b802a2942243c015281d120e00a8628887300549c143ed802a45221e7c0150f290ea600a862a874f005447b43a5802a237a1c0c01510050d0600a90aa864700542df4027802a009a15fcb09283506ee2d285a703fe005c0dd4021802a160401042b987ba18ca14cc0d5243d0a0e54f865f0cba334213cc28304f20a6423d84851ae50a662c3828387da0a0c241848715990a0e1f68acb0936358a13ccd7f053212446b24247a02e3d4c10f9026846f229c05341bd8dda08f20cfc18f031610e411b41778ee24dda0b4c10b275a17ec40c839f229503e600a818f238903663b893e4804700542cd93c10aea14bca0640158046036407c8015149103e607c869f002b16e400a40d98ef2036434f80f99456005206cc015004616dc2dd85bd0b6616ac06c8a4514564b6a06cc02301b22a3200ac02302d203e400a87bd0505005607c8169002a008c1918a4882d300540bb8a0a81f305a406cc0f901b105de01187a1140d05a6011801502d21e9434f8a4882d300540bb401d8aea4d1200ac01501b2007407cc4ad01f10076011819e802b008c00a801d148a288450c816913d225040118a450fae05fc0bd8a1712c6280c2cb8986803b16cc2de85bb0b5616dc96d80d9074e007485e817b09d500760118a230f8627ca00ac02301b216dc2dd85bd0b6616ac0de92db0aea4d14317817f0f62005400e807900460e9450389fb13e2254c495860f075a26820dec1bd01b228ec51a8575268a285c1d685ab0b66008c3178a450a2e0e9400a801d02fe250403c8963091a01a478d87470e9a4d7445688af219e0e7415c8380837b008c2db85bb0b7a16cc2d5858b25b61eac522402381b2005400e8341057e19d4123807900460ea428e8a1313fe01a41e784a7037a256c56e87690dc209e21e7c679057e091c011851d14260ea450f848d0cea01a41a08015003a01e41d285ab148625f40b483ad1e3224dc87a83cf014d19e628e80230f4e27fa13cc27906d22e6476f451d857e119c06c43a980460afc06c84671275008e49787b30045091e06c83a518d9008e33c86750a3a0afc1a083a50b6e008c495897314164874974876913f627cc2c181690922461c8da89d904022304462876706ea235444582470d321e7c2778739139a26f4299838113e1091e495851d230e232c40080d9074a00541d4801d10d23aec052807913e201a41d685451da2091c78f46798cea147415f87b31256282c97489f3230e230455f913b02d2276233ac2bf068203644a984670f66257a233c57728210afe233817b057d14ae1f28f1288cf26ec29543cf80460f3c37685b7004607f411e43418a6e03641d2801507520e9c011801d065a03f40bc82bf0172251c63884710dc648b403d8340837b036423384a7037919ce6728cdf075a3382333c667170e0dac645466786fe0da45cb46638e4e2c2416e4659957e4eb2328c4870902343a327c18f23b118f635d86c12131189e36486d3214118761038f3509a63d4230bc21f04263e9426990128c1341447d584d320b11256109901086671484199448b8b4e080203ac075092a2b0c2458ae48c0b173454844bd8d1647bc47484bd0b6106d68a491f682d7231c0da407582d601d22fdcd3f275901d603a8d55091a35ca2e5d0b31321170e055869a8b53019c83993b088ff485c341847e8b3f3674954459d8e5216743ae873d150916562b58c3a8b1319d48558a6927b515e6085847b22c24d5440584e9026110ee035843a8a731aa423845098f023caa12fd0112096097c7c342f188d611b41eb82f089cf0b3427344ed8a32217226dc51909b10b6639c90fa857f13ac233401180320042074cf4517ea166a012d2e50e4a208439d80e90e7a445c23a82d902920afc95380251975135e87590c513891286147827d17c911e60358c6088bb01ac276410197be0404176426b84d6211c22e4475832244c222ec73906f6331a223c58b0f5e136a1cbc491072d10ee2b5882c86cf11d41b340db88f2036a18cc47b063109fe1a9827e858311d416041d3863a074a21bc02b1b8d10863ba8420836314244cb415d831e06c2010c02102b90f5610b87ca84d70dec13543bb877615e21e7cfbb263e305a1e6c48915590f1e3d58d2684d309a4424845c87871a8c525437988260de21d0cf450eba189c43643658c061be20dcc365037109fe1b1827f063a0e821cbc569012e26b21bec4970922341a06dc289012e02ac20a80db086e1fe429e938480171c3c0054367875a14541e58a7685830eb42b582c086bf02ac10283cb0e66447a1add15b12021d72199c31726650cbe20a83cb08ea22c4448843085ff0c7403682fe863302ac8b087f9012e4e8a143c397050e22f217fc5210b964dc217ac60b0e122b8a177cbbb1691))) (q (q (ReplayFast.packedGroup 6 0x7ce2e9877f0a1104be1ec848d1a15043668f848d1a25040e6898d1f13922aec6088601139500461fe80111ad5038e0818585095a02342bb832101c61a3c212918f0aee038c19d8585095a040c0468321235603bc0bd855f023a1a3c2338b7502fe04bc13340e38b0a12b4081808d0aee0c84347846702fe05ec0869425247e08fc0aa83431bce4d942b2816126564c1c5ba93450b260d1c1e080e303e60b444128b85055508fe2c284ad020602342bb8321031e194c91f8155087212f411f410d895a043211fc1a1047d0c8632b84530a021ab2081c30d095a11ac2a681030b25057e3d687a71969040e256846b0206153474d853104ce12b40bd8103217a11ac2a68e9b0a5a14942b0816101de04be0af87ad0f4e2f346af8d7d1b2a30dc085812e82bf0c8418e87a7186d040e25689a903ee13ec354815f0d5e245a07dc10301f6009a1d5c32d0b6d0c3627d84ad1f910aae7b48ef720ce278483241f788de11b427d91bc83e712b40c781f721da0d3421c84bd0bd608fc3728c588013437436882ab055a00242d081f28097012c268845e836b3a2c744856481c713f418640df8bf206d206dc2b3064e0b52051c10b024634e414480db1a220fc469380df1a3a106c0519209094a13ec071846b22de19d460c803f0469037e24c80690512197c04b80df0ff61ff44498b01116610d44c883ab1a5d036e00e87d71a4e036c68e434b87ca00d42e3842b06951c665308aad075a2aba333cccb0f4a33120dcc1b90ccd0f3696984910799123e2478ab5092603a2247c491091e2ada38bc7a71b051c5622b82c1113a1df46d8445b890a1a8c22d44bb8bc612ea12ad0491fd2095480a40eb8b9a03aa387c5e30cde2eca383d0391ed6082481046e382aa10e21b1c4df06c62d1c3d693c686c7137c2c186e315f62d1c4b08b390f661eb4074827f16d214bc1c38b610e0e2a7c0899181102e1c9430f80230f1e166c588830f05160d8c1a986bd27ae029c5ab80ef067e2d42383cb470f5a2da426f87b310aa03a2371cb470f6605ec07446db8772315230ec73b0e7a0fb41a0879282af05fc6178025a37203f489f832d0049029e0ab80a68407080c30e40d9840603620ddc20303750afe10182be8b7b16f405346d3a7aa029a23fc47f014d038e10180e280df080c037419984060662364c2031c41108621080a682bb057405340ed81da029a363c9b9014d16ce2d980a68243048405346c18406320235ecac1014d04ce10181328d731d0c05346b3a3de029a357c203148d1ab61018a8a8d57080c35e436f84060dba352c203101d0a06101828082a30544053469f840626da34dc20325491a564ab80a68d27080c4ce469184064f92347d3eb014d1a2e10193028caf080c32b468984063ae2343c8e9014d047608e80a68d07080c86a4261840609822d6c2030b591a0610192a68cfb080c95a4679a41a029a33bc203240519d610192c88347080c0d142e784060b9a1d2c20307490d061a080a68ce319dc05342338466029a116c22d014d08be11780a683ef07dc053466f840643d214fc203053d07e610181f88cbb19c405345c184061a4a2ddc2030d2907fe10181fe83fb080c0fe45898d12029a2bdc687014d12f633e80a68977080c3474453840622921ddc885014d0ee634580a682af1db43c38156870f2dd42b8852511021c8c90e857b070e30e42cd80450ede11048cd858911d5005600a80a6870f3af439592f685e3104c2af913c84ff03a413f817b14c509fe55b82870f5a2bac178817f25f21a2c0538a9d14aa2aa413f8a7a85e3438455b836b02fe29540b18acf05e22b5c2548ac506d2298499283ad153a21541c38a7b00fe01b478743698e46487475e85c085e32b3c870852f127a15dc229841509720bc45308723077615ec61c859b0b121dbc47542f186d605fc52a84c30ad609ec54e8aa884f71dac2cf42799f722754978412d96d601a46ae4119a7821c941f682c481d335840748b651a6619bc67e8119178a02043d68d9709c6362c28c881916021c9413c8a9f025a03bc9eb42799a661eb46cb83291a6604645e280e916ca1eb46cb872509c6362c085865d014e28e456093d7075230b46b980ef1aaa0c7409741198cea04620abc6870b1104660a781611a66053c9d48ae501d22d9451c80ef020a362c1b48157023209e46b9856b04f60bc46aa83c1097e01d4357806920ea0e6c8ae42f19a6630bc299914318c509ee0748b651a662a7c1c28313021e201c8c58c6284f334cc655827b15ca09e485f8d7f0d621a8c2dd42799a66197413c80a682af1974053814f27520da46558d3302ae1a643518d7f111a108c1e8930f04f312f463141578cba029c0a793a906d2041451c82790d620ee43ec815708460bc46b084bb097e30bc39292f90a66162225dd0bf104d09e600b814f27520da46998cab04f62b9413c84bb1afe16ee05682a51f1112ee699827b15ca03a45b293871aaa448c03482a51dd109e613c8423261d09e65728d7f097609e4864436981f634cc655836904f628e40b985bb1afe1ac435182a5209519d62c18d6081d319740538d331472318c6178725065a03a2337cd330f4e0a346cc465d9a6619746cc8357005d19761468d3319fa0d4c017436386c6207441e428d851a2f5a327d3a5014d18ce28e87608c5705ec64342d78566) (ReplayFast.packedGroup 6 0x144611c82cd05a60b1c28481a31ce2144427c8451000d068e2ee81a28a2308e41668e5f058e394c70b82e30a06141418482d309ee1d8424e8e8908422fda141c23905a6156c2a587930a120b1c16684490a0614146ec8dcd1b92372c6e88dd709f21e140038451061236fc171828319a226942148cdd1ba61d2c3778dd48a1308e41b4849f893e37346eb82211b89127e284849f1c71142610f822b1c8513e610a82131bad0f5601a842f07aa1e3227ac28f182113c6278828b051e34b2278cc09052230a2274c4cd085e134674287851ccd13366e687851bb112ce0438604889315742a581610ab2152c22783690891120600384811b9a081c6e244818426082471c4449889212bc258818b0aba156426485030a9613dc22783b90b66485c16682d3090212563b081b2890318940d944498ab2152c224445d88ba0fda123c2470426082481f438d86620e3223fcb030412087c8114445888a125223ccb03040e3d4218dcf5306363dc222fc707088a3d6a22ecdc5043236ea22cd03d044a3f120f5c1eb1e9d111610f82071e9d108672f81cd1c2d0f3e83181cd20010e7e988803f04790da62f180430cdd0cce32b8343055106f60de8234865f19342f185ba864f15d427c89a88637081c7b042a98cae1a4415481f8863314dc4da40d981b21e42160c5af05810bfe29991d2858316d423f42bf873600ba14cc837035d09ee23a863284f30b3415f4267893211e20c8c48108b905b6365829882bf043c199403b80764d9a06fc18f01bd04c632e842082330644382832281db1c942cd8a2908ea046206ec32701d901e623d88b480370ddc0b64013868e15dc5f187ad02620dac08e810b0026006c03c8ac715a2148406e8ad902be02048a78aab0a7a15049f185b90cb6298416083ad0f360cba0afc7ad02620dac08e8013003601e406e857717c62b1c1a38ad115b20f2c290810b1036207c45084570f3613d426185b914c1056e69893ac81bb250c1a38ad10aee2f8c56384ad1132164c53084fb22822b842d585870f1e1aa438481f7138a029432c88a880f3004c098811d02160dac3d6857717c601e40af84ad01ba164c9d6851110322c040ad415f8f5a004c2bb8be300f20d1c6a38131023a042c1b58d4f08f64584914880b09d2056e2e28c1c80f3004c098811d06d61eb41a3852100d201e40ad8d67015612040b4415b868e004c3d68079023a1484098810b06d603749d688191602171461240dd826215dc5f1845e80f304740348521002604c41b587ad0aee2f8c0bd848d02d20294054815f1715006e0098131023a0dac3d687a70aee2f8c1a38aef1abe35f42908069091a316c0b4845f1b11004e098811d02161e9c2bb8be3068e119c009801b15a62b6c56484e302b60bfc53e401b802614bc1a3801b125a0f3a00dc3470aee2f8c098811d08ce14bc009836914c2006c261836b0ad6105413d91b912420f3a00dc931079d004e2bb8e9b08e614bc233811d02620dac3d38be3068e004c00d836907b201e450e83ce80f31464055816900d2019c609401b9a9235a406e839f1889004e2bb8e9b08e6119c098811d06d61e9c13382790a4201a40b480a9194e01a4233857717c605fc1a38369264a0c6c00d801302ee277c513807914220d4c71842a78a5e30e42cd91130eda145a13cc52f08ce15dc5f18d51141e0f3a133c5771d3611cc098811d06d602ac62d8319275a206c45091eb0d4628443d3857717c6328208ec13106d61e9c2bb8be302fe0d1c08e826714b22d6c5aa8467091a2d7c05591610ff2480458a411d82620dac3d6857717c605fc1a3827914ae2d4c5ac848d023a0a1418c8b5d095a038c44c8593264a2d8c27d83ad209e41d48179091042a03fc84f86e108dd04763d6817f04f2295c2bb8be316a60d1c5ac8965026204745978a5b0abe1dbc59d859b17062d74256921b09d509e6508846702620dac0bf834706362554489831912b104c63d687a702f605fc0988aff12920c6c57e413184f216e413c81310f5a05ec5e0897f063509e609887ad0f4e05ec5e684e3178504c625987ad0f4e05ec1a3813114ce2ee45e6806908ce2ef421a8458826312cc3d6857702f604c42228285099a12341d6809704f246c415344cd868e2edc4bc831a82631eb40bd8131088b1114532413194b6166c384857717c60d1c2669325096614843d6817b02fe01a4268848d075a271445688af219e0e741f784f102620e6c03f8f0289a328445db44b38f5a1e9c2bb8be302f62ec44ba831b175d11fe28b83ed0f21024e2bb859309ee0d1c2c2877102aa2f5c96f80932701117e05280a902bd111648a831b8a5e0f3a0afc4ad08ce15dc1a38b750b2613ec235815f0abe04745be87910e12196c18d87ad19450c6e3d68c9f152e32a404b92ec83a71e8468840af815e20940e9831a8873070c76142639e223b1c1318f2483a7074c5a44435a58a262220fcaf9164e2bca1a3cbd30a5a149425983470d1e1ae45d9847f083a112c0229409078a1bc42d286b4868f2f4c292852d09ee15cc2598585053e107c1a386c91f750d962ff8364868f186c22584490e1e15849d442ab85660aaa19dcd9b15ed0aae2ac858506a21a4c1a6421d843a37dc6ff82211bf5087610e8219044e390a10ece71043a38e211fce171c321e1470641b58ab615640da84451cdd)) (q (ReplayFast.packedGroup 6 0x60c2ae850109ee103c17c85ff242e140c28282c7061200da0d0c0430c3600243bc84c523121564281854b09ee0e4422686d3095e061c1698494830f010c26291890aba485a0c1c0430c3613148c485590a961b4c152416d89f239c410b8dcc82cb37641158e908013131402191890aba0024169921680130024072c043098a46242ae82cd242d002600480958aba152c9304009898a010c8c4809501ca2ecc2ad83bb00124db443e84f51575039626280432312156c04a83bb0ab2140c2a584f7072211343698761095e06ca04ac61b0085002602180950c3613148c4855d0ab60eec0728e371c7238d4721847d0011039626291890ab60eec2ae850309ee1b641168e711ca60e4400383510ec2127419b8d04812b131402191890ab61564281854b09ee196c3c980951cb238dc072822b1b950256021861b0129039e6ec8dc91baa14246df40958cb602542ad854b0f26010c07383911c92140c27b87611c821d2c69e40e78ab6152c3c984c5008646242ac850309ee039204ac55b0a96196c3c98043098a46242ac850309ee0254072c22d07221b4c3638494812b0e6c71c404387ba112411c82cd05a6068404a804301ce039471f8cd9027e10bc6e24009800e0d4419b8ced18020d74188800910d504fe68f8c27063a03f45ad40e587ba112411c82cd05a6068404a804301ce196c2ae854b01ca04fc0ef81dd038a06d411f85ff24da051612d8db8827f039404a804304720b4c224813f09d2301209fc0e507ba112411c82cd05a60a0c0d080950086039c1cc83951cce39942e684e9099a0ecc09f8c3f010a0a447358de3028a12ac61140e587ba112411c82cd05a6068404a804301ce0f740b283991cce373421780e482cb196c68f8c1103be07740b28dd11d0236bc201817482cb10a42178dd31baa100c6cf40e79cb238dc72d8e630f0a372c2178d1f01cb309c145813e812b06841418239058e0b4c16683dd0316156c26484c10a961de43c9834108fa17b40038187012a396471b8e5b1cc6392c6e583a30ba21bfc19b8087006a0d74437886b10ae43a447988cd21ba002415883b50e22191432181ed01ca039c26787371172090c12082ea812b156c11c82c705060b4c2a58793031613241a082cd012a140c282830902ca18940e541658a0613dc3b081ca812b156c11c828305a6152c3c9818b09920d0428084f70bfe12ca021c1a1050608e416382d3059a1314281850502da0c24021800708fa39c47488e431cbe0e6404a89a5259e077c0ee8e89248636da04ac1a10506010c003847d1c8608e41668e5f1ce20e641698e910a061414163816d061213144448e8f012a4b3c0ef85d51d1102560d082830086001c23e8e4304720b3472f8e7107320b1c0b685030a0a0c2416984f70ec21894170926d1bd236dc12981dd17c9010e281850504720b34163816d06120b7c0d0828305a6062c04a80431cb2398c72f8e4b0dfe0cdc28b82ad05f22164730884102c902567248e391c6a0cdc0049266808708e416385030a0a0b340b6830905060b4c02183dd0316140427b81831ce212cc0f485030a0a0c242ae855909960be42ff89a3012a07540d241838a060b7c021818b098a13dc1cc81831cae394c0e887611ca2077c96741d183d2140c28283090aba156426582f90bfe39544d18641012a07540e8418387320cdc00487dc82db060c0b68006830706841418239058e0b3423e8e711c86397c72983990a7a060c70b453d8a0213dc957926b0819145e28084f7081a01548f0416d8316112411c82cd05a60b1c14181a102da07a45f885010a0613dc957840d080e1d849458e7d263507466d38de103ba18c20d2ce671b9a36ac73a8de3006a021c0ee81d10fc60692259c40d01fa10420b6c50309ee05b43b08185039703f405741858a0613dc3b0855b0aba07a41a884c51cb238dc7318e5d1c96382c19b81c917fa30043868bfe82db07a45f882f9006e100c0b68dcb1c6e396c7318e4b1c16398404383a30ba21bfc3208185108a07420b6c16d039612cc28b8dbe8397156c2ae81e906a238d466d83370395145e2ad855d03d20d441cc84b31c12384c70a833708563382259c399048207145f2416d9c7239646e68e0d1cea39ac0e2816c806f145c01b8e391b9a38346d584b31ce9145e6e58e371c1636a473084b3810e071c3a04037896600dc6e444b38ab615740f48351066e12cc1cc8cdb039512ce5fc8cb719b60b8c0ee8da0806f38d46d38e091caa03441cc803683972fbc65b831d01fa2ca20d0c283034208e416382d3059a11241ee818b0aba156c28185050a9608b4119800706a21e4c28b84b306120f547388e5f1ca6375c70b833705c632e45f781750396100c6db44b38bfe0c2c95f43d587aa399c2598dcc87ab140c28283090a7a15043c285b507aa37242d08dbe8b6b393c70985a1866e0b8c65e45419d0a0f546ec453d9b960f5472d45178a0213dc203850304720b3416987610ab6152c14182330f2639f415245118a06141418484f70ec23a1472d8e4f1c263a043c2850985c61d2c66e41cd8a0613dc3b08e671cee39647378dcd1c1a10bc3a581cd18490a0e11c82c705a60b3428084f70a12068c2068ddb0a1213dc11c82cd05a60b1c0d185030ec2112414185110456085c7338e771cb239bc003842f0e96114461281cd1c19) (ReplayFast.packedGroup 6 0x5165928375166904760a2811d00d2002208ec11d167d05166a487a71a0d029e2cd80a70f1d028e3248776806f1adc61787a9006e05fc17740378d6e30bc3d480370f62078c68e87d7049e00240bd8ba901460fc43438d26806f1ec435b8c2f0f52002401b817b175100de35b8c2f0aee1ea40f18493028a349c9a2824f035a14ec0d78d2f075a06cc3848c3917ae33ac89d8819006e36120d9c0690216271461d88a901de2afc9ab913b19d506b635b8c2f0aee1ea40f181451a4e4d141278493035a06cc9f1879119d61d9c89d8817056a06bc69741b38f521adc61781e3092615dc0a28d27268a093c0d6865b035e34bc26183ad0ad610c44488abf116e1e648a741af8d6e30bc62781e2835b15dc0a5814d19d64f8c32d816101de253c6278d2e828b042c2e188a3103e469c64d413f828a04fa0d2c4591ebd068e3288d25093234220d0c47f08f1064e2bb91aa8187004c19d40398a1600e2041c3af0186020a0c4c5870b75061e683847b1a1106161c9802e83071cfc0bac52f0ec5015e01f807f00ee12d4296805682db0e9c3ae416583f60582061c47b0922030c3d68d8082b31eb46ab4145828a40240e08f12828b076c21c413f9fbe3ed40e78eb682230d1c01740eb8dde1d72073c537075503969f1820281bf0df496a40dd892e4e8206dcf2f1e62081c79640cf933e1b5c313407380e618a2058cee70f023b7204ac10b0b964eb2049c45d07ee087c1128df680e729b46b68bfa809f0d1c1b140278a6e0cac39f8663022e05249ee82b301b60a8401f869b00aa0372004c0090106102c01387b30f4e2ba401791b9154e010e1a98a10804f249c00486690816020c24d872515c2246c2cd8b7d14de19fc3368aaf0a3a45641e6807f06761c649928f19096e1ba437686df0eb61d7478d8ee11e3e13ec0e4879d08e23b141928f0e8013162c0138009050e09fc3d88927070e29843928855153a008c61c8a9b15420c3c1968371149e14640bd8a5f029a319c01bc0ef2669002601384e3004e4384530801300122aec1a38aaf095a12d45588aad0e2a1a8c547400980260d1c5578925124e1adc01387450b1600243bc9301228e0a9c48d87c908e612b4556870914c21c644878911156214544e2843309861fcc45488ad2252433c68b845726e20124042879b0d4600ac21f80b1022236d2013c58b006e09fc009802702fe293a01bc7b10f522ae2013c1930aea004c0bd8347228e249c55c8a5f155e2ab439a8523021616e45708a610582161c01380ef006e12b455881590e124f5a01bc7350a4605ec52f810b004e03bc1a38aaf0ad6130c8a38aad006e2ac4049841506ce2a8406787970b3d00de2ba933b2435009e2619147155a0d1c55789270aea0cfc45488af1b6a22c41ce8ab1095a16ac90d812b0f22104c1f1865b129d002649487b3125200243d8893e801324e40098928800f131400490ef00e6001c01382a5098a15642a5844f07b200dc28184f70dde1d8c5c8855b098a152c3c88013139d00de0ba8dd11bae10a46e940278aba152c119836902c1001e2a580070aba0582003c00706d208ca003c095004e394c2a5855d1ce200dc003816108a2385c06f80731cbe0b8c1168189098a00248778e8307460b4c0b285d10dfe010c198866b10b6216441988d1009e18ec1738de881bf13242fb85f51d1e3a242ee80de809f385c02680090a0613dc0d781ad04ca1084747827905ee3a22021c6ff05c619dc3458e8f1bd217dc132804d053218ec3e340379ce2394c0398e5f098a00248778e830ab2152c227855d0ab607a419b8351073619ca013c5590a96131400490ef089e15742ad802708a2001c1a8816d04720b4c3c98037010e010c31f8e671c9e134487b404385a611440038073006a10bc0728e59027e1df473b4037898a00248778042804f013c11c85590a96131400490ef089e15742ad8027045a001c1a882d30f2600dc021cdd11b9a3724266833719e500de2ad855d045a0d4400385030a0a01cc18485590a96131400490ef089e1e4c01b80431cce16d472d40438a0614141848035085e039412b8cd0806f156c2ae822d06a2131400490ef00e6001c2a5879307aa021c274823f028a00ac26880e5006e0a7472c40378056152c2ae822d000e00241f483e701ca06d47358e750dde30f2013c04f0472140c2828073061215642a584c5001243bc227855d0ab6009c01b804305a60b8c3c980e70456399c6d5842f199a33441f481a30369039e262800921de37442668cd1075a333a027c2390a06141403983090ab2152c262800921de113c2ad84f705a61e4c0278681008609e40e6816504561e14073404f80e6013c16984c5001243bc2ae855b045a001c1a883d507620eb407580e51b92133419b8cf681d7140c2828309001239647268e0d05c62fcc660831d01fa2cb2072c08721ce1f9c3f890dd0fb6500407583370f0a395a027c2d300c603bc28185050612131400490ef1ba2399c7278e851c26396c288878505c6182c09f8ccf085a20ea021cdcb0456396201bce4d04563722013ce0d045636fa004c0e500121de40218047098a46240c585030a0a13dc0c181a1009e001c01b8401030e0b4c1638761004e0614184813b015d009e2ae84cb00aa009c9d3813b263100de02181a1009e001c26291890316186c26485b30882)))) (q (q (q (ReplayFast.packedGroup 6 0x4f12008c64f053e08d2002c3630fae34e46928d0f020e05ec5d34003a52e0d62000c009005e000c82080011f22031c7b9400182f6001400090d12115001600180052081000e000908b00223c24185800321090046000908b00223e447b980d31c0641fa001c0111f2200048458e0300223e440288003200217d4015829f1ee600d47ec823d006617242d189db105622ec15286b70c3200bc1ee804c806b00fc03b81431f9200ba015c00121163dcc001900100560a947ec86e70dca044483f9085005e078406983cf23123c240a0805680233dcc064801120fd00b60bf83628057000484581c3054a1b94842400380060046000820d2115000e000908b24b23c24301907f019a268c7c840018002002414f90410006001683f80d51ee50006001907f013600b47388e731ee6004400080d501a64104784822d00e200fc028819501fe40a498c807b20c641bc32080870a6a04d412e81f1017a20fc800883124a90006008802d1ce239cc0028f09007e000480084112622268c29a868526410006016809b000208b4814825914d500067b9800320fe026c82086cb049a0a5c427884d10621fa471580010be500167b9800320fe026c016806300560124800803520821b2c025800507ba0f9c21390f120f100d6016822d006a40a2024c0111ee6000c04d869905c2268c535927f0c0e023c08f86a3000641fc8549085013600b434c8e7314ea0d2c62681dc80233dcc001907f013600b434c8f91010a115406480111e1201240449029045a410436582531c0e1fdc6fa4011831600fc008400380063c2402e90411e6e0022001c05d04160174820809b005a02647b98055200217dc09380f91f2206ac0638085105e1fa400140f980a2065202ac02d1ee600fc02e904101361a647388e7300aa104498882e90a6a0f741fd9085039241e42e3924f1176214c2638f9101f20454485412781323dcc02e9041024e20bc3f481391f22031c0428002827301740168099024e44544259041049a418c01f809b0d3201444c6906f072a0a5494c81c8824f41042fb906301360924926906f131a3e4204cc05d20820a04016868123990176016805d053e08b202ec05d2051000e001802c80bb00bc2c880991e1201740044099805a0a7c7b980870c82026c04c90010bee09643f686bf1f2220fc02880ff1062065483781a905ca418a04cc02d005e05fc208405d853e3dcc7388e73006a03148008f91017a01740b880be806b026c3a080871ee5000e04c8003006a109c91090788137026c7c8812702720a7c0168f73045a40a40be814720fd05f60ce88430fde021422a80c9013200040444147854a1bbc0179085096a0e7c14983ce8273049c016829f027208b48144139824e026c7c8829f1e123dcc0ce88430fde10da093c09b1f2241047b980c70011026e0938f090136071c8204127805a00fc98c80b382fe00ba016c923005a026e07f879d20dd01c62fb85ef042d017615284ad005d01360be807e805b3e447ec8923047a013412889231fb239c47399085005a07640ed81c320c63c24800926d24d60a94303802f05f612d404d402d805a41e48428fd90b923dcc019805d1e12031402483e90335017684285ef1fb23dcc01989231ce239cc02e926b054a01c40179063096a12b45bd809b828e01fa038c5c9053e0a942d186b70e2501767ec90850b923dcc0198812805b421402e802d1e120fec149402d9ee603147ec808512460a7c016405d9fb242142e48f730066418c0ec805d1e12031402480b31f5e049c03883dd0136137484641279fb2418c0ec8f730066507c3f040b383b200cc09387e527f5026e842906303b217bc2e485bf12f620ac45d838e80c30f7426e405d9fb201041fd9311102501360c78f911ee61a6483f80c908aa0174784804d210a1b3c1a590790082018483181d90023004453a4061808239c47398139002229d40e1900112160ffc988404d80ba3c247c88f7320fe032422a8033010a490c800804d04ca02cc3fa87e900c241e4215809a80c3078490c405d9f2241fc22a8f730192021434c821f210a01842ed805d07ba08640888bdb2002070410e40619f223dcc83f80c920f2112c4f0842b07fa2b2a02ed07f1ce239cc2ed805d03ae070483190010bfe4abc73d81b105fa00340f083f5281101767c884550d3239c4739821d20020174030421f8b9217bc36181db07d6236210ec04d04ca20d20eed07921e246240ee833c800b09348928297000a3aac4274219920207865ba802e838f071c0f08217a0020b848424213865e0d1c18a41a5834a481a0cfc0370809008616982350c9a177c10385bb0b021a241a380931b7a067c3e3869f08a61a4c01082ed0a3a188409e83470bbe0b442db84ff225606020d2c1a50432087c7a0420785a608d46de87890407024c03740ed81da1c941de41fba4e632720f6c5510aba055415440318b3600c40f98c2714fa123460f41e9853e248a0f1cb671665077e635866683bb13f48aa40e58aea03920e8d35f082a151a09ec13d2459073e0e781d11e2107560e7802903a342441f49094839f073c78783eb2125073e1f3852a839b37e410e86c88397081c76b41c9a0824214362908a81b7036c7c082131f090716123831a836b1c1c222845e8367160422741afa06640dc1f48eda835b46ac0b0814f1735) (ReplayFast.packedGroup 6 0x15842af91410a623a6c1a3918f16ea4d640fb86eb00b6015c07193f102c21a5c16582b30586030c05781031dea1dfc77f405b8ac2296c5be820702c1015e00186dd095a164c27d84690abe09bc00485311d36463c00d86eb00ae01a402d80130289016e25680030dba07dc0bd859309f611a421180b900b600242988e9b231e006c1a386eb019a0474246807080af3b3c066400381aa15842af84ad0aee164c27d914109ee05ec1a38057260a2dd49ac801b0b0a03d4960800304de0d341b7822f0df21aa415d815080070d1c2568057260a006c5ba935902f603d419880d50ac2157c2bb859309f6450427b817f00be16141c582df01f21bf407482bd01c60dbc001833b1dde3bcc1f2881081f303542af8561068e12b402b930500362dd49ac817b01ea4b042bb859309f6450427b8585257a0dbc0a8822f0d520d9458d40f5871206e40e740e986a20d3c15e838a81ab12b42bb859309f645040bd834700ae4c145ba9359003611a423586e110ca035411a85e30dc60e240dc81d481ab19d491f84bd0dc5012e025846c80af12b41a380d50cba12f45ba91b700ae01fc25685310b26050409d854d05ba0b5490d811880af0d1c2568b75081205fc02b40d5895a0d1c07a80d50316376c37c86470d520e9407485ba81ab03d41a380f90dc2191c11a809301a903e625680f881eb12b407a80f9853e1be207ac5df0bc612b41a386e1046a06941088b1d0aee43840718747268a024200fc64d03fa1a7c007801f1ad503a60c5876d0aea13ac3c740dd868e11f406ac5bb0b0a296c2ba806e819b004c0fd40c98b621aca031c0630aa215742ab8563053e032430d823502aa1a92064c29f0c36248a03ac72f0b35018e30d8063088207a2031c61b00c60a7c6de8923012603d2031c29f0c3608d42d8834704c201d403140bd8a9a157c3c8408f8012023c2cd87090a36135c64a8ba317264f8c672408f814a166c3848009091215a428d84d70b1a3254465817910022d0c2a28277181102262af82f10f22025c52d40439e263c1c19a8ed4804b04840ae401b804a022400d808f0086004c54e87b100361e9c6ae408f8f66006a012c01b017a006c0648025011e2eb2064c01b019a0324044801b0f4e00443d987b1005a28546ae827f070e354c5ee8c1a81a71c94011c4750045033600d808f8026023a064c7b119e100b6009802c8113006c0448025002608c205ec17b011d028e09883a68113023c00d40258f62006e00d801113de009468580a31a26006c021891b0a0d00960518d13004a006c02189ef0ace144c0088507155a02f42c68179118a121c59e8b01011232fa05ec0dd11a60df2051c01b0f4a010a04cc271015a0e5a012c01b037e009400d80432372141a012c02519bd02269d88c02804b006c0088b9d029a2ab402189ef0a0e4df41bb891b1a164edc04488d306fa21dc08580251679006e556801b1a0e0264044817f167a05ec5ce810b030e323c04dc0ab234e1a8c99e40998136344c0e9809b08ce026204dc17f167a05ec5ce809b19be05343b5913b06ee205c0518d0f049e02f439c8855197d02f60bd8b9d0136337c0a6817f167a44ec40b876b06ee028c687881f121a1e7c34e8c8e8147006c683817f167a05ec5ce810b0aee119c25688991a22164c685873509f60de415a409b82f615dc0aa877117ae028c04d84ad064e0aac9b182cb0325028e48b809b9a1e2a74127401b80360d1c04cc23b1a1d006e00d83471a1e12949808036803705ec5ce83471a1e2ab40bf8b3d0112068c08580ab0036337c2bb87a31a26449c01b402781fa009a047c7b30087010c677808f1a19010e68681591a1a00bc0088043037d023e3d68d57237206fa044cd090112352c00987b11a9902263d98d08810f15d429793010e4a284405384b880f7043c5444075924615542ad854f266a008403a8773055101d699a8655031e19ec28e867f068e165c0518621068a04f428681810d3e44aa031c77105d901766038b7102122c1a027c17f009e2d6a02ac10b17a900466178d6100aa1af402a92f90e4a46e49eb836904c2004202ac05500ba1ec4074405d8f66015603a8d610b06017461784470a6615a4043807b004a4be4392914307521aac162831f25d601541f68a811d7a202448e847300c61ebc47e836280f701d4043805d185e14cc6b0858300f5021e3d78a0080eb35842c1805d185e021c03a8179168a3464247840b00ba30bc29980e91ac209cc04b85b9228634ac18f8cc50a3216a203ac0750301021e29989fd00f71c940534075985e00946b0405d9ac230bc8dc8c2f1ac24be41528075097e017479385ff185e0c7c39292f9004a01ec194914327ae26cc163931c80f7102c18f807f0602143c1c2827704c641240c2833a80bb12fc03a840b054a35846178725058a1db497c802500ba1c0c286831f00f6143c1c2827704aa0e1403f86790c0649fc74e93f314ba097a03dd163117e15ba038c255200e093484b405d985e358402e802525f21c942d686ab058a0fb4793831f0bc61c0c60c83ed00fe01c41db81bb1e8501c675881bb046901761468d6080ab470c3aa862507da1e3a028cbd7040e4d5a026c75d0ec61cf41d3404b811a5092024c5650f0e1b0201fc4bb062a192432589e30902159201ac03503963b9a01ac21504423b2a015c59b041e)) (q (ReplayFast.packedGroup 6 0x1194061832d03c5030e017877f0ef61e0c3c5837b0e7201b41878b73034e02bc14f826d00120bb43a280110d6e019c46d885f10c62184059861f1072241c11484db03ca079c3cf89c501e644142e486a123e21852036cb7300121e2c0598229009a2dcc00480310f1601b405182bf0f4e0b640bc8bc681470024018878b005e34dc691877b04d501b6036878b06f60bb416f816b00220c645b981a7015e0a7c01880a1005e028c15f8d370f02030c38d83a702a204c41c2900a818703ac1d040a3834e0b7c7f88ff701460e12057c0090f1602bc05dc27716e502be036878b06f61ce4059822909860b7c004803101420bb400880af011a0e2c0548113235241347c3881910361c9c0c09307017e1ffc07389770036464c5b98515208e0f7c05d40af8f1602cc114800902f2078c28c885d16e501b60598229001200c43c5802f0efe34dc5b982bf05b22f1c0bc804d89da078a018c7b300120044176806d0036138c3a7822903be159c018808d02f2078c02692cd090a314c5b9404d80da006c00882ed0e9e077c00480af0956013485f8b7313061192018c2ed09c608a4289806d003600443a781df0c5a14cc3c5931309e6121423292cd006223fa026c62d0a6625dc43983d1009a0cb4230406d80da125c004406d80da078c080806d03c6030c0bc808c818708a45b991af1196200405dc78b001209d405491b2811b31dc046406d80da2dca059c4e305d901b603680b303be02ec2cc88c51116035c1768c8304522c04461861f0246146c06680c301de04ac26c80d50249035e1768c830452146c1ee846500fa135c1f980d58e12182c38140cd85da02cc0ef83dd00da02ec2cc88c519062c0409187cd025201f407780c38b021c7205dc2ed0ace320c11440b385da4ecc2b384e3045102be3d982f2814329043d389fc811b49a45d5408b89d63142038c32905ad01261f481c4807303ec1c040238ebe067a00fc0710035000614f80090cca007c34f80090cca02bc061801f0002035c221843d022200bc2c284a5046a008c2f18049011605bc05d800d0cdd008e00480af005e035c000801f088208d451684af003601a408880b300460b3414d8b4c80470d8c26f8023006d007e0048665041619d400080af018600bc2c285730666139406881971ee9000600480af0186199406b80390002082c04680a1003e19841428e3b005e163c229401f801202bc06b802f096a007a050c0090cca00e4105808d01ca00ba01cc0390012199434f82348073002405780c30072170419780a0818738e40688dcc8073178c00480c30142501432486ab13c6199401780f70aea30e48858725011600e4317934f02de02fa01cc02f13c60024057866501ae05ec0bf8591019a006c9828039081903362e7806905120d8a050c0af01ae1ba40e2802f096a006c87880a10b9d030e004869f0cc902be33280d71dba36ac6d68e97015e086c10480011d6a3b34326808d03fe030c122832e818710f408892df06290306258801a815f3b741118e96812b0b3c2734091842611f2038c52d1f91017e00882ed14b64f8c02dc7ad0f6633fa02bcedf1eb603147c3404f8aae07b2025c2351b7a080a018c0630d1d00a6296801a800f312c00d4003800644dc00d400387ba389c00184ad068e161401480e3113200c4025801b02fe15dc233800902f6001c0278613160e006c30686130a3e01a402b812f091a0f842618b9f19221cd408580c1234d015e40a8f231e0a089c3c08636809f006c0488b4919362ea403480a906fe36cc7538f11084a26fa003c0290012119c0bf804b0036226407184ad068e001c68e8091169234bc03483ad1e42240478c400782f60024025801b1132000c2568347000e013c9f1932501e9013e003817f0096006c01480e3095a0d1c3d0810d1b262d2a003c031000e000c3728922809700c4003800307a214b43a489228063119c2bb817f113200a40718003095a0d1c0bd804b0abe15843c893450de2370406185d903e6040a014c007000608f200fc17f0185001e2bb802902f605fc003801f095a000c1a38b75268a1bec8c4930701fe006c8b7822d01ea064c16383488053001c00f8003095a0a7c37a86750415001e00f84ad00061bec01884ad0052001c116817b02aa4af2003c4ad006200a4003858502f6055434192bc8053157c014403197c6007c1a390f1003612b40bf817b00fe03d200fc4ad1d362f8c00f85dd0c6a0bdc2fe846e8053315c235401f97c612b474d82f7003e023400184ad0b0a0c8411686f6803f02945f185dd095a3a6c001820b0b2618d407f8531243601fc2af8561069e05ec2568e9b16ea2f8c00185dd0c6a486c05e85d90ac2164c298800900360d1c35b816101860b3401481f3006212345dc804f19ee28bc6be4003895a000c36e81f700ae05cc1c4801f14b61dc44d4869f09f611a42b092bc803f007c02b84ad00061b740fb817307160e241b0918f003602941a38b7526b2175c159830d228211a42a685590abe15842c983510a62038c4c680dd0bb20b6c077800902061e845a480951751007e02b84ad00061b740fb817307123a6c2a6854f0aa24b0400f92bc80af15dc02b401f80061b7425684690a16486c0fb85d70c9a0e9c32693f1003e219c2de4057895a000c36e918f0b2614c403f80030dba12b42c984fb08d2) (ReplayFast.packedGroup 6 0x53401280111152221c2c1810b00aa346c2dc8d2d268234949a2801b138601a45ea89c50e9a2f42028c04b003a0d8c01280111152042c0318c99234e206c450806d00a216e4696406d802a1aca028c01d1a72160c68d80511a4a1e3c9a28709111e4d72031c7251871017e0698010804b0d8c0858abf0049015600e804b10162afc0ab8363021600968d38c98803b0044012801d00aa1eb442a8d0280ab00740088855009600440bf83630b1609fc2dc806317ba259a00ec04b004a017c008858b04fe2e6c0bf8363002a2a7c1c1831300da020440c8b0100f6006c00e87d7010e0152036c0110f5a340c1c38cf90aea005435e808719ea4d1400d932500e601fc8ea40638f5a364202fc0110b1609fc0bf836313ce16e45198bdd13350096008817f06c61dc49bb8155002a15d48bd857b00be0c3c1898a9f27520acc08d82b7004a4af202fc01102fe005400483631266012c8dc80558f5a042c0088cb11af2469c40c881b1602228402a8051003600745c7404b8022012c54e8b9b130a012c0088387177e2e9c3d9827f0a5e055c2c180150e4a1af442a92f1014e01fc5da83832752006c4c083c123a9015e25a801a80a311ec860404d895e006a017c057005e032c0688f32805f3a640638ea4802b01340288261053e12044f18051005e00440bd801480a30a7c028405b82fe0042026c29f005e0364105404b97921eb45d34043868e0042018c7d7002100be2ba8010805712a400d40278026004200cc069021604242ca8d20802b01bc0dc8389036900460088015004e284414f92f90b0603b40254015804e004400a88ab0ee20ebc2c18bd702ee4f8c0aa8b2f0e12177c32d866d0a924bfc0c48b910012025c976801b07a6188c9ab8765040e0b2c3768b17080e13dc3414015805e00c400c8d23001200546738d350e6a00ac01380110cfe018c05e894b003607bc47c402b91f20ebc041807c8033009c2c180190056498c4e0402b804e00540178ce70b0600440188ae113fa0b0446983af00322e946468009012e07fc47c838903d500660138011002a00bc2c18ae1006227f4160858707ae1aa40a780b503fe006407d81608033053c2c18ae10582161c1eb86a9001a006405b802b02c211c46b586ed040e2df2018c027002a00bc00885b917222b842c1804300da0b042c3804d00620f1a026c009002a01341d788f9004e16e45c88513013101360138011002a160c33f80630aa5010e0138015005e00442dc8b910086349c0048485235e2304894804d075e19fc03180bd1296006c35388f8809b105422d88f88087009c0088015005e160c5708a050582161c2dc8b910063234c1d783d70d52144c2b380090922461c04b88c31126022475d84710036023c1d6865b112d00be00a802f06a6016a00ac0270022296c2cd80bd002a11cc0218a3d15c21c7c018858305820c8c90d80828087005423980270022296c05e859b008616942d391c30bce1bc400480c90d6a037c865923f0479010e23980270022296c2cd85830f221a541d78009010612444fe85aa8063296c05e857f08990056013801114b6166c38480bd0b061e443b3876f0d2a0ebc00a805f00ea2e440048b21060a28f40458031003607d43d9856b09861ee401783930f5a360435180ad00fa13bc0e8833904d100c626b806b0a2a27141d6843b115222b43099129219e1ffc35383ef24ea36041e480a50a7100560048011004e00c40368a5b0b36160c3c88695075e1db43b78709002a182c241801b00ea0c140358ae317210056013801114b6160c3c8876d006201b4026801519ce1eac39a859b0d2a0ebc47c807d1a461aa402186f280fb10543519415015a2422021c30500da339c013876f0b361c2405e80110b561aa41eb84ab08e2006c07f93f100d6184c0218ae300fe2f7c5c8406d8f5627f2026c02715c20042018c0090022009c52d80751722281469a859b0b061e4434a83af0e1202f48d784d71182006c89481f51a4e105422d9286804f0044176804d03be1cfc19480270062045c18c817901fa05249368389265900c6017803100da009c046804d03be0044176874f00360ca415f839300121e2c0f18069030217c477b81731d4202b403e868f0e2d01f600882ed009a077c03685f10e9e006c00481e300d20ca405982bf00fa0d6c77c408d86a60d5c6804027809a077c00882ed00da1d3c00d82bf005e0e4c004878b004e0c1c0f1808d015227ac9d6406d809a077c004803101421e2c176802f002234dc3bf80af0146182c316862100362dcc13a806b190608a4571846500da0a7c77580b10e36165a036c00900220bb4051862d00362dcc035802f006234dc3bf860b009a077c0368c8304522b8c3478464814702bc036802f006234dc3c082ed009a077c39f80090f16004453f81e305fe006c05180690eba1d8c29480c301be36948ad8f1d1e321bb405d8ee081870bb40518b6f00da00c40508011094e106c8a0921b02d902be02681df05da0ca4176804d03be1cfc00888f500fe045c18c926d265a0c2415981790711028e176804d0652077a036c04d03be0bb4194878b001200c469182ed009a077c39f801111ea006c35388a310022dcc3c58191001101360368b73001200c43c582ed01461e9c059832d009a363a051cb73014600c469b806d015e0a7c17680110d1e))) (q (q (ReplayFast.packedGroup 6 0x2411a86571246110c130869f1b7a024c1a1802f002200541a3819f04c236f40cc802101162c743bf8071001d006e01a803d093e006c0fc86910a92160486b401b807a195c2c08155089e17a40188055003500f600a8090806b005c0008035088201ec0d0803d0dd20124060403d806a005c03d8011088600fc004800505120134252806902f605540bf80bf083e026201ac0170002005401e803500860d5c0028041042a004425286b116f2406a020c03d0086001400a8011094a1ac45bc905a807b0024144808e806b005c01a8009002205fc026806915e1005e2c0804102aa058401e813b008a08d40418017011650640268180808b01040aa85810d0200441a3804d094a00fc04684630061006e060801b007e011a020c0410416028411a40418cfa098449140318b02082c32b804f089e027c04b806c8027064c016400f81c20632006d3e30059000e00180110062004c2f08003002200ac004817b017e15dc02b8005009a1614028800f0d1a0184324864d013637ac006826f0081003e00180110056015c002800f00ee324a007c003002200ac004817b017e0134028800f008306e41c480aa80270044001817b00ae0014004802b00aa010402293e3138e06e431e8012808b092c05f804500c226bc7d040618f4610d2022c0bf0d761b343c084351f3d010600180110063015c01586b0801b1784006910c8027426c366909c801f160c9ad91aa801b05540a78388800700440188577000617842208e1f00de003c02291ab264e06f400284e3006d000e2bb806300c246ac004806300c24f142bb816102a64cd411c8031047a05ec044858512ba06e41c482010b5e02540068041017202ac05686bb000a000c37781b7027e004c36a40ad9ef23e540628f1481573c5c7bd80c51f2d026e5bc87bd192502562f2806d1c3e0d1c394819e80c700c4756823d0112018c05a809480c73ab4044857702aa4ea405a8062812b018c037800f091502260188922808f011c002408182ca18ac01740478d62033a018c01102fe00440408031231215c404a859c806302042f480471c3e02240188057013500c604485e9008e247c04091891c3e00c42c94089810246240c0814f012d020602385e9002215cc0558081015a02ba040c0110ae6022400883470bd2011c03680810b3a017a040c0090bd2011c03680b10e521cbc0088347000a016c04e80b5016e0204035806916261ed458a4081868e00140408ee4816f0d1c00286110c1e30dc3de8c0e816b0d1c15240b3813a02cc0348b1506aa2c1a059cef3066e3b52058c5e9008e01b47568010815f01b404440ad859e0b3476940ab8052149403640a7865231e2052c0030009028e37485ff057102862f1869a811b033c046409181220042047c043000902363798004805b0024008808d000a1ec4016408d802600b6008808d21c2023c65b808d005a000c00287a310aa33b2016c473005a2fe40338ce30142015c0028d8d051e4dbc0bd8b968143338c046852f011e32dc39f802d02f608145cb40999bbe377415480da80ef004c03b408f811602645cb82df190e004404c808f005a15dc1a380030012001c6708ce30156056a04cc027011f01dc047808b172d023e0088009000a1ec404690e1005a058c16f8383190e15dc09189d70f4633b4012807f19c233940478ce3005601a41d6872525f24bc404e80732752238c787408f8156170c8b693f6811b0044046808f19da33ac04c809b806e001204cc583005a05ec0018007172e338c0838008811f023c008400780ae001a046c08d0021025e2be93d0811b0234047c03700260012046c7a119d500b602d802c80ef1ec4002402d802201dc0168b3480ef1ec459a405380a601da002c005011705ec0084089805201342c9408788f6026a01fc015007d020e09981cc806b00d4000407b8c2e0002012c07b0049020614884a080ff246c1c3407d80ea166a03dc015046d01d600a8a5a80e700542bd406f87ba0efa036c3dd0789018e1ee83c080bf0f7431c401b8946006a02ac3f9003501461fd801a8097189400d40318a4e006a00ec0150c39001600280311796012c018801102fe0d8c00e8519000a0dac0bf83630b1609fc0cf87a706e61f5c8708d87025a11cc05581688097012c00280511869012e018800509c200c40028bcb006200442c5827f02fe0d8c033831d003a14642bb8005021617144058abf00a20dac2bc8d87268a012c00d40518f4e00c2025c10b22ba03bc0d681610296059a018c011000a2e9c0188d1b009605fc1b1810b0b1609fc2bb819f21c24d1423980551a49012e0188d1b000a34ec008817f0b1609fc00e8363174e3034033856d0036223c4e1819f00962a7c18b815f0f9a203440c88950c3e21ec4e285430efa10c2025c32900a2060a018c01102fe0d8c5d38005003a146426180310096006a02ac09b1931014617a8c78809705fc1b1810b0b1609fc0cf90e106e614bc239835f1a490076002804b003a34b2025c00519a6001400ec4e3033d0016004805b00960d8c0858055003a28042c1801100a21d9c2b1877119d22e6c0a692a9102e00141c38d2d004a346c9a08d25268a006c5ea830f00bd00962c180150772154c3eb921709ba166a002c01d0022005401286db0009009602887711736012c1b1801d19d24aa43b38d39102e) (ReplayFast.packedGroup 5 0xb149788073000e004c5d18cc318121f7c64a4013802625c45188992802700042ad812307da00743ad805323ae012a000c0090116003402d801f00460004033800d00b6007c009800b80160064054837f0bf500161818004804b099c002400180023012011c001173d00863d18004803f000459f401984fa0012009c0011921003e01b8004801b1ec4002400b8022001424c8473003d001e2c193a8800b0094005801102f605fc57a80070aee00145c48009078609dc5b8400b800200442bb8005000e0f2c0048025001614840858109188a26ac08380ef061e182c009814d131614fc68e873302e9002e0008025000e00442bb800502fe002459f800b169600845c1800c80170004008817f004a00240038577000a2cfc866889d0c3e1e845a48e9b00062e0c00980ef067e2d0c39491f8800f00442bb800502fe029400480070016008401193c50e12009400080ef168234540828018801700040038011014a05fc0128b41021615dc0028521001201a468a800b001e004c077812b101a187c19f80971a41002e0008011014a009469487a11a4e15dc00280091a2a1234003817f1682042c290806913ea27dc89d88171032187c4458b010256138c69084d5138a0a8c03280f1082e1064385800a800f00440bd80a5004a2e82000c08f000200448708036800b001c0024025804e0012011c07d0009008603a800480370cc41b64017a37200b200ad1270059003e0aa802c80030044026817f013a00440bd84a5017e00540088347000a000403b87a3182100060078011068e0014026800100060024213806b051e0a9474f8eb31dc23a54019803b010a310a00ac0250021003e000801527a600b40019395046611f42c48011256e08e44a680250b22062c1a3800502fe01342c285810012003c02f80b7055e00e49c4801705921cc4059870110e2199200bc0052712005c0348b07161a0a4430440179dca3c6c7948eaf09a613c2007c001000600549ca82330ce21624008823927a625342c8818b009a0d1c2c285810012147400b80a3001e00840c582af0072029c00d402183160b3c16482af00720f6c00dc0590101005e0008003002a4e5433885890316147400885911191005600880b5002216440268347000600540d9841d002e017c2ee82cd03161474169875e802f000c00a820b01de00441a3800502fe05ec252804d0012033c44d82cd08ee017414885cf073606ba00ac2cd05a600440128591068e005c00a85030045005e0088025068e445c0cf4015802216140008589059a0b4c33880250b2201341a3800f04f6067a007d1dd0571000600080431831000600d80170002)) (q (ReplayFast.packedGroup 2 0x94583400b8006003c00888550009001e0018007002e003a003c01102fe0012001c0110012001c00980690016000c0108c9c80270004003810b000600242bb80290042164c0158d29010e3272003c00302f600845d54003801e4c04001921d0a5e00242bb817b0b0a450c00a80d30e4a4be400d838d061e) (ReplayFast.packedGroup 1 0xd00b60004003876b00062544008817b001204dc57a814d000a003c870807f1686130c2b58079168200ac28a83ad00162cac85388191116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28270 : (runProg 6 (evenMask 217) (s28270,get4 s28270 0) p28270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R Z7535 u94 94),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R Z4574 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R Z5371 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2612 113),Z6336,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3637,(R Z7784 u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨Z1213,(R Z4804 u72 72),Z1213,Z1213⟩,⟨Z2056,Z5503,Z2056,Z2056⟩,⟨Z2775,Z6634,Z2775,Z2775⟩⟩,⟨⟨(R u90 Z501 90),Z3875,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1400,(R Z4937 u84 84),Z1400,Z1400⟩,⟨(R u107 Z2232 107),Z5745,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),(R Z6848 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u96 96),Z4232,(R (R u80 (R Z828 u72 72) 80) u96 96),(R (R u80 (R Z828 u72 72) 80) u96 96)⟩,⟨Z1610,Z5219,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5844,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3173 64),Z7095,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7597 u94 94),(R u65 Z29 65)⟩,⟨Z1110,Z4636,Z1110,Z1110⟩,⟨(R u109 Z1930 109),(R Z5391 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6410,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),Z3684,Z7843,(R Z272 u14 14)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z4849 u72 72) u96 96),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2075,(R Z5557 u87 87),Z2075,Z2075⟩,⟨(R u63 Z2805 63),Z6738,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4006 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,Z4963,Z1432,Z1432⟩,⟨(R u43 Z2251 43),(R Z5768 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2983,Z6869,Z2983,Z2983⟩⟩,⟨⟨(R u90 Z927 90),Z4328,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1646 u16 16),(R Z5270 u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2499 49),Z5974,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7167,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R Z7656 u94 94),(R u65 Z65 65)⟩,⟨Z1149,Z4702,Z1149,Z1149⟩,⟨Z1981,(R Z5428 u87 87),Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z6474,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3758,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1335 90),(R Z4870 u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2102,(R Z5664 u96 96),Z2102,Z2102⟩,⟨(R u64 Z2845 64),(R Z6797 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4036 u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,(R Z5014 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2308 45),Z5790,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3041 107),(R Z6940 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z992,(R (R Z4384 u87 87) u96 96),Z992,Z992⟩,⟨Z1779,Z5300,Z1779,Z1779⟩,⟨Z2522,(R Z6050 u70 70),Z2522,Z2522⟩,⟨(R u64 Z3281 64),Z7419,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7736 u94 94),(R u65 Z130 65)⟩,⟨Z1165,(R Z4778 u72 72),Z1165,Z1165⟩,⟨Z2026,Z5477,Z2026,Z2026⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1361,(R Z4891 u72 72),Z1361,Z1361⟩,⟨Z2203,(R Z5709 u96 96),Z2203,Z2203⟩,⟨Z2870,Z6822,Z2870,Z2870⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4106,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1572,Z5043,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z5817,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R Z6977 u70 70),Z3102,Z3102⟩⟩,⟨⟨Z1008,Z4528,Z1008,Z1008⟩,⟨Z1843,(R Z5324 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2554 113),Z6126,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,Z7474,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7541,(R u1 Z12 1)⟩,⟨Z1098,(R Z4582 u96 96),Z1098,Z1098⟩,⟨Z1885,(R (R Z5376 u84 84) u96 96),Z1885,Z1885⟩,⟨Z2626,Z6358,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z3653,(R Z7789 u94 94),(R u1 Z206 1)⟩,⟨Z1217,(R Z4809 u72 72),Z1217,Z1217⟩,⟨Z2060,(R (R Z5522 u87 87) u96 96),Z2060,Z2060⟩,⟨Z2779,Z6674,Z2779,Z2779⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1410,(R Z4943 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2237 107),(R Z5754 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z6852 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4244,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z5225 u87 87) u96 96),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5850,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3201,Z7115,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7601 u94 94),Z35⟩,⟨Z1114,Z4652,Z1114,Z1114⟩,⟨Z1955,(R Z5404 u84 84),Z1955,Z1955⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨Z308,Z3707,Z308,Z308⟩,⟨Z1254,(R Z4855 u72 72),Z1254,Z1254⟩,⟨Z2080,(R Z5574 u87 87),Z2080,Z2080⟩,⟨Z2819,Z6745,Z2819,Z2819⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4011 u72 72) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1443 90),Z4991,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2271 107),(R Z5772 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2988 90),Z6876,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z958,Z4336,Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5274 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z5990,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7229 u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z7661,(R u1 Z89 1)⟩,⟨Z1153,Z4724,Z1153,Z1153⟩,⟨(R Z1991 u70 70),Z5461,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2712 113),Z6486,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,Z3763,Z357,Z357⟩,⟨(R u90 Z1342 90),(R Z4874 u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5669 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2849 64),Z6801,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z615,Z4054,Z615,Z615⟩,⟨(R Z1513 u94 94),(R Z5018 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2313 109),Z5794,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3065 64),(R (R Z6950 u70 70) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z996,(R Z4414 u87 87),Z996,Z996⟩,⟨Z1784,Z5307,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6058 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3290 64),Z7430,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨Z159,Z3585,(R Z7769 u94 94),Z159⟩,⟨Z1172,(R (R Z4784 u72 72) u84 84),Z1172,Z1172⟩,⟨Z2043,Z5483,Z2043,Z2043⟩,⟨Z2759,(R Z6576 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z3820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z4896 u72 72),Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R Z5713 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z6826,Z2878,Z2878⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4116,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),Z5051,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2331 45),Z5821,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3115 45),(R Z6993 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1042,Z4540,Z1042,Z1042⟩,⟨Z1853,(R (R Z5336 u84 84) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6154,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z7570,(R u65 Z21 65)⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨Z1889,(R (R Z5380 u84 84) u96 96),Z1889,Z1889⟩,⟨Z2647,Z6372,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3671,Z7797,(R u65 Z237 65)⟩,⟨Z1221,(R (R Z4818 u72 72) u87 87),Z1221,Z1221⟩,⟨Z2064,(R (R Z5543 u87 87) u96 96),Z2064,Z2064⟩,⟨Z2783,Z6694,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z525 43),Z3888,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1418,(R Z4948 u84 84),Z1418,Z1418⟩,⟨Z2242,(R Z5758 u96 96),Z2242,Z2242⟩,⟨(R Z2968 u26 26),Z6857,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4256 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,(R Z5248 u96 96),Z1627,Z1627⟩,⟨(R u80 Z2479 80),Z5857,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7141 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z7643 u94 94),(R u1 Z40 1)⟩,⟨Z1128,Z4676,Z1128,Z1128⟩,⟨Z1964,(R Z5410 u84 84),Z1964,Z1964⟩,⟨(R Z2676 u84 84),Z6438,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z321,Z3716,Z321,Z321⟩,⟨(R Z1279 u26 26),(R (R Z4861 u72 72) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,(R Z5581 u87 87),Z2087,Z2087⟩,⟨(R (R Z2837 u87 87) u127 127),Z6779,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4022 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z4998,Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z5777 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2993,(R (R Z6892 u70 70) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z982,Z4344,Z982,Z982⟩,⟨Z1746,Z5283,Z1746,Z1746⟩,⟨(R u113 Z2512 113),Z6005,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7399,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,Z7668,(R u65 Z115 65)⟩,⟨Z1157,(R Z4745 u72 72),Z1157,Z1157⟩,⟨(R Z1995 u70 70),(R Z5467 u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2719 113),Z6514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z3774,Z365,Z365⟩,⟨(R u90 Z1349 90),(R Z4880 u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2174,Z5685,Z2174,Z2174⟩,⟨Z2853,Z6811,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4082 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),Z5025,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),Z5800,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3087,(R Z6964 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z1000,Z4484,Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z5315 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6074 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,(R Z7453 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,Z3602,(R Z7773 u94 94),Z164⟩,⟨Z1204,(R (R Z4790 u72 72) u84 84),Z1204,Z1204⟩,⟨Z2048,Z5490,Z2048,Z2048⟩,⟨Z2764,(R Z6586 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z463,Z3842,Z463,Z463⟩,⟨Z1389,(R Z4921 u84 84),Z1389,Z1389⟩,⟨(R u43 Z2223 43),Z5721,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),Z6833,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4214 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u63 Z1585 63),(R (R Z5198 u84 84) u96 96),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2356 109),Z5826,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3141 109),(R (R Z7004 u70 70) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1065,(R Z4556 u96 96),Z1065,Z1065⟩,⟨Z1862,(R (R Z5353 u84 84) u96 96),Z1862,Z1862⟩,⟨(R u49 Z2577 49),(R Z6198 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3380,Z7523,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7574,(R u65 Z25 65)⟩,⟨Z1106,Z4612,Z1106,Z1106⟩,⟨(R u45 Z1899 45),(R Z5385 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2651,Z6394,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),Z3679,Z7808,(R Z268 u14 14)⟩,⟨Z1225,(R (R Z4824 u72 72) u87 87),Z1225,Z1225⟩,⟨Z2068,(R (R Z5547 u87 87) u96 96),Z2068,Z2068⟩,⟨Z2787,(R Z6723 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R Z3990 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,Z4957,Z1422,Z1422⟩,⟨(R u43 Z2246 43),(R Z5763 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2975,Z6863,Z2975,Z2975⟩⟩,⟨⟨Z906,(R Z4294 u84 84),Z906,Z906⟩,⟨Z1636,Z5259,Z1636,Z1636⟩,⟨(R u49 Z2492 49),Z5864,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u63 Z3215 63) 64),Z7152,(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7652 u94 94),(R u1 Z44 1)⟩,⟨(R Z1144 u70 70),Z4694,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1969,(R Z5420 u87 87),Z1969,Z1969⟩,⟨(R Z2680 u84 84),(R Z6458 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3735,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1286 90),(R (R Z4865 u72 72) u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2098 u72 72),Z5655,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,Z6787,Z2841,Z2841⟩⟩,⟨⟨Z599,(R Z4031 u72 72),Z599,Z599⟩,⟨Z1474,Z5008,Z1474,Z1474⟩,⟨Z2294,(R Z5783 u96 96),Z2294,Z2294⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z6908 u70 70) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z986 u84 84),Z4356,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,Z5290,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3277 64),Z7406,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,Z7680,(R u65 Z125 65)⟩,⟨Z1161,(R Z4749 u72 72),Z1161,Z1161⟩,⟨(R Z2018 u47 47),(R Z5471 u96 96),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2731,(R Z6534 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),Z3799,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4886 u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2178,Z5702,Z2178,Z2178⟩,⟨Z2859,Z6815,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z660 109),Z4094,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5033,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),Z5809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R (R Z6973 u70 70) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z1004,(R Z4516 u96 96),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5319 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6094 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,(R Z7457 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3618,(R Z7778 u94 94),(R Z189 u72 72)⟩,⟨Z1209,(R (R Z4794 u72 72) u84 84),Z1209,Z1209⟩,⟨Z2052,Z5496,Z2052,Z2052⟩,⟨Z2771,(R Z6596 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u90 Z488 90),Z3854,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1393,Z4930,Z1393,Z1393⟩,⟨(R u107 Z2227 107),Z5739,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),Z6841,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4222,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1589,Z5214,Z1589,Z1589⟩,⟨(R u109 Z2360 109),Z5832,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z7012 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4564 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1875,(R (R Z5363 u84 84) u96 96),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6304,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3392,(R Z7531 u94 94),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z7536 u94 94),(R u1 Z4 1)⟩,⟨Z1095,(R Z4576 u96 96),Z1095,Z1095⟩,⟨Z1882,(R (R Z5373 u84 84) u96 96),Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3639,(R Z7785 u94 94),Z194⟩,⟨Z1214,(R Z4805 u72 72),Z1214,Z1214⟩,⟨Z2057,Z5504,Z2057,Z2057⟩,⟨Z2776,Z6638,Z2776,Z2776⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3880,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1403,(R Z4940 u84 84),Z1403,Z1403⟩,⟨(R u107 Z2233 107),Z5747,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R Z6849 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4236,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5220,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5845,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3174 64),(R Z7098 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7598 u94 94),(R u65 Z30 65)⟩,⟨Z1111,Z4640,Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z5393 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z6414 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z273 u14 14),Z3688,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z4850 u72 72),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2076,(R Z5563 u87 87),Z2076,Z2076⟩,⟨(R u63 Z2807 63),(R Z6739 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z565,(R Z4008 u72 72),Z565,Z565⟩,⟨Z1433,Z4964,Z1433,Z1433⟩,⟨(R u43 Z2252 43),(R Z5769 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨(R Z932 u84 84),(R Z4330 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5271 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R Z7206 u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R Z7657 u94 94),(R u65 Z69 65)⟩,⟨Z1150,Z4704,Z1150,Z1150⟩,⟨Z1983,(R Z5429 u87 87),Z1983,Z1983⟩,⟨(R u49 Z2699 49),Z6478,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3759,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1336 90),(R Z4871 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5666 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z6798,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z609 80),(R Z4038 u72 72),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1506,(R Z5015 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2310 45),Z5791,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R Z6941 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,(R Z4404 u87 87),Z993,Z993⟩,⟨Z1780,Z5301,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z6052 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3282 64),(R Z7425 u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨Z141,Z3577,(R Z7737 u94 94),Z141⟩,⟨Z1166,(R Z4780 u72 72),Z1166,Z1166⟩,⟨Z2029,Z5478,Z2029,Z2029⟩,⟨Z2755,Z6562,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R Z4892 u72 72),Z1362,Z1362⟩,⟨Z2204,(R Z5710 u96 96),Z2204,Z2204⟩,⟨Z2872,Z6823,Z2872,Z2872⟩⟩,⟨⟨Z724,Z4108,Z724,Z724⟩,⟨Z1575,Z5044,Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z5818,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),(R Z6978 u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1009,Z4532,Z1009,Z1009⟩,⟨Z1844,(R Z5325 u84 84),Z1844,Z1844⟩,⟨(R u113 Z2555 113),(R Z6134 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3353,(R Z7492 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,Z7542,(R u1 Z18 1)⟩,⟨Z1099,(R Z4584 u96 96),Z1099,Z1099⟩,⟨Z1886,(R (R Z5377 u84 84) u96 96),Z1886,Z1886⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z3654,(R Z7791 u94 94),(R u65 Z231 65)⟩,⟨Z1218,(R Z4810 u72 72),Z1218,Z1218⟩,⟨Z2061,(R (R Z5532 u87 87) u96 96),Z2061,Z2061⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨(R u43 Z519 43),Z3885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,(R Z4944 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2238 107),(R Z5755 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,(R Z6853 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4246,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z5232 u87 87),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨Z2435,Z5853,Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R Z7138 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7602 u94 94),(R u1 Z36 1)⟩,⟨Z1115,Z4656,Z1115,Z1115⟩,⟨Z1956,(R Z5406 u84 84),Z1956,Z1956⟩,⟨Z2668,Z6426,Z2668,Z2668⟩⟩,⟨⟨Z309,Z3708,Z309,Z309⟩,⟨(R Z1275 u26 26),(R Z4856 u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,(R Z5577 u87 87),Z2081,Z2081⟩,⟨(R Z2834 u127 127),(R Z6755 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4012 u72 72) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1449,(R Z4992 u96 96),Z1449,Z1449⟩,⟨(R u107 Z2272 107),(R Z5774 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2989,Z6879,Z2989,Z2989⟩⟩,⟨⟨Z959,Z4338,Z959,Z959⟩,⟨Z1731,(R Z5275 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z5994 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7233,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7664,(R u1 Z91 1)⟩,⟨Z1154,(R Z4736 u72 72),Z1154,Z1154⟩,⟨(R Z1992 u70 70),(R Z5464 u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2713 113),Z6494,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z3764,Z359,Z359⟩,⟨(R u90 Z1343 90),(R Z4876 u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5670 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,⟨(R Z1514 u94 94),(R Z5019 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z6959 u70 70),Z3067,Z3067⟩⟩,⟨⟨Z997,(R Z4416 u87 87),Z997,Z997⟩,⟨(R u43 Z1789 43),Z5308,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6062 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,Z7432,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3598,(R Z7770 u94 94),Z160⟩,⟨Z1173,(R (R (R Z4785 u72 72) u84 84) u87 87),Z1173,Z1173⟩,⟨Z2044,Z5484,Z2044,Z2044⟩,⟨Z2760,(R Z6578 u94 94),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R Z4898 u72 72),Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z5714 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,Z6827,Z2879,Z2879⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4194,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),Z5052,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2334 45),Z5823,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7001 u70 70) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1044,Z4544,Z1044,Z1044⟩,⟨Z1856,(R (R Z5337 u84 84) u87 87),Z1856,Z1856⟩,⟨Z2574,Z6158,Z2574,Z2574⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,Z7571,(R u65 Z22 65)⟩,⟨Z1103,Z4604,Z1103,Z1103⟩,⟨Z1890,(R Z5382 u84 84),Z1890,Z1890⟩,⟨Z2648,Z6374,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),Z3672,Z7798,(R u65 Z239 65)⟩,⟨Z1222,(R (R Z4821 u72 72) u87 87),Z1222,Z1222⟩,⟨Z2065,(R (R Z5544 u87 87) u96 96),Z2065,Z2065⟩,⟨Z2784,(R Z6718 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u43 Z531 43),(R Z3974 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,(R Z4949 u84 84),Z1419,Z1419⟩,⟨(R u43 Z2243 43),(R Z5759 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),Z6858,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,(R (R Z4274 u84 84) u96 96),Z883,Z883⟩,⟨(R u64 Z1629 64),Z5254,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2482 u128 128),Z5858,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3209 u94 94),(R Z7142 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7645,(R u1 Z41 1)⟩,⟨Z1134,Z4678,Z1134,Z1134⟩,⟨Z1965,(R Z5412 u84 84),Z1965,Z1965⟩,⟨(R Z2677 u84 84),Z6442,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z323,Z3719,Z323,Z323⟩,⟨(R u90 Z1281 90),(R (R Z4862 u72 72) u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2089,(R Z5582 u87 87),Z2089,Z2089⟩,⟨(R (R Z2838 u87 87) u127 127),Z6781,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4024 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1467,Z4999,Z1467,Z1467⟩,⟨(R u107 Z2276 107),(R Z5779 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R Z6893 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4350,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6006,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7402 u94 94),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z7673,(R u65 Z116 65)⟩,⟨Z1158,(R Z4746 u72 72),Z1158,Z1158⟩,⟨Z1996,(R Z5468 u96 96),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6518,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨(R u90 Z1353 90),(R Z4881 u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,Z5694,Z2175,Z2175⟩,⟨(R u64 Z2855 64),Z6812,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4084 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,Z5026,Z1521,Z1521⟩,⟨(R u109 Z2319 109),Z5803,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,(R Z6966 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z1001,Z4498,Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5316 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z6078 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3322,(R Z7454 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z166,Z3604,(R Z7774 u94 94),Z166⟩,⟨Z1205,(R (R Z4791 u72 72) u84 84),Z1205,Z1205⟩,⟨Z2049,Z5491,Z2049,Z2049⟩,⟨Z2768,(R Z6588 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z474,Z3845,Z474,Z474⟩,⟨Z1390,(R Z4923 u87 87),Z1390,Z1390⟩,⟨(R u43 Z2224 43),Z5723,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),Z6834,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4216 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1586,(R Z5199 u84 84),Z1586,Z1586⟩,⟨(R u109 Z2357 109),Z5828,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3150 109),(R (R Z7005 u70 70) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1067,(R Z4560 u96 96),Z1067,Z1067⟩,⟨Z1863,(R Z5355 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R Z6200 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,Z7525,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,Z7575,(R u65 Z26 65)⟩,⟨Z1107,Z4616,Z1107,Z1107⟩,⟨(R u109 Z1918 109),(R Z5386 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,Z6402,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u14 14),Z3680,Z7809,(R Z269 u14 14)⟩,⟨Z1226,(R (R Z4839 u72 72) u96 96),Z1226,Z1226⟩,⟨Z2069,(R (R Z5548 u87 87) u96 96),Z2069,Z2069⟩,⟨(R u63 Z2795 63),(R Z6725 u70 70),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3992 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,Z4959,Z1423,Z1423⟩,⟨(R u43 Z2247 43),(R Z5764 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2976 90),Z6864,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4298 u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1638 64),Z5264,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2494 49),Z5866,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7160,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7653 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4696,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1970,(R (R Z5421 u87 87) u96 96),Z1970,Z1970⟩,⟨Z2681,(R Z6460 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),Z3737,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1287 90),(R (R Z4866 u72 72) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2099 u72 72),Z5659,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u64 Z2842 64),Z6788,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4032 u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1475,Z5009,Z1475,Z1475⟩,⟨(R u45 Z2299 45),(R Z5784 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3028 107),(R Z6933 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4357,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,Z5295,Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z6042 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3278 64),Z7411,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z7682,(R u65 Z126 65)⟩,⟨Z1162,(R Z4769 u72 72),Z1162,Z1162⟩,⟨(R Z2020 u47 47),Z5474,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2734,Z6542,Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),Z3800,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4887 u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2197,Z5703,Z2197,Z2197⟩,⟨(R u64 Z2860 64),Z6819,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4096,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1541 u26 26),Z5034,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2323 109),Z5811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R Z6974 u70 70),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,Z4520,Z1005,Z1005⟩,⟨Z1833,(R Z5320 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R Z7458 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3620,(R Z7779 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1210,(R (R Z4795 u72 72) u84 84),Z1210,Z1210⟩,⟨Z2053,Z5499,Z2053,Z2053⟩,⟨Z2772,Z6620,Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3861,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1394,Z4933,Z1394,Z1394⟩,⟨(R u107 Z2228 107),Z5741,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),Z6842,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4224,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u63 Z1590 63),Z5215,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2361 109),Z5833,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3162 64),(R Z7013 u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4568 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,(R Z5364 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z6314 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3393,(R Z7532 u94 94),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7537 u94 94),(R u1 Z8 1)⟩,⟨Z1096,(R Z4578 u96 96),Z1096,Z1096⟩,⟨Z1883,(R (R Z5374 u84 84) u96 96),Z1883,Z1883⟩,⟨(R u113 Z2616 113),Z6354,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R Z7787 u94 94),(R u1 Z195 1)⟩,⟨Z1215,(R Z4806 u72 72),Z1215,Z1215⟩,⟨Z2058,Z5506,Z2058,Z2058⟩,⟨Z2777,Z6646,Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3881,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,(R Z4941 u84 84),Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z5750,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R Z6850 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z5223 u87 87),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5847,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3176,(R Z7109 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7599 u94 94),(R u65 Z32 65)⟩,⟨Z1112,Z4644,Z1112,Z1112⟩,⟨Z1939,(R Z5394 u84 84),Z1939,Z1939⟩,⟨Z2662,(R Z6416 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R Z4853 u72 72),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2077,(R Z5569 u87 87),Z2077,Z2077⟩,⟨Z2810,Z6740,Z2810,Z2810⟩⟩,⟨⟨Z573,(R (R Z4009 u72 72) u96 96),Z573,Z573⟩,⟨(R Z1435 u26 26),(R (R Z4969 u87 87) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2269 107),(R Z5770 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2985 90),Z6871,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z936,(R Z4332 u96 96),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5272 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z5982,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7215,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R Z7658 u94 94),(R u65 Z70 65)⟩,⟨Z1151,Z4712,Z1151,Z1151⟩,⟨Z1986,(R Z5444 u96 96),Z1986,Z1986⟩,⟨(R u49 Z2700 49),Z6480,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u90 Z1337 90),(R Z4872 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5667 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z6799,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z610 80),(R Z4040 u72 72),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1507,(R Z5016 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z5792,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R Z6942 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z994,(R Z4408 u87 87),Z994,Z994⟩,⟨Z1781,Z5303,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z6054 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3283 64),Z7428,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z156,Z3578,Z7741,Z156⟩,⟨Z1167,(R Z4781 u72 72),Z1167,Z1167⟩,⟨Z2032,Z5479,Z2032,Z2032⟩,⟨Z2756,(R Z6570 u94 94),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z420 1),Z3816,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1365,(R Z4894 u72 72),Z1365,Z1365⟩,⟨Z2205,(R Z5711 u96 96),Z2205,Z2205⟩,⟨Z2873,Z6824,Z2873,Z2873⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4110,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),Z5047,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2328 109),Z5819,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R Z6980 u70 70),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1010,Z4536,Z1010,Z1010⟩,⟨Z1849,(R (R (R Z5330 u84 84) u87 87) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6140,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7552,(R u65 Z19 65)⟩,⟨Z1100,Z4592,Z1100,Z1100⟩,⟨Z1887,(R (R Z5378 u84 84) u96 96),Z1887,Z1887⟩,⟨Z2642,(R Z6366 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R Z7792 u94 94),(R u65 Z232 65)⟩,⟨Z1219,(R Z4811 u72 72),Z1219,Z1219⟩,⟨Z2062,(R Z5537 u87 87),Z2062,Z2062⟩,⟨Z2781,Z6682,Z2781,Z2781⟩⟩,⟨⟨(R u43 Z521 43),Z3886,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1412,(R Z4946 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R Z5756 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R Z6854 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4248,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5233 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),Z5854,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7139 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7603 u94 94),(R u1 Z38 1)⟩,⟨Z1122,Z4664,Z1122,Z1122⟩,⟨Z1959,(R Z5408 u84 84),Z1959,Z1959⟩,⟨Z2671,Z6430,Z2671,Z2671⟩⟩,⟨⟨Z310,Z3712,Z310,Z310⟩,⟨(R Z1276 u26 26),(R (R Z4859 u72 72) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R Z5578 u87 87),Z2083,Z2083⟩,⟨(R (R Z2835 u87 87) u127 127),Z6758,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4018 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1455 90),Z4993,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2273 107),(R Z5775 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2990 90),(R Z6888 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z960,Z4340,Z960,Z960⟩,⟨Z1742,Z5281,Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z5996 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7257 u94 94),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,Z7665,(R u1 Z100 1)⟩,⟨Z1155,(R Z4740 u72 72),Z1155,Z1155⟩,⟨(R Z1993 u70 70),(R Z5465 u96 96),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2714 113),(R Z6498 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨(R u90 Z1347 90),(R Z4878 u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2155,Z5672,Z2155,Z2155⟩,⟨(R u64 Z2851 64),(R Z6809 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4076,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),Z5023,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),Z5798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3070 64),(R (R Z6962 u70 70) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z998,(R Z4476 u96 96),Z998,Z998⟩,⟨(R u43 Z1792 43),Z5310,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R Z7444 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3599,(R Z7771 u94 94),Z161⟩,⟨Z1201,(R (R Z4788 u72 72) u84 84),Z1201,Z1201⟩,⟨Z2046,Z5485,Z2046,Z2046⟩,⟨Z2762,(R Z6580 u94 94),Z2762,Z2762⟩⟩,⟨⟨Z455,Z3825,Z455,Z455⟩,⟨Z1387,(R Z4899 u72 72),Z1387,Z1387⟩,⟨(R u43 Z2216 43),(R Z5715 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R Z6830 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R Z750 u47 47),Z4196,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1583,Z5054,Z1583,Z1583⟩,⟨(R u45 Z2335 45),Z5824,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z7002 u70 70) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1063,Z4548,Z1063,Z1063⟩,⟨Z1858,(R (R Z5338 u84 84) u87 87),Z1858,Z1858⟩,⟨Z2575,Z6160,Z2575,Z2575⟩,⟨Z3376,(R Z7513 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7572,(R u65 Z23 65)⟩,⟨Z1104,Z4606,Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z5383 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2649,Z6378,Z2649,Z2649⟩⟩,⟨⟨(R Z244 u70 70),Z3674,Z7803,(R Z244 u70 70)⟩,⟨Z1223,(R (R Z4822 u72 72) u87 87),Z1223,Z1223⟩,⟨Z2066,(R (R Z5545 u87 87) u96 96),Z2066,Z2066⟩,⟨Z2785,(R Z6719 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z542 107),(R Z3982 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,(R Z4950 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2244 43),(R Z5761 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u26 26),Z6859,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4276 u84 84) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1630,Z5256,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z5860,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7148,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7646,(R u1 Z42 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4680,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1966,(R Z5413 u84 84),Z1966,Z1966⟩,⟨(R Z2678 u84 84),Z6450,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z341,Z3724,Z341,Z341⟩,⟨(R u90 Z1283 90),(R (R Z4863 u72 72) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2092,(R Z5584 u87 87),Z2092,Z2092⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6784 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4026 u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1468,(R Z5002 u96 96),Z1468,Z1468⟩,⟨(R u107 Z2277 107),(R Z5780 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6904 u70 70),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4352,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,Z5288,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3275 64),Z7403,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z7678,(R u65 Z117 65)⟩,⟨Z1159,(R Z4747 u72 72),Z1159,Z1159⟩,⟨Z2006,(R Z5469 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z6522,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4884 u72 72),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2176,Z5698,Z2176,Z2176⟩,⟨(R u64 Z2857 64),Z6813,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4090,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,Z5027,Z1523,Z1523⟩,⟨(R u109 Z2320 109),Z5807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,(R Z6967 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z1002,Z4500,Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R (R Z5317 u84 84) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z6082 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3324,(R Z7455 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z167,Z3613,(R Z7776 u94 94),Z167⟩,⟨Z1206,(R (R Z4792 u72 72) u84 84),Z1206,Z1206⟩,⟨Z2050,Z5492,Z2050,Z2050⟩,⟨Z2769,(R Z6590 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3847,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1391,(R Z4927 u96 96),Z1391,Z1391⟩,⟨(R (R u43 Z2225 43) u47 47),Z5728,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2889,(R Z6839 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z764,Z4218,Z764,Z764⟩,⟨(R u63 Z1587 63),(R Z5212 u96 96),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2358 109),Z5829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3151 109),(R (R Z7006 u70 70) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1076,(R Z4561 u96 96),Z1076,Z1076⟩,⟨Z1866,(R Z5359 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6298,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3384,Z7526,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7576,(R u65 Z27 65)⟩,⟨Z1108,Z4622,Z1108,Z1108⟩,⟨(R u109 Z1924 109),(R Z5387 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,Z6404,Z2653,Z2653⟩⟩,⟨⟨Z270,Z3682,Z7812,Z270⟩,⟨Z1227,(R Z4843 u72 72),Z1227,Z1227⟩,⟨Z2072,(R (R Z5549 u87 87) u96 96),Z2072,Z2072⟩,⟨(R u63 Z2796 63),Z6735,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z3996 u72 72) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,Z4961,Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R Z5765 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2978,Z6865,Z2978,Z2978⟩⟩,⟨⟨(R Z908 u26 26),(R Z4314 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1640 64),(R Z5268 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2495 49),Z5869,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7163,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R Z7654 u94 94),(R u65 Z63 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4698,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1972,(R Z5426 u87 87),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6464,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3738,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1293,(R Z4868 u72 72),Z1293,Z1293⟩,⟨(R Z2100 u72 72),Z5661,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2843,Z6794,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z603 80),(R Z4034 u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1477,(R Z5012 u96 96),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z5786 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3033 107),(R Z6934 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z990,Z4359,Z990,Z990⟩,⟨Z1774,Z5296,Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R Z6044 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3279 64),(R Z7414 u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z7734 u94 94),(R u65 Z127 65)⟩,⟨Z1163,(R Z4773 u72 72),Z1163,Z1163⟩,⟨(R Z2021 u47 47),Z5475,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2749,Z6550,Z2749,Z2749⟩⟩,⟨⟨(R Z378 u16 16),Z3810,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4889 u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2201,Z5705,Z2201,Z2201⟩,⟨Z2867,(R Z6820 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z664 109),Z4100,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5039,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),Z5812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R Z6975 u70 70),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1006,Z4524,Z1006,Z1006⟩,⟨Z1837,(R Z5322 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6122,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R Z7459 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3633,(R Z7782 u94 94),(R Z191 u84 84)⟩,⟨Z1211,(R (R Z4797 u72 72) u84 84),Z1211,Z1211⟩,⟨Z2054,Z5500,Z2054,Z2054⟩,⟨Z2773,Z6630,Z2773,Z2773⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3866,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1395,Z4934,Z1395,Z1395⟩,⟨(R u107 Z2229 107),Z5743,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z810 80),Z4228,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u63 Z1591 63),Z5216,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5835,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3169 64),(R Z7073 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4570 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1877,(R Z5367 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6316 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3394,(R Z7533 u94 94),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7540,(R u1 Z9 1)⟩,⟨Z1097,(R Z4580 u96 96),Z1097,Z1097⟩,⟨Z1884,(R (R Z5375 u84 84) u96 96),Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z6356,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,(R Z7788 u94 94),(R u1 Z200 1)⟩,⟨Z1216,(R Z4808 u72 72),Z1216,Z1216⟩,⟨Z2059,(R Z5521 u87 87),Z2059,Z2059⟩,⟨Z2778,Z6658,Z2778,Z2778⟩⟩,⟨⟨(R u90 Z505 90),Z3883,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1409,(R (R Z4942 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u107 Z2235 107),(R Z5753 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R Z6851 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4240,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5224 u87 87),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5848,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,Z7110,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7600 u94 94),(R u65 Z34 65)⟩,⟨Z1113,Z4650,Z1113,Z1113⟩,⟨Z1943,(R Z5395 u84 84),Z1943,Z1943⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨Z302,Z3694,Z302,Z302⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4854 u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2078,(R Z5570 u87 87),Z2078,Z2078⟩,⟨Z2816,Z6742,Z2816,Z2816⟩⟩,⟨⟨Z579,(R (R Z4010 u72 72) u96 96),Z579,Z579⟩,⟨(R u90 Z1442 90),(R Z4972 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2270 107),(R Z5771 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2987 90),Z6872,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z941,Z4334,Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5273 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z5986,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z7218 u94 94),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7660,(R u65 Z71 65)⟩,⟨Z1152,Z4716,Z1152,Z1152⟩,⟨Z1990,Z5460,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6484,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u90 Z1341 90),(R Z4873 u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5668 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2848 64),Z6800,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z611,(R Z4044 u72 72),Z611,Z611⟩,⟨Z1510,(R Z5017 u96 96),Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),Z5793,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3063 64),(R Z6944 u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z995,(R Z4412 u87 87),Z995,Z995⟩,⟨Z1782,Z5305,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6056 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3284 64),Z7429,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z158,Z3582,Z7742,Z158⟩,⟨Z1168,(R Z4782 u72 72),Z1168,Z1168⟩,⟨Z2038,Z5482,Z2038,Z2038⟩,⟨Z2757,(R Z6574 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z423 1),Z3817,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z4895 u72 72),Z1371,Z1371⟩,⟨Z2206,(R Z5712 u96 96),Z2206,Z2206⟩,⟨Z2876,Z6825,Z2876,Z2876⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4112,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),Z5049,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2330 45),Z5820,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R (R Z6992 u70 70) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1014,Z4538,Z1014,Z1014⟩,⟨Z1850,(R (R Z5335 u84 84) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R Z7503 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7569 u94 94),(R u65 Z20 65)⟩,⟨Z1101,Z4594,Z1101,Z1101⟩,⟨Z1888,(R (R Z5379 u84 84) u96 96),Z1888,Z1888⟩,⟨Z2645,(R Z6368 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R Z7794 u94 94),(R u65 Z233 65)⟩,⟨Z1220,(R (R (R Z4816 u72 72) u87 87) u96 96),Z1220,Z1220⟩,⟨Z2063,(R (R Z5542 u87 87) u96 96),Z2063,Z2063⟩,⟨Z2782,Z6690,Z2782,Z2782⟩⟩,⟨⟨(R u43 Z522 43),Z3887,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,(R Z4947 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R Z5757 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,Z6856,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4254 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,Z5247,Z1626,Z1626⟩,⟨(R u80 Z2476 80),Z5855,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7140 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,Z7612,(R u1 Z39 1)⟩,⟨Z1125,Z4668,Z1125,Z1125⟩,⟨Z1962,(R Z5409 u84 84),Z1962,Z1962⟩,⟨Z2675,Z6434,Z2675,Z2675⟩⟩,⟨⟨Z320,Z3715,Z320,Z320⟩,⟨(R Z1278 u26 26),(R (R Z4860 u72 72) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,(R Z5579 u87 87),Z2086,Z2086⟩,⟨(R Z2836 u87 87),Z6759,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z589,(R Z4020 u72 72),Z589,Z589⟩,⟨(R (R Z1464 u84 84) u96 96),Z4994,(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u107 Z2274 107),(R Z5776 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2991 90),(R Z6889 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z962,Z4342,Z962,Z962⟩,⟨Z1745,Z5282,Z1745,Z1745⟩,⟨(R u113 Z2511 113),Z6002,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z7261 u94 94),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,Z7667,(R u1 Z102 1)⟩,⟨Z1156,(R (R Z4741 u72 72) u96 96),Z1156,Z1156⟩,⟨(R Z1994 u70 70),(R Z5466 u96 96),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2718 113),Z6506,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,Z3773,Z363,Z363⟩,⟨(R u90 Z1348 90),(R Z4879 u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2172,Z5678,Z2172,Z2172⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4080,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),Z5024,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),Z5799,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,(R Z6963 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z999,Z4480,Z999,Z999⟩,⟨(R u43 Z1793 43),(R (R Z5313 u84 84) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,Z7447,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3601,(R Z7772 u94 94),Z162⟩,⟨Z1203,(R (R (R Z4789 u72 72) u84 84) u96 96),Z1203,Z1203⟩,⟨Z2047,Z5486,Z2047,Z2047⟩,⟨Z2763,(R Z6582 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1388,(R Z4901 u72 72),Z1388,Z1388⟩,⟨(R u43 Z2222 43),Z5720,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,Z6832,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z752 80),Z4212,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1584,(R Z5193 u84 84),Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z5825,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3139 109),(R (R Z7003 u70 70) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1064,(R Z4554 u96 96),Z1064,Z1064⟩,⟨Z1859,(R Z5352 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6182,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R Z7522 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7573,(R u65 Z24 65)⟩,⟨Z1105,Z4608,Z1105,Z1105⟩,⟨(R u45 Z1898 45),(R Z5384 u84 84),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2650,Z6386,Z2650,Z2650⟩⟩,⟨⟨Z263,Z3675,Z7805,Z263⟩,⟨Z1224,(R (R Z4823 u72 72) u87 87),Z1224,Z1224⟩,⟨Z2067,(R (R Z5546 u87 87) u96 96),Z2067,Z2067⟩,⟨Z2786,(R (R Z6722 u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z548 107),(R Z3984 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,(R Z4956 u96 96),Z1421,Z1421⟩,⟨(R u43 Z2245 43),(R Z5762 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,Z6860,Z2973,Z2973⟩⟩,⟨⟨(R Z905 u26 26),(R Z4288 u84 84),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1634 64),(R Z5258 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2491 49),Z5863,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u63 Z3213 63) 64),Z7149,(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7647,(R u1 Z43 1)⟩,⟨(R Z1143 u94 94),Z4684,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1967,(R Z5415 u84 84),Z1967,Z1967⟩,⟨(R Z2679 u84 84),Z6454,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z344,Z3733,Z344,Z344⟩,⟨(R u90 Z1284 90),(R (R Z4864 u72 72) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2097 u72 72),(R Z5653 u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,Z6785,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z597 80),(R Z4028 u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1471,Z5003,Z1471,Z1471⟩,⟨(R u107 Z2278 107),(R Z5781 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),(R Z6905 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4354,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,Z5289,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6014,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3276 64),Z7405,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,Z7679,(R u65 Z118 65)⟩,⟨Z1160,(R Z4748 u72 72),Z1160,Z1160⟩,⟨(R Z2017 u47 47),(R Z5470 u96 96),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2726 113),Z6526,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,Z3795,Z372,Z372⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4885 u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2177,Z5700,Z2177,Z2177⟩,⟨(R u64 Z2858 64),Z6814,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4092,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1534,Z5032,Z1534,Z1534⟩,⟨(R u109 Z2321 109),Z5808,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,(R Z6969 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z1003,(R Z4514 u96 96),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z5318 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6086 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R Z7456 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3614,(R Z7777 u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨Z1207,(R (R Z4793 u72 72) u84 84),Z1207,Z1207⟩,⟨Z2051,Z5494,Z2051,Z2051⟩,⟨Z2770,(R Z6594 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3848,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1392,Z4928,Z1392,Z1392⟩,⟨(R u107 Z2226 107),Z5730,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),Z6840,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,Z4220,Z776,Z776⟩,⟨(R u63 Z1588 63),Z5213,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5830,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3153 u127 127),(R (R Z7007 u70 70) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1077,(R Z4563 u96 96),Z1077,Z1077⟩,⟨Z1867,(R Z5360 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6302,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,Z7529,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7588 u94 94),(R u65 Z28 65)⟩,⟨Z1109,Z4632,Z1109,Z1109⟩,⟨(R u109 Z1925 109),(R Z5388 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,Z6406,Z2654,Z2654⟩⟩,⟨⟨(R Z271 u14 14),Z3683,Z7819,(R Z271 u14 14)⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R Z4845 u72 72),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2074,(R Z5556 u87 87),Z2074,Z2074⟩,⟨Z2797,Z6736,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z557 107),(R Z4004 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,Z4962,Z1431,Z1431⟩,⟨(R u43 Z2250 43),(R Z5766 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2979 90),Z6866,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4316 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1643 64),(R Z5269 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2496 49),(R Z5954 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7164,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R Z7655 u94 94),(R u65 Z64 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4700,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1975,(R Z5427 u87 87),Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6466,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3756,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1306,(R Z4869 u72 72),Z1306,Z1306⟩,⟨(R Z2101 u72 72),(R Z5663 u96 96),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2844,Z6796,Z2844,Z2844⟩⟩,⟨⟨Z605,(R Z4035 u72 72),Z605,Z605⟩,⟨Z1503,(R Z5013 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2306 45),Z5789,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3035 107),(R (R Z6937 u70 70) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z991,(R Z4380 u87 87),Z991,Z991⟩,⟨Z1778,Z5299,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6046 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3280 64),Z7418,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R Z7735 u94 94),(R u65 Z128 65)⟩,⟨Z1164,(R (R Z4774 u72 72) u96 96),Z1164,Z1164⟩,⟨(R Z2022 u47 47),Z5476,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2750,Z6554,Z2750,Z2750⟩⟩,⟨⟨(R Z379 u16 16),Z3811,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R Z4890 u72 72),Z1360,Z1360⟩,⟨Z2202,(R Z5708 u96 96),Z2202,Z2202⟩,⟨Z2869,Z6821,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4104,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5040,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z5814,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R Z6976 u70 70),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1007,Z4526,Z1007,Z1007⟩,⟨Z1838,(R Z5323 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6124,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3635,(R Z7783 u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨Z1212,(R (R Z4803 u72 72) u96 96),Z1212,Z1212⟩,⟨Z2055,Z5501,Z2055,Z2055⟩,⟨Z2774,Z6632,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z498 78),Z3868,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1397,Z4935,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z5744,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),Z6846,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4230,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u63 Z1592 63),Z5218,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 Z2363 109),Z5843,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3171 64),(R Z7086 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1093,(R Z4572 u96 96),Z1093,Z1093⟩,⟨Z1878,(R Z5370 u84 84),Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z6334,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3395,(R Z7534 u94 94),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28270 ok28270)
