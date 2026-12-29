import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31774 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209223) (lf 8390121199556650) (lf 3589)) (node (lf 14105727525) (lf 12804409029672) (lf 14105727525) (lf 14105727525)) (node (lf 11406618186253316) (lf 17483249024054) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 16270021221) (lf 6696319497816076) (lf 16270021221) (lf 16270021221))) (node (node (lf 22720877189) (lf 221565) (lf 34422185020) (lf 22720877189)) (node (lf 62750385) (lf 6555171302161432) (lf 62750385) (lf 62750385)) (node (lf 6020685853485730830) (lf 17481623705672) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63299279) (lf 8315213211259918) (lf 63299279) (lf 63299279))) (node (node (lf 13380115) (lf 14182426123294) (lf 13380115) (lf 13380115)) (node (lf 8470687283) (lf 17475181277208) (lf 8470687283) (lf 8470687283)) (node (lf 108231) (lf 58564688) (lf 108231) (lf 108231)) (node (lf 33353331) (lf 31186800696) (lf 33353331) (lf 33353331))) (node (node (lf 41760403) (lf 26894702664) (lf 41760403) (lf 41760403)) (node (lf 97855) (lf 6768203829113896) (lf 97855) (lf 97855)) (node (lf 12391577405141072) (lf 27952979976) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 209815) (lf 7331840444631076) (lf 209815) (lf 209815)))) (node (node (node (lf 6836920372497540) (lf 218455) (lf 8316592164207664) (lf 6836920372497540)) (node (lf 31319216805) (lf 24465436726) (lf 31319216805) (lf 31319216805)) (node (lf 54365831) (lf 7895068232945722) (lf 54365831) (lf 54365831)) (node (lf 32407655081) (lf 8385581687526412) (lf 32407655081) (lf 32407655081))) (node (node (lf 37558923) (lf 24470429750) (lf 37558923) (lf 37558923)) (node (lf 16380781481102) (lf 11565304664088) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040392777) (lf 15420836846668) (lf 13040392777) (lf 13040392777)) (node (lf 15195230769) (lf 22860026916) (lf 15195230769) (lf 15195230769))) (node (node (lf 40184453) (lf 12806293058614) (lf 40184453) (lf 40184453)) (node (lf 8668024526163094) (lf 14592998140958) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 31765017) (lf 16385209064484) (lf 31765017) (lf 31765017)) (node (lf 128635) (lf 31193092176) (lf 128635) (lf 128635))) (node (node (lf 10069198377856014) (lf 30107549772) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25954184863) (lf 7261747114709032) (lf 25954184863) (lf 25954184863)) (node (lf 120549) (lf 6485625043702792) (lf 120549) (lf 120549)) (node (lf 211225) (lf 7330466323521574) (lf 211225) (lf 211225)))) (node (node (node (lf 51714693) (lf 209251) (lf 8316592432643122) (lf 51714693)) (node (lf 10492234942923786) (lf 16518482026560) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 29180138121) (lf 8952248670928954) (lf 29180138121) (lf 29180138121)) (node (lf 62772907) (lf 8175437526102028) (lf 62772907) (lf 62772907))) (node (node (lf 10611334667) (lf 32255058032) (lf 10611334667) (lf 10611334667)) (node (lf 32397157009) (lf 12802255254552) (lf 32397157009) (lf 32397157009)) (node (lf 16520780026000) (lf 8459670142369870) (lf 16520780026000) (lf 16520780026000)) (node (lf 34557254377) (lf 31718955046) (lf 34557254377) (lf 34557254377))) (node (node (lf 40185479) (lf 13219121627194) (lf 40185479) (lf 40185479)) (node (lf 50688695) (lf 8457464676646942) (lf 50688695) (lf 50688695)) (node (lf 6237280849675981850) (lf 34415140912) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 26128998774844) (lf 8174203796737060) (lf 26128998774844) (lf 26128998774844))) (node (node (lf 10280713976038404) (lf 55674488) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 98881) (lf 8952246255009832) (lf 98881) (lf 98881)) (node (lf 28627557) (lf 8316174478635016) (lf 28627557) (lf 28627557)) (node (lf 197927) (lf 6274935689863210) (lf 197927) (lf 197927)))) (node (node (node (lf 43855495) (lf 203659) (lf 34409577532) (lf 43855495)) (node (lf 28598821) (lf 28508233806) (lf 28598821) (lf 28598821)) (node (lf 14649955909) (lf 14182013508672) (lf 14649955909) (lf 14649955909)) (node (lf 122479) (lf 8319473550413836) (lf 122479) (lf 122479))) (node (node (lf 54345359) (lf 28496965656) (lf 54345359) (lf 54345359)) (node (lf 48588453) (lf 15413589088280) (lf 48588453) (lf 48588453)) (node (lf 45651) (lf 58529804) (lf 45651) (lf 45651)) (node (lf 30729779) (lf 46168112) (lf 30729779) (lf 30729779))) (node (node (lf 24870465161) (lf 17480968371258) (lf 24870465161) (lf 24870465161)) (node (lf 5660817894048293914) (lf 28495638558) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25475661) (lf 34420609107) (lf 25475661) (lf 25475661)) (node (lf 8989227831901374) (lf 8385997225615396) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 60649127) (lf 28494077976) (lf 60649127) (lf 60649127)) (node (lf 17618139967664) (lf 13218598649910) (lf 17618139967664) (lf 17618139967664)) (node (lf 64342693) (lf 22048425996) (lf 64342693) (lf 64342693)) (node (lf 205113) (lf 13079533877290) (lf 205113) (lf 205113))))) (node (node (node (node (lf 71301) (lf 212301) (lf 7331017421516848) (lf 71301)) (node (lf 14107828777) (lf 14178798574632) (lf 14107828777) (lf 14107828777)) (node (lf 15696547384002) (lf 16517133557814) (lf 15696547384002) (lf 15696547384002)) (node (lf 15194165801) (lf 8385169370662924) (lf 15194165801) (lf 15194165801))) (node (node (lf 22722978441) (lf 215423) (lf 17620154753092) (lf 22722978441)) (node (lf 62740135) (lf 14589775330328) (lf 62740135) (lf 62740135)) (node (lf 8389164252632262) (lf 14183087250504) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 13488094214158) (lf 34288291535) (lf 34288291535))) (node (node (lf 47001235) (lf 16514593382430) (lf 47001235) (lf 47001235)) (node (lf 5588619149531696150) (lf 7048440515153950) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126687) (lf 61980268) (lf 126687) (lf 126687)) (node (lf 64874167) (lf 51415100) (lf 64874167) (lf 64874167))) (node (node (lf 49100427) (lf 28506624067) (lf 49100427) (lf 49100427)) (node (lf 8740695583) (lf 7894103744345128) (lf 8740695583) (lf 8740695583)) (node (lf 34553051857) (lf 6203737748031496) (lf 34553051857) (lf 34553051857)) (node (lf 198921) (lf 8317827504185380) (lf 198921) (lf 198921)))) (node (node (node (lf 9703941) (lf 207763) (lf 8177091625394224) (lf 9703941)) (node (lf 24876765833) (lf 25002285114) (lf 24876765833) (lf 24876765833)) (node (lf 10890807817) (lf 28502956090) (lf 10890807817) (lf 10890807817)) (node (lf 16524007542952) (lf 6486037897437196) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 40705675) (lf 26221289530) (lf 40705675) (lf 40705675)) (node (lf 29655601) (lf 7049401782529048) (lf 29655601) (lf 29655601)) (node (lf 11829656495364168) (lf 55636044) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 12955629021876272) (lf 25544391716) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 55915157) (lf 13768365740086) (lf 55915157) (lf 55915157)) (node (lf 8739122729) (lf 6768202486936606) (lf 8739122729) (lf 8739122729)) (node (lf 59093705) (lf 15972892725286) (lf 59093705) (lf 59093705)) (node (lf 66975475) (lf 31736256616) (lf 66975475) (lf 66975475))) (node (node (lf 15281266963598) (lf 34134096972) (lf 15281266963598) (lf 15281266963598)) (node (lf 34276212383) (lf 28498237480) (lf 34276212383) (lf 34276212383)) (node (lf 120551) (lf 8174474916549640) (lf 120551) (lf 120551)) (node (lf 218393) (lf 12666679619622) (lf 218393) (lf 218393)))) (node (node (node (lf 69127) (lf 209257) (lf 15967641958456) (lf 69127)) (node (lf 12867109) (lf 14183093541960) (lf 12867109) (lf 12867109)) (node (lf 8177095005538440) (lf 14595422982208) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28628557) (lf 17616918835212) (lf 28628557) (lf 28628557))) (node (node (lf 38084235) (lf 51191928) (lf 38084235) (lf 38084235)) (node (lf 10774259678340642) (lf 7261195211407384) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 58963) (lf 32267890800) (lf 58963) (lf 58963)) (node (lf 34557254321) (lf 24740655146) (lf 34557254321) (lf 34557254321))) (node (node (lf 41758343) (lf 25007265850) (lf 41758343) (lf 41758343)) (node (lf 25952611993) (lf 7895064474849310) (lf 25952611993) (lf 25952611993)) (node (lf 128733) (lf 16385214307384) (lf 128733) (lf 128733)) (node (lf 13449173914926142) (lf 6485628801799204) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 85543) (lf 30115950688) (lf 85543) (lf 85543)) (node (lf 8740172337) (lf 7049680686969910) (lf 8740172337) (lf 8740172337)) (node (lf 30726757) (lf 16236078462984) (lf 30726757) (lf 30726757)) (node (lf 208167) (lf 6908254392180778) (lf 208167) (lf 208167)))) (node (node (node (lf 9808654857) (lf 215971) (lf 16381571008572) (lf 9808654857)) (node (lf 16009741) (lf 17482433756238) (lf 16009741) (lf 16009741)) (node (lf 14649952781) (lf 28504551488) (lf 14649952781) (lf 14649952781)) (node (lf 12886153900119142) (lf 17623898183692) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 28089589389) (lf 16518886776856) (lf 28089589389) (lf 28089589389)) (node (lf 64317093) (lf 14596217805848) (lf 64317093) (lf 64317093)) (node (lf 61011) (lf 55399466) (lf 61011) (lf 61011)) (node (lf 125557) (lf 31184703536) (lf 125557) (lf 125557))) (node (node (lf 14868143221908) (lf 14182435036224) (lf 14868143221908) (lf 14868143221908)) (node (lf 33738815147) (lf 8952244912832542) (lf 33738815147) (lf 33738815147)) (node (lf 115421) (lf 34423815796) (lf 115421) (lf 115421)) (node (lf 34557248193) (lf 8175440747327524) (lf 34557248193) (lf 34557248193))) (node (node (lf 6587436581) (lf 17475185998872) (lf 6587436581) (lf 6587436581)) (node (lf 34410426544) (lf 7895067696074806) (lf 34410426544) (lf 34410426544)) (node (lf 27577927) (lf 24732790796) (lf 27577927) (lf 27577927)) (node (lf 211265) (lf 16240641865770) (lf 211265) (lf 211265))))) (node (node (node (node (lf 71303) (lf 210255) (lf 13080339183664) (lf 71303)) (node (lf 24874667685) (lf 22586388520) (lf 24874667685) (lf 24874667685)) (node (lf 15696546595972) (lf 7261199774810170) (lf 15696546595972) (lf 15696546595972)) (node (lf 6489131342348980264) (lf 11426239368204) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 5921439234722948) (lf 51179555) (lf 17623379136592) (lf 5921439234722948)) (node (lf 50155151) (lf 6415121007530008) (lf 50155151) (lf 50155151)) (node (lf 8389164117101710) (lf 17483253742664) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 22855832596) (lf 123505) (lf 123505))) (node (node (lf 18969802318852) (lf 12529536101416) (lf 18969802318852) (lf 18969802318852)) (node (lf 33201943223) (lf 8455815409192990) (lf 33201943223) (lf 33201943223)) (node (lf 126615) (lf 131295) (lf 126615) (lf 126615)) (node (lf 17487962426550) (lf 62446652) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 29568346252) (lf 16519569137736) (lf 29568346252) (lf 29568346252)) (node (lf 17062196791) (lf 13216708067368) (lf 17062196791) (lf 17062196791)) (node (lf 17622443342032) (lf 8174062599686152) (lf 17622443342032) (lf 17622443342032)) (node (lf 203021) (lf 8390120394250276) (lf 203021) (lf 203021)))) (node (node (node (lf 18098693) (lf 217441) (lf 8319478382252080) (lf 18098693)) (node (lf 6486041818646664) (lf 16517676720186) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5912387942937561096) (lf 17479744657466) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 28628523) (lf 8315625259687948) (lf 28628523) (lf 28628523))) (node (node (lf 53302923) (lf 26894737480) (lf 53302923) (lf 53302923)) (node (lf 46486161) (lf 12527377345560) (lf 46486161) (lf 46486161)) (node (lf 32405562063) (lf 17484844941388) (lf 32405562063) (lf 32405562063)) (node (lf 34557255405) (lf 31718430756) (lf 34557255405) (lf 34557255405))) (node (node (lf 55913093) (lf 15417633194038) (lf 55913093) (lf 55913093)) (node (lf 16255315497) (lf 14593535013918) (lf 16255315497) (lf 16255315497)) (node (lf 47691) (lf 29975148586) (lf 47691) (lf 47691)) (node (lf 65918651) (lf 32811051116) (lf 65918651) (lf 65918651))) (node (node (lf 20003) (lf 16520374444110) (lf 20003) (lf 20003)) (node (lf 50165407) (lf 14596222000168) (lf 50165407) (lf 50165407)) (node (lf 124651) (lf 6908249828777992) (lf 124651) (lf 124651)) (node (lf 215327) (lf 13491315439654) (lf 215327) (lf 215327)))) (node (node (node (lf 10231303) (lf 209263) (lf 8317005554812984) (lf 10231303)) (node (lf 16012837) (lf 26881355848) (lf 16012837) (lf 16012837)) (node (lf 104011) (lf 8950600208781376) (lf 104011) (lf 104011)) (node (lf 29678157) (lf 15961736378380) (lf 29678157) (lf 29678157))) (node (node (lf 27821153927) (lf 12528862129176) (lf 27821153927) (lf 27821153927)) (node (lf 48064147) (lf 13214572118040) (lf 48064147) (lf 48064147)) (node (lf 124627) (lf 17484844953696) (lf 124627) (lf 124627)) (node (lf 32407659185) (lf 27961892906) (lf 32407659185) (lf 32407659185))) (node (node (lf 78361) (lf 28505371706) (lf 78361) (lf 78361)) (node (lf 48583321) (lf 28495616030) (lf 48583321) (lf 48583321)) (node (lf 108235) (lf 67151420) (lf 108235) (lf 108235)) (node (lf 34560931519) (lf 8315216164049956) (lf 34560931519) (lf 34560931519))) (node (node (lf 5299825683971458054) (lf 10878116183064) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 21998972991536) (lf 8457055581008950) (lf 21998972991536) (lf 21998972991536)) (node (lf 62247653) (lf 17620139024392) (lf 62247653) (lf 62247653)) (node (lf 197939) (lf 8385998030921770) (lf 197939) (lf 197939)))) (node (node (node (lf 4758337233296296964) (lf 199555) (lf 16383181627452) (lf 4758337233296296964)) (node (lf 46487207) (lf 34146951294) (lf 46487207) (lf 46487207)) (node (lf 5984586550283113484) (lf 8952249476235328) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34288819947) (lf 37255182) (lf 34288819947) (lf 34288819947))) (node (node (lf 28097979021) (lf 13424767036446) (lf 28097979021) (lf 28097979021)) (node (lf 64309909) (lf 16521168478232) (lf 64309909) (lf 64309909)) (node (lf 36375) (lf 55406648) (lf 36375) (lf 36375)) (node (lf 64349909) (lf 67199024) (lf 64349909) (lf 64349909))) (node (node (lf 79387) (lf 15418975371328) (lf 79387) (lf 79387)) (node (lf 17205419664538) (lf 6767928951204904) (lf 17205419664538) (lf 17205419664538)) (node (lf 65119) (lf 8313150821636104) (lf 65119) (lf 65119)) (node (lf 17695059853504) (lf 13491047004196) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 7663276583) (lf 13215383715870) (lf 7663276583) (lf 7663276583)) (node (lf 38467) (lf 15417615620150) (lf 38467) (lf 38467)) (node (lf 61198023) (lf 31175266316) (lf 61198023) (lf 61198023)) (node (lf 220481) (lf 8316591358901290) (lf 220481) (lf 220481))))) (node (node (node (node (lf 75403) (lf 218447) (lf 16241447172144) (lf 75403)) (node (lf 23800925833) (lf 13768360759350) (lf 23800925833) (lf 23800925833)) (node (lf 54366919) (lf 13219135520826) (lf 54366919) (lf 54366919)) (node (lf 32407670473) (lf 6485625580573708) (lf 32407670473) (lf 32407670473))) (node (node (lf 7048439728771718) (lf 26212376600) (lf 8601235755161704) (lf 7048439728771718)) (node (lf 16380783056038) (lf 11565293129752) (lf 16380783056038) (lf 16380783056038)) (node (lf 15187877453) (lf 16519549476936) (lf 15187877453) (lf 15187877453)) (node (lf 15195755089) (lf 67184660) (lf 15195755089) (lf 15195755089))) (node (node (lf 40184467) (lf 28505362472) (lf 40184467) (lf 40184467)) (node (lf 33201942195) (lf 6767927609027614) (lf 33201942195) (lf 33201942195)) (node (lf 31769177) (lf 15348108648484) (lf 31769177) (lf 31769177)) (node (lf 13237654830231608) (lf 31725246526) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 57747596) (lf 55613475) (lf 57747596) (lf 57747596)) (node (lf 50691771) (lf 8457466018824232) (lf 50691771) (lf 50691771)) (node (lf 54887) (lf 11425702497288) (lf 54887) (lf 54887)) (node (lf 198933) (lf 17624978221092) (lf 198933) (lf 198933)))) (node (node (node (lf 43324037) (lf 197987) (lf 8601228238968880) (lf 43324037)) (node (lf 8175442375036040) (lf 25807591488) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 28104298121) (lf 28502978618) (lf 28104298121) (lf 28104298121)) (node (lf 62248651) (lf 12250873095180) (lf 62248651) (lf 62248651))) (node (node (lf 38083211) (lf 55658128) (lf 38083211) (lf 38083211)) (node (lf 63267473) (lf 7260782894543896) (lf 63267473) (lf 63267473)) (node (lf 30253879953) (lf 15421670998094) (lf 30253879953) (lf 30253879953)) (node (lf 32409244337) (lf 23665860646) (lf 32409244337) (lf 32409244337))) (node (node (lf 8138259) (lf 26220228662) (lf 8138259) (lf 8138259)) (node (lf 16257413657) (lf 7050089782607902) (lf 16257413657) (lf 16257413657)) (node (lf 42523) (lf 28366108720) (lf 42523) (lf 42523)) (node (lf 26129806186588) (lf 6203878945082404) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 85667) (lf 30120445536) (lf 85667) (lf 85667)) (node (lf 66944695) (lf 28498260008) (lf 66944695) (lf 66944695)) (node (lf 124579) (lf 8597099701624840) (lf 124579) (lf 124579)) (node (lf 199973) (lf 8177090283216934) (lf 199973) (lf 199973)))) (node (node (node (lf 52236935) (lf 218023) (lf 8390123078604856) (lf 52236935)) (node (lf 28604971) (lf 30102569036) (lf 28604971) (lf 28604971)) (node (lf 61710027) (lf 16518473619520) (lf 61710027) (lf 61710027)) (node (lf 32274502884) (lf 34396469260) (lf 32274502884) (lf 32274502884))) (node (node (lf 41754251) (lf 13426107645976) (lf 41754251) (lf 41754251)) (node (lf 25146779283) (lf 7895063669542936) (lf 25146779283) (lf 25146779283)) (node (lf 7755433910044820) (lf 15348101308424) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8495820645179568) (lf 32793749546) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 9857679021583380) (lf 16517668308538) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8471737907) (lf 17475986561054) (lf 8471737907) (lf 8471737907)) (node (lf 104091) (lf 34418293822) (lf 104091) (lf 104091)) (node (lf 9024756340350174) (lf 6697147352768548) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 60641959) (lf 13214578409496) (lf 60641959) (lf 60641959)) (node (lf 34544647865) (lf 7261199237939254) (lf 34544647865) (lf 34544647865)) (node (lf 64346853) (lf 5780013988191244) (lf 64346853) (lf 64346853)) (node (lf 213303) (lf 12667216490538) (lf 213303) (lf 213303)))) (node (node (node (lf 22722974343) (lf 213919) (lf 34420609084) (lf 22722974343)) (node (lf 50160295) (lf 32250065008) (lf 50160295) (lf 50160295)) (node (lf 14919441935) (lf 28506626120) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 11289068849166) (lf 32409243343) (lf 32409243343))) (node (node (lf 7330463521249416) (lf 13426109218846) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 16792295131284) (lf 15413595389976) (lf 16792295131284) (lf 16792295131284)) (node (lf 114393) (lf 114236) (lf 114393) (lf 114393)) (node (lf 31780467) (lf 67200050) (lf 31780467) (lf 31780467))) (node (node (lf 81563) (lf 16518487007296) (lf 81563) (lf 81563)) (node (lf 17070651) (lf 14593000762408) (lf 17070651) (lf 17070651)) (node (lf 130783) (lf 22852686856) (lf 130783) (lf 130783)) (node (lf 203659) (lf 16377276037156) (lf 203659) (lf 203659))) (node (node (lf 14107824679) (lf 16513918623774) (lf 14107824679) (lf 14107824679)) (node (lf 100933) (lf 7895480012938294) (lf 100933) (lf 100933)) (node (lf 8671741968485542) (lf 5992632050796556) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 202053) (lf 8177090820087850) (lf 202053) (lf 202053)))))) (node (node (node (node (node (lf 5637) (lf 214345) (lf 17623906048042) (lf 5637)) (node (lf 7661177353) (lf 13216725893160) (lf 7661177353) (lf 7661177353)) (node (lf 11406618723124228) (lf 8459666921144374) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 16267921993) (lf 7329638200133644) (lf 16267921993) (lf 16267921993))) (node (node (lf 27015844485) (lf 210303) (lf 34423760956) (lf 27015844485)) (node (lf 62743183) (lf 6766277536267288) (lf 62743183) (lf 62743183)) (node (lf 32132931275) (lf 14596230388808) (lf 32132931275) (lf 32132931275)) (node (lf 34288293583) (lf 17615845613582) (lf 34288293583) (lf 34288293583))) (node (node (lf 39660179) (lf 28496968734) (lf 39660179) (lf 39660179)) (node (lf 7664854567) (lf 6415121812836382) (lf 7664854567) (lf 7664854567)) (node (lf 126675) (lf 60931688) (lf 126675) (lf 126675)) (node (lf 33353319) (lf 31723673656) (lf 33353319) (lf 33353319))) (node (node (lf 41760395) (lf 14183106911304) (lf 41760395) (lf 41760395)) (node (lf 8740697655) (lf 7049678807921704) (lf 8740697655) (lf 8740697655)) (node (lf 24202299619416) (lf 31174217736) (lf 24202299619416) (lf 24202299619416)) (node (lf 218023) (lf 8176265381054500) (lf 218023) (lf 218023)))) (node (node (node (lf 68101) (lf 210267) (lf 7331842055243824) (lf 68101)) (node (lf 24874666633) (lf 17479212530742) (lf 24874666633) (lf 24874666633)) (node (lf 102985) (lf 8458018190561338) (lf 102985) (lf 102985)) (node (lf 16524007557320) (lf 8596687921632268) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 40704651) (lf 26220240950) (lf 40704651) (lf 40704651)) (node (lf 90673) (lf 8948395816800280) (lf 90673) (lf 90673)) (node (lf 15187876425) (lf 16520352668748) (lf 15187876425) (lf 15187876425)) (node (lf 15195218481) (lf 23665336356) (lf 15195218481) (lf 15195218481))) (node (node (lf 78485) (lf 13425310200886) (lf 78485) (lf 78485)) (node (lf 8668436978551958) (lf 7893827524258846) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 59093717) (lf 34415134756) (lf 59093717) (lf 59093717)) (node (lf 65147) (lf 31729965136) (lf 65147) (lf 65147))) (node (node (lf 5155429569463331854) (lf 30115938380) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34276212407) (lf 14595416690728) (lf 34276212407) (lf 34276212407)) (node (lf 124645) (lf 11700580406280) (lf 124645) (lf 124645)) (node (lf 213273) (lf 8174891259944998) (lf 213273) (lf 213273)))) (node (node (node (lf 43330181) (lf 199017) (lf 8319478650687538) (lf 43330181)) (node (lf 49108619) (lf 25807614016) (lf 49108619) (lf 49108619)) (node (lf 31327621769) (lf 8953348182564922) (lf 31327621769) (lf 31327621769)) (node (lf 65918635) (lf 8316175015505932) (lf 65918635) (lf 65918635))) (node (node (lf 10611334663) (lf 32263446640) (lf 10611334663) (lf 10611334663)) (node (lf 16518490706064) (lf 8949632767390744) (lf 16518490706064) (lf 16518490706064)) (node (lf 16522794081424) (lf 16522794819680) (lf 16522794081424) (lf 16522794081424)) (node (lf 32408720081) (lf 67193894) (lf 32408720081) (lf 32408720081))) (node (node (lf 48050839) (lf 13426116558906) (lf 48050839) (lf 48050839)) (node (lf 48590505) (lf 8950045889560606) (lf 48590505) (lf 48590505)) (node (lf 114397) (lf 34418286640) (lf 114397) (lf 114397)) (node (lf 130687) (lf 8314941286140964) (lf 130687) (lf 130687))) (node (node (lf 44386949) (lf 34146977406) (lf 44386949) (lf 44386949)) (node (lf 8740698681) (lf 16515254509608) (lf 8740698681) (lf 8740698681)) (node (lf 30724709) (lf 13487288907784) (lf 30724709) (lf 30724709)) (node (lf 200999) (lf 6486041923969066) (lf 200999) (lf 200999)))) (node (node (node (lf 52252295) (lf 211321) (lf 14319978842172) (lf 52252295)) (node (lf 16015885) (lf 15420849438798) (lf 16015885) (lf 16015885)) (node (lf 14651005509) (lf 8951012525644864) (lf 14651005509) (lf 14651005509)) (node (lf 15195756111) (lf 17623361310732) (lf 15195756111) (lf 15195756111))) (node (node (lf 7258857692533894) (lf 28505354264) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 48588437) (lf 16513104910360) (lf 48588437) (lf 48588437)) (node (lf 61017) (lf 15347297571854) (lf 61017) (lf 61017)) (node (lf 64875251) (lf 25547537456) (lf 64875251) (lf 64875251))) (node (node (lf 24870464137) (lf 13769707917376) (lf 24870464137) (lf 24870464137)) (node (lf 5660817894048289818) (lf 17483242732574) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 49757) (lf 34420670056) (lf 49757) (lf 49757)) (node (lf 34560926433) (lf 17615851380772) (lf 34560926433) (lf 34560926433))) (node (node (lf 60640903) (lf 15413601681432) (lf 60640903) (lf 60640903)) (node (lf 34410429624) (lf 8950049110786102) (lf 34410429624) (lf 34410429624)) (node (lf 60132005) (lf 22316862476) (lf 60132005) (lf 60132005)) (node (lf 210235) (lf 13491852310570) (lf 210235) (lf 210235))))) (node (node (node (node (lf 75397) (lf 215373) (lf 8175442357940272) (lf 75397)) (node (lf 14105727497) (lf 28498272296) (lf 14105727497) (lf 14105727497)) (node (lf 14595424355460) (lf 17479207809078) (lf 14595424355460) (lf 14595424355460)) (node (lf 16267907625) (lf 17614234470412) (lf 16267907625) (lf 16267907625))) (node (node (lf 27017945737) (lf 217471) (lf 17623912863812) (lf 27017945737)) (node (lf 50157199) (lf 7892177451498520) (lf 50157199) (lf 50157199)) (node (lf 7825252091006094) (lf 15421669425224) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66969319) (lf 16236883769358) (lf 66969319) (lf 66969319))) (node (node (lf 47003283) (lf 16518888349726) (lf 47003283) (lf 47003283)) (node (lf 5588619561984085014) (lf 7259546749259806) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114327) (lf 62504558) (lf 114327) (lf 114327)) (node (lf 66973415) (lf 54566972) (lf 66973415) (lf 66973415))) (node (node (lf 40708749) (lf 28506687048) (lf 40708749) (lf 40708749)) (node (lf 17062723127) (lf 8457053701960744) (lf 17062723127) (lf 17062723127)) (node (lf 9022690991124688) (lf 6485212726839304) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 201993) (lf 17620146364452) (lf 201993) (lf 201993)))) (node (node (node (lf 18092549) (lf 211297) (lf 8317829114798128) (lf 18092549)) (node (lf 31321318057) (lf 14181214493754) (lf 31321318057) (lf 31321318057)) (node (lf 14112033289) (lf 15418152491066) (lf 14112033289) (lf 14112033289)) (node (lf 16524007018664) (lf 12113434140684) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 44899979) (lf 25807585315) (lf 44899979) (lf 44899979)) (node (lf 15183667753) (lf 12527365811224) (lf 15183667753) (lf 15183667753)) (node (lf 30253883081) (lf 34146942028) (lf 30253883081) (lf 30253883081)) (node (lf 12955629020815408) (lf 26349701156) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 76421) (lf 26220206134) (lf 76421) (lf 76421)) (node (lf 8739122713) (lf 7049677465744414) (lf 8739122713) (lf 8739122713)) (node (lf 59093657) (lf 16385209588774) (lf 59093657) (lf 59093657)) (node (lf 66975467) (lf 32004693096) (lf 66975467) (lf 66975467))) (node (node (lf 15281266961550) (lf 34142485580) (lf 15281266961550) (lf 15281266961550)) (node (lf 50165431) (lf 15415736571944) (lf 50165431) (lf 50165431)) (node (lf 124647) (lf 6486037360566280) (lf 124647) (lf 124647)) (node (lf 220441) (lf 7331016079339558) (lf 220441) (lf 220441)))) (node (node (node (lf 3936775) (lf 203119) (lf 16242520913976) (lf 3936775)) (node (lf 16015915) (lf 28506660936) (lf 16015915) (lf 16015915)) (node (lf 8177644761352328) (lf 7895069038252096) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195228749) (lf 13075507345420) (lf 15195228749) (lf 15195228749))) (node (node (lf 27821153931) (lf 34134106238) (lf 27821153931) (lf 27821153931)) (node (lf 10774259140674578) (lf 14594338750488) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 42515) (lf 17487014984816) (lf 42515) (lf 42515)) (node (lf 32408707761) (lf 44595242) (lf 32408707761) (lf 32408707761))) (node (node (lf 48053911) (lf 26221254714) (lf 48053911) (lf 48053911)) (node (lf 24878338713) (lf 8458014432464926) (lf 24878338713) (lf 24878338713)) (node (lf 113307) (lf 34418290744) (lf 113307) (lf 113307)) (node (lf 13449173378055230) (lf 11704338502692) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 10347921624810502) (lf 17484863044704) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 11263474171670576) (lf 12806270252086) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 28625477) (lf 16373517940744) (lf 28625477) (lf 28625477)) (node (lf 207147) (lf 7330466860392490) (lf 207147) (lf 207147)))) (node (node (node (lf 9291426234108932) (lf 217465) (lf 34411153468) (lf 9291426234108932)) (node (lf 28604965) (lf 30120419424) (lf 28604965) (lf 28604965)) (node (lf 5984586550283113540) (lf 17483251645504) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12885191691914318) (lf 17624971929612) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 28089589385) (lf 26212364312) (lf 28089589385) (lf 28089589385)) (node (lf 48581269) (lf 8458425944022040) (lf 48581269) (lf 48581269)) (node (lf 42519) (lf 58545194) (lf 42519) (lf 42519)) (node (lf 31779443) (lf 31721576496) (lf 31779443) (lf 31779443))) (node (node (lf 7612489329617032) (lf 28504573504) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33737762475) (lf 16513912332318) (lf 33737762475) (lf 33737762475)) (node (lf 113365) (lf 5779876012365832) (lf 113365) (lf 113365)) (node (lf 34560663776) (lf 8316178236731428) (lf 34560663776) (lf 34560663776))) (node (node (lf 7661178405) (lf 11566116261918) (lf 7661178405) (lf 7661178405)) (node (lf 99907) (lf 13768354467894) (lf 99907) (lf 99907)) (node (lf 27577895) (lf 36730892) (lf 27577895) (lf 27577895)) (node (lf 213313) (lf 16378081343530) (lf 213313) (lf 213313))))) (node (node (node (node (lf 75399) (lf 213327) (lf 13492657616944) (lf 75399)) (node (lf 22726658697) (lf 17477333482536) (lf 22726658697) (lf 22726658697)) (node (lf 101959) (lf 14594347663418) (lf 101959) (lf 101959)) (node (lf 6489412817325690920) (lf 8314938064915468) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7047339141565572) (lf 20438861336) (lf 8390126299830352) (lf 7047339141565572)) (node (lf 62750375) (lf 6555858496933912) (lf 62750375) (lf 62750375)) (node (lf 107089) (lf 8459669337063496) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 23661142036) (lf 15195757161) (lf 15195757161))) (node (node (lf 37050395154) (lf 13425306530856) (lf 37050395154) (lf 37050395154)) (node (lf 33200369319) (lf 11566109970462) (lf 33200369319) (lf 33200369319)) (node (lf 8670640303869078) (lf 15346766466084) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16271069753) (lf 64022588) (lf 16271069753) (lf 16271069753))) (node (node (lf 57750676) (lf 26886336584) (lf 57750676) (lf 57750676)) (node (lf 17062196767) (lf 7261197358891048) (lf 17062196767) (lf 17062196767)) (node (lf 17622443339984) (lf 8314800089090056) (lf 17622443339984) (lf 17622443339984)) (node (lf 203023) (lf 8601226628356132) (lf 203023) (lf 203023)))) (node (node (node (lf 18106885) (lf 218465) (lf 8389847126954032) (lf 18106885)) (node (lf 8175442375036068) (lf 25002307642) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 5912387943877872648) (lf 14596226718778) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29152811) (lf 8385994004389900) (lf 29152811) (lf 29152811))) (node (node (lf 7118946179815563) (lf 51191884) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 63267497) (lf 6768201681630232) (lf 63267497) (lf 63267497)) (node (lf 30253883025) (lf 32243769420) (lf 30253883025) (lf 30253883025)) (node (lf 32409246417) (lf 31986867236) (lf 32409246417) (lf 32409246417))) (node (node (lf 77335) (lf 15419383005238) (lf 77335) (lf 77335)) (node (lf 16255315481) (lf 7894102402167838) (lf 16255315481) (lf 16255315481)) (node (lf 63069) (lf 15352405205034) (lf 63069) (lf 63069)) (node (lf 17488499299514) (lf 67229804) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 22051) (lf 27700031566) (lf 22051) (lf 22051)) (node (lf 66944699) (lf 8951009304419368) (lf 66944699) (lf 66944699)) (node (lf 120515) (lf 7330462296989704) (lf 120515) (lf 120515)) (node (lf 218399) (lf 15965226039334) (lf 218399) (lf 218399)))) (node (node (node (lf 37556871) (lf 211313) (lf 8177092699136056) (lf 37556871)) (node (lf 11291149) (lf 17481628449864) (lf 11291149) (lf 11291149)) (node (lf 20748875) (lf 14182002497600) (lf 20748875) (lf 20748875)) (node (lf 55885) (lf 16236615333900) (lf 55885) (lf 55885))) (node (node (lf 41755279) (lf 12803740038168) (lf 41755279) (lf 41755279)) (node (lf 63794867) (lf 8950045084254232) (lf 63794867) (lf 63794867)) (node (lf 108179) (lf 58527752) (lf 108179) (lf 108179)) (node (lf 34557239985) (lf 31183130666) (lf 34557239985) (lf 34557239985))) (node (node (lf 7656974857) (lf 15418170064954) (lf 7656974857) (lf 7656974857)) (node (lf 25952604825) (lf 15414394394654) (lf 25952604825) (lf 25952604825)) (node (lf 128723) (lf 67216956) (lf 128723) (lf 128723)) (node (lf 34560929519) (lf 17615046071332) (lf 34560929519) (lf 34560929519))) (node (node (lf 10351222038742022) (lf 11565310955544) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 21998972989488) (lf 12806281786422) (lf 21998972989488) (lf 21998972989488)) (node (lf 64344805) (lf 8319473013542920) (lf 64344805) (lf 64344805)) (node (lf 199987) (lf 8597104265027626) (lf 199987) (lf 199987)))) (node (node (node (lf 20573393543) (lf 201607) (lf 34414305340) (lf 20573393543)) (node (lf 50160299) (lf 16522776993888) (lf 50160299) (lf 50160299)) (node (lf 5984586549879670796) (lf 16518475735104) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 32409245391) (lf 31712663566) (lf 32409245391) (lf 32409245391))) (node (node (lf 28097979017) (lf 12803741611038) (lf 28097979017) (lf 28097979017)) (node (lf 24742807700) (lf 28494065688) (lf 24742807700) (lf 24742807700)) (node (lf 60951) (lf 58552376) (lf 60951) (lf 60951)) (node (lf 64342741) (lf 46692402) (lf 64342741) (lf 64342741))) (node (node (lf 8140307) (lf 15418957792832) (lf 8140307) (lf 8140307)) (node (lf 17205419660442) (lf 7049403930012712) (lf 17205419660442) (lf 17205419660442)) (node (lf 48671) (lf 6202638236395528) (lf 48671) (lf 48671)) (node (lf 17695059853504) (lf 14315683870756) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 6587436553) (lf 13765139533854) (lf 6587436553) (lf 6587436553)) (node (lf 101059) (lf 16517131442230) (lf 101059) (lf 101059)) (node (lf 61197991) (lf 31712139276) (lf 61197991) (lf 61197991)) (node (lf 222127) (lf 17617732009002) (lf 222127) (lf 222127))))) (node (node (node (node (lf 83595) (lf 203089) (lf 16378886649904) (lf 83595)) (node (lf 24874667657) (lf 28501942326) (lf 24874667657) (lf 24874667657)) (node (lf 60658375) (lf 8950049647657018) (lf 60658375) (lf 60658375)) (node (lf 32407670441) (lf 11701117277196) (lf 32407670441) (lf 32407670441))) (node (node (lf 7048439728771716) (lf 21918982174) (lf 17623922301032) (lf 7048439728771716)) (node (lf 16378902432910) (lf 14591117512728) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040393801) (lf 8953350061613128) (lf 13040393801) (lf 13040393801)) (node (lf 15195755057) (lf 8315626333429780) (lf 15195755057) (lf 15195755057))) (node (node (lf 40184467) (lf 15415754145832) (lf 40184467) (lf 40184467)) (node (lf 6697699689188502) (lf 7049402587835422) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 25473561) (lf 28362962980) (lf 25473561) (lf 25473561)) (node (lf 6777679273082794040) (lf 32798992446) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 81439) (lf 55658060) (lf 81439) (lf 81439)) (node (lf 25954186911) (lf 13216719601704) (lf 25954186911) (lf 25954186911)) (node (lf 58983) (lf 8174200038640648) (lf 58983) (lf 58983)) (node (lf 199957) (lf 6486041387098150) (lf 199957) (lf 199957)))) (node (node (node (lf 51712645) (lf 200035) (lf 17623907620912) (lf 51712645)) (node (lf 8175442375035016) (lf 14182019800128) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31327621829) (lf 17483250072634) (lf 31327621829) (lf 31327621829)) (node (lf 62248619) (lf 12663189958668) (lf 62248619) (lf 62248619))) (node (node (lf 38083205) (lf 55648323) (lf 38083205) (lf 38083205)) (node (lf 25950507665) (lf 14593533441048) (lf 25950507665) (lf 25950507665)) (node (lf 32401363601) (lf 16521182634062) (lf 32401363601) (lf 32401363601)) (node (lf 34557255377) (lf 24739606566) (lf 34557255377) (lf 34557255377))) (node (node (lf 14433815) (lf 17480967322678) (lf 14433815) (lf 14433815)) (node (lf 16255308313) (lf 7261196016713758) (lf 16255308313) (lf 16255308313)) (node (lf 63051) (lf 29976721456) (lf 63051) (lf 63051)) (node (lf 26129806186556) (lf 6485353923890212) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 87715) (lf 32267912816) (lf 87715) (lf 87715)) (node (lf 34275683999) (lf 17483245354024) (lf 34275683999) (lf 34275683999)) (node (lf 100003) (lf 17615844040712) (lf 100003) (lf 100003)) (node (lf 204069) (lf 8317827772620838) (lf 204069) (lf 204069)))) (node (node (node (lf 39657095) (lf 219505) (lf 17623909718072) (lf 39657095)) (node (lf 28595725) (lf 32250060876) (lf 28595725) (lf 28595725)) (node (lf 54367883) (lf 17480549963840) (lf 54367883) (lf 54367883)) (node (lf 63036138) (lf 8316587332369420) (lf 63036138) (lf 63036138))) (node (node (lf 54337163) (lf 21917374488) (lf 54337163) (lf 54337163)) (node (lf 32664022707) (lf 13764327936024) (lf 32664022707) (lf 32664022707)) (node (lf 8600134121530516) (lf 15972884860936) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 9023792654426288) (lf 67195946) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 5047131659050690568) (lf 16518895689786) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8471737899) (lf 14596219378718) (lf 8471737899) (lf 8471737899)) (node (lf 128667) (lf 14319979634756) (lf 128667) (lf 128667)) (node (lf 9024756340341950) (lf 7330466055086116) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 24606232199) (lf 13764334227480) (lf 24606232199) (lf 24606232199)) (node (lf 34544647857) (lf 14594346614838) (lf 34544647857) (lf 34544647857)) (node (lf 62245573) (lf 6483701435210764) (lf 62245573) (lf 62245573)) (node (lf 214327) (lf 8316179042037802) (lf 214327) (lf 214327)))) (node (node (node (lf 27017941639) (lf 215421) (lf 16386939738172) (lf 27017941639)) (node (lf 46485135) (lf 17486997159024) (lf 46485135) (lf 46485135)) (node (lf 6020685853485732934) (lf 15420031539272) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63299303) (lf 8314800894396430) (lf 63299303) (lf 63299303))) (node (node (lf 14317311564940) (lf 13765814292510) (lf 14317311564940) (lf 14317311564940)) (node (lf 32795871380) (lf 8952244107526168) (lf 32795871380) (lf 32795871380)) (node (lf 111303) (lf 58555454) (lf 111303) (lf 111303)) (node (lf 33354359) (lf 48265272) (lf 33354359) (lf 33354359))) (node (node (lf 79507) (lf 16518897262656) (lf 79507) (lf 79507)) (node (lf 17070651) (lf 7893828866436136) (lf 17070651) (lf 17070651)) (node (lf 114335) (lf 23657996296) (lf 114335) (lf 114335)) (node (lf 206083) (lf 34402760740) (lf 206083) (lf 206083))) (node (node (lf 14103629321) (lf 21244211230) (lf 14103629321) (lf 14103629321)) (node (lf 13576213061) (lf 15421664706614) (lf 13576213061) (lf 13576213061)) (node (lf 119401) (lf 6203738284902412) (lf 119401) (lf 119401)) (node (lf 204101) (lf 8317828309491754) (lf 204101) (lf 204101)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 216393) (lf 8315767530480688) (lf 4650039322884967428)) (node (lf 14107824677) (lf 13766481711144) (lf 14107824677) (lf 14107824677)) (node (lf 30791799493) (lf 15417621921846) (lf 30791799493) (lf 30791799493)) (node (lf 16270021193) (lf 8174063136557068) (lf 16270021193) (lf 16270021193))) (node (node (lf 22722974341) (lf 211867) (lf 17620153180222) (lf 22722974341)) (node (lf 50157223) (lf 7047752515075096) (lf 50157223) (lf 50157223)) (node (lf 27836386959) (lf 7895482428857416) (lf 27836386959) (lf 27836386959)) (node (lf 66969323) (lf 12663458394126) (lf 66969323) (lf 66969323))) (node (node (lf 40708755) (lf 28505357342) (lf 40708755) (lf 40708755)) (node (lf 8470687271) (lf 6555859302240286) (lf 8470687271) (lf 8470687271)) (node (lf 108183) (lf 61921363) (lf 108183) (lf 108183)) (node (lf 33353271) (lf 67203128) (lf 33353271) (lf 33353271))) (node (node (lf 49102491) (lf 28506624035) (lf 49102491) (lf 49102491)) (node (lf 8740697631) (lf 12804391203880) (lf 8740697631) (lf 8740697631)) (node (lf 24202299619408) (lf 31711090696) (lf 24202299619408) (lf 24202299619408)) (node (lf 220075) (lf 17618535745572) (lf 220075) (lf 220075)))) (node (node (node (lf 3412485) (lf 212315) (lf 8176266991667248) (lf 3412485)) (node (lf 31321313957) (lf 13219141812282) (lf 31321313957) (lf 31321313957)) (node (lf 14112034313) (lf 13768891338810) (lf 14112034313) (lf 14112034313)) (node (lf 16524007557288) (lf 17615039779852) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 44898955) (lf 25002275875) (lf 44898955) (lf 44898955)) (node (lf 17064489) (lf 6556820569615384) (lf 17064489) (lf 17064489)) (node (lf 15192072781) (lf 30120394828) (lf 15192072781) (lf 15192072781)) (node (lf 15194169905) (lf 24739082276) (lf 15194169905) (lf 15194169905))) (node (node (lf 55915157) (lf 13218609922102) (lf 55915157) (lf 55915157)) (node (lf 8668436843023510) (lf 8456777481874462) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56994505) (lf 34418280484) (lf 56994505) (lf 56994505)) (node (lf 63035) (lf 31998401616) (lf 63035) (lf 63035))) (node (node (lf 15277104901262) (lf 32263430220) (lf 15277104901262) (lf 15277104901262)) (node (lf 50691743) (lf 7895065817026600) (lf 50691743) (lf 50691743)) (node (lf 117443) (lf 6907837511914504) (lf 117443) (lf 117443)) (node (lf 214297) (lf 8315628749348902) (lf 214297) (lf 214297)))) (node (node (node (lf 51718789) (lf 201065) (lf 13493731358776) (lf 51718789)) (node (lf 61699755) (lf 17480554708032) (lf 61699755) (lf 61699755)) (node (lf 8177645701663940) (lf 17479744679994) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 8386543760207884) (lf 61707947) (lf 61707947))) (node (node (lf 18564731638790) (lf 42803320) (lf 18564731638790) (lf 18564731638790)) (node (lf 91699) (lf 7050088977301528) (lf 91699) (lf 91699)) (node (lf 8459670569717904) (lf 30120407136) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32408720049) (lf 23666909226) (lf 32408720049) (lf 32408720049))) (node (node (lf 41758355) (lf 13768902611002) (lf 41758355) (lf 41758355)) (node (lf 48590489) (lf 7261745772531742) (lf 48590489) (lf 48590489)) (node (lf 113363) (lf 15966836663858) (lf 113363) (lf 113363)) (node (lf 13449173917031518) (lf 17614509198372) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 60117669) (lf 16522781974624) (lf 60117669) (lf 60117669)) (node (lf 8740698673) (lf 8953345766645800) (lf 8740698673) (lf 8740698673)) (node (lf 27576901) (lf 14311925774344) (lf 27576901) (lf 27576901)) (node (lf 202023) (lf 12117460672554) (lf 202023) (lf 202023)))) (node (node (node (lf 6977933276680327) (lf 213369) (lf 15969252575292) (lf 6977933276680327)) (node (lf 28604977) (lf 16520361074766) (lf 28604977) (lf 28604977)) (node (lf 10891856397) (lf 15421667328064) (lf 10891856397) (lf 10891856397)) (node (lf 15195754063) (lf 8390117173024780) (lf 15195754063) (lf 15195754063))) (node (node (lf 19499129481) (lf 15415080173592) (lf 19499129481) (lf 19499129481)) (node (lf 64320179) (lf 20432590872) (lf 64320179) (lf 64320179)) (node (lf 45591) (lf 58542116) (lf 45591) (lf 45591)) (node (lf 64349875) (lf 26352846896) (lf 64349875) (lf 64349875))) (node (node (lf 12664958429320) (lf 13770118172736) (lf 12664958429320) (lf 12664958429320)) (node (lf 25684698795) (lf 8459663699918878) (lf 25684698795) (lf 25684698795)) (node (lf 47693) (lf 34421712492) (lf 47693) (lf 47693)) (node (lf 34560926401) (lf 12666411184164) (lf 34560926401) (lf 34560926401))) (node (node (lf 8104935117636742) (lf 16513113317400) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34410429616) (lf 13768342933558) (lf 34410429616) (lf 34410429616)) (node (lf 8601235784829092) (lf 22853735436) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 212283) (lf 14316489177130) (lf 212283) (lf 212283))))) (node (node (node (node (lf 83589) (lf 216397) (lf 8316179847344176) (lf 83589)) (node (lf 14107824649) (lf 15415749165096) (lf 14107824649) (lf 14107824649)) (node (lf 15694935983236) (lf 7050093540704314) (lf 15694935983236) (lf 15694935983236)) (node (lf 6489413298765219912) (lf 6203875723856908) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 27022140041) (lf 219519) (lf 8319482677219408) (lf 27022140041)) (node (lf 62750379) (lf 8455127409114136) (lf 62750379) (lf 62750379)) (node (lf 8389164252632206) (lf 16521181061192) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66969295) (lf 34396993550) (lf 66969295) (lf 66969295))) (node (node (lf 7400970914441363) (lf 26213937182) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24878343847) (lf 14591119085598) (lf 24878343847) (lf 24878343847)) (node (lf 126663) (lf 131155) (lf 126663) (lf 126663)) (node (lf 66973367) (lf 60870716) (lf 66973367) (lf 66973367))) (node (node (lf 58010253) (lf 15420049113160) (lf 58010253) (lf 58010253)) (node (lf 17062723103) (lf 12804402738216) (lf 17062723103) (lf 17062723103)) (node (lf 15491736383696) (lf 11288263542792) (lf 15491736383696) (lf 15491736383696)) (node (lf 206089) (lf 8319476771639332) (lf 206089) (lf 206089)))) (node (node (node (lf 18094597) (lf 213345) (lf 8388197859500080) (lf 18094597)) (node (lf 31319216777) (lf 28502990906) (lf 31319216777) (lf 31319216777)) (node (lf 14114132489) (lf 16517668313146) (lf 14114132489) (lf 14114132489)) (node (lf 120427) (lf 6908250365648908) (lf 120427) (lf 120427))) (node (node (lf 53288587) (lf 25812607040) (lf 53288587) (lf 53288587)) (node (lf 20905770115624) (lf 14592996568088) (lf 20905770115624) (lf 20905770115624)) (node (lf 32401366729) (lf 16522768597068) (lf 32401366729) (lf 32401366729)) (node (lf 12955628752379952) (lf 27960320036) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 55913093) (lf 14182432414774) (lf 55913093) (lf 55913093)) (node (lf 16257413687) (lf 12803049026590) (lf 16257413687) (lf 16257413687)) (node (lf 56988313) (lf 34418281510) (lf 56988313) (lf 56988313)) (node (lf 66975419) (lf 67227752) (lf 66975419) (lf 66975419))) (node (node (lf 7824008685366414) (lf 28508259918) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25684700831) (lf 16515252394024) (lf 25684700831) (lf 25684700831)) (node (lf 118467) (lf 12112897269768) (lf 118467) (lf 118467)) (node (lf 210207) (lf 8175441015762982) (lf 210207) (lf 210207)))) (node (node (node (lf 10228231) (lf 205711) (lf 16379960391736) (lf 10228231)) (node (lf 12867085) (lf 15420044132424) (lf 12867085) (lf 12867085)) (node (lf 8177645701663880) (lf 8458018995867712) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29678157) (lf 13487825778700) (lf 29678157) (lf 29678157))) (node (node (lf 21378702983) (lf 34142494846) (lf 21378702983) (lf 21378702983)) (node (lf 10774259677545490) (lf 7894513913724952) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 109267) (lf 34146942072) (lf 109267) (lf 109267)) (node (lf 34557252305) (lf 25545964586) (lf 34557252305) (lf 34557252305))) (node (node (lf 48049799) (lf 14182433463354) (lf 48049799) (lf 48049799)) (node (lf 50688681) (lf 13765133242398) (lf 50688681) (lf 50688681)) (node (lf 128735) (lf 31165818428) (lf 128735) (lf 128735)) (node (lf 34560931575) (lf 7330053738222628) (lf 34560931575) (lf 34560931575))) (node (node (lf 10351222039006754) (lf 32263434352) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 11263474171670576) (lf 14593541305398) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 30722629) (lf 34395420680) (lf 30722629) (lf 30722629)) (node (lf 208171) (lf 8174891796815914) (lf 208171) (lf 208171)))) (node (node (node (lf 9293625257364484) (lf 219513) (lf 15970863194172) (lf 9293625257364484)) (node (lf 28592653) (lf 32267903088) (lf 28592653) (lf 28592653)) (node (lf 5984022775292528652) (lf 8459668263321664) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12886153900119118) (lf 22048950286) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 23794621065) (lf 17480959458328) (lf 23794621065) (lf 23794621065)) (node (lf 64320165) (lf 8951007156935704) (lf 64320165) (lf 64320165)) (node (lf 48663) (lf 55402544) (lf 48663) (lf 48663)) (node (lf 31779429) (lf 31990012976) (lf 31779429) (lf 31779429))) (node (node (lf 14868143221896) (lf 28505374784) (lf 14868143221896) (lf 14868143221896)) (node (lf 13081846043802) (lf 8953344424468510) (lf 13081846043802) (lf 13081846043802)) (node (lf 49759) (lf 6483563459385352) (lf 49759) (lf 49759)) (node (lf 34560663744) (lf 17616925126692) (lf 34560663744) (lf 34560663744))) (node (node (lf 5513169417) (lf 12528188943390) (lf 5513169417) (lf 5513169417)) (node (lf 35395) (lf 8950598866604086) (lf 35395) (lf 35395)) (node (lf 29150759) (lf 25538100236) (lf 29150759) (lf 29150759)) (node (lf 215361) (lf 16790399776810) (lf 215361) (lf 215361))))) (node (node (node (node (lf 83591) (lf 215375) (lf 14317294483504) (lf 83591)) (node (lf 31317118629) (lf 12806288077878) (lf 31317118629) (lf 31317118629)) (node (lf 20746823) (lf 7894518477127738) (lf 20746823) (lf 20746823)) (node (lf 6489413298765205544) (lf 6204150601765900) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 7048438653193348) (lf 21917409304) (lf 17623916009552) (lf 7048438653193348)) (node (lf 62738063) (lf 6766964731039768) (lf 62738063) (lf 62738063)) (node (lf 10892384841) (lf 15420037840968) (lf 10892384841) (lf 10892384841)) (node (lf 15195757137) (lf 38828052) (lf 15195757137) (lf 15195757137))) (node (node (lf 37049607172) (lf 13426111840296) (lf 37049607172) (lf 37049607172)) (node (lf 25683650215) (lf 8948396622106654) (lf 25683650215) (lf 25683650215)) (node (lf 111193) (lf 15347303339044) (lf 111193) (lf 111193)) (node (lf 13237654830239832) (lf 131132) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 57750668) (lf 26894725192) (lf 57750668) (lf 57750668)) (node (lf 17062194719) (lf 14594342944808) (lf 17062194719) (lf 17062194719)) (node (lf 52837) (lf 17614233421832) (lf 52837) (lf 52837)) (node (lf 206095) (lf 17623904475172) (lf 206095) (lf 206095)))) (node (node (node (lf 37032581) (lf 220075) (lf 17623370747952) (lf 37032581)) (node (lf 8174891678910600) (lf 17479749401658) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 27030030985) (lf 15421665755194) (lf 27030030985) (lf 27030030985)) (node (lf 62773995) (lf 8597100238495756) (lf 62773995) (lf 62773995))) (node (node (lf 72205) (lf 27700043854) (lf 72205) (lf 72205)) (node (lf 50684561) (lf 7049676660438040) (lf 50684561) (lf 50684561)) (node (lf 32401366673) (lf 17486992433228) (lf 32401366673) (lf 32401366673)) (node (lf 32409246385) (lf 67192868) (lf 32409246385) (lf 32409246385))) (node (node (lf 8139287) (lf 16517144830006) (lf 8139287) (lf 8139287)) (node (lf 8739115545) (lf 8457052359783454) (lf 8739115545) (lf 8739115545)) (node (lf 47643) (lf 16385210637354) (lf 47643) (lf 47643)) (node (lf 32303677) (lf 67230830) (lf 32303677) (lf 32303677))) (node (node (lf 26147) (lf 17482447125582) (lf 26147) (lf 26147)) (node (lf 34275686047) (lf 15421661036584) (lf 34275686047) (lf 34275686047)) (node (lf 120483) (lf 8174887233413128) (lf 120483) (lf 120483)) (node (lf 220447) (lf 16240104994854) (lf 220447) (lf 220447)))) (node (node (node (lf 39654023) (lf 215409) (lf 8317830188539960) (lf 39654023)) (node (lf 28595749) (lf 27686640716) (lf 28595749) (lf 28595749)) (node (lf 28088907) (lf 28504528960) (lf 28088907) (lf 28088907)) (node (lf 32274502884) (lf 16374054811660) (lf 32274502884) (lf 32274502884))) (node (node (lf 27824824975) (lf 13425302336536) (lf 27824824975) (lf 27824824975)) (node (lf 49112723) (lf 13764316401688) (lf 49112723) (lf 49112723)) (node (lf 32939281045) (lf 15346490689544) (lf 32939281045) (lf 32939281045)) (node (lf 9023792654438608) (lf 31720003626) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 9855475836790792) (lf 15419384053818) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 13219017609368) (lf 16513910216734) (lf 13219017609368) (lf 13219017609368)) (node (lf 108187) (lf 67223100) (lf 108187) (lf 108187)) (node (lf 34560929471) (lf 6486041118662692) (lf 34560929471) (lf 34560929471))) (node (node (lf 48059047) (lf 12527383637016) (lf 48059047) (lf 48059047)) (node (lf 21998972465200) (lf 8949636793922614) (lf 21998972465200) (lf 21998972465200)) (node (lf 61196997) (lf 8390116636153864) (lf 61196997) (lf 61196997)) (node (lf 207155) (lf 17615852953642) (lf 207155) (lf 207155)))) (node (node (node (lf 22720877191) (lf 211325) (lf 16248963387452) (lf 22720877191)) (node (lf 46487183) (lf 30102581344) (lf 46487183) (lf 46487183)) (node (lf 5984586550283110412) (lf 8953348987871296) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 63299307) (lf 67181582) (lf 63299307) (lf 63299307))) (node (node (lf 12114126772360) (lf 13425303909406) (lf 12114126772360) (lf 12114126772360)) (node (lf 32797451428) (lf 17483241159704) (lf 32797451428) (lf 32797451428)) (node (lf 6165082517612825622) (lf 42556) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32946899156) (lf 25548061746) (lf 32946899156) (lf 32946899156))) (node (node (lf 8140299) (lf 15419385626688) (lf 8140299) (lf 8140299)) (node (lf 17205014647962) (lf 12529513294888) (lf 17205014647962) (lf 17205014647962)) (node (lf 115423) (lf 22047377416) (lf 115423) (lf 115423)) (node (lf 34556985536) (lf 15964957603876) (lf 34556985536) (lf 34556985536))) (node (node (lf 14105727527) (lf 28495650846) (lf 14105727527) (lf 14105727527)) (node (lf 102083) (lf 17479207786550) (lf 102083) (lf 102083)) (node (lf 64868007) (lf 67180556) (lf 64868007) (lf 64868007)) (node (lf 198981) (lf 7331841249937450) (lf 198981) (lf 198981))))) (node (node (node (node (lf 99979) (lf 210263) (lf 16791205083184) (lf 99979)) (node (lf 24876765861) (lf 15417628213302) (lf 24876765861) (lf 24876765861)) (node (lf 52792967) (lf 13768879804474) (lf 52792967) (lf 52792967)) (node (lf 32407669449) (lf 8174475453420556) (lf 32407669449) (lf 32407669449))) (node (node (lf 3938827) (lf 26213949470) (lf 17624191786092) (lf 3938827)) (node (lf 16380783056014) (lf 7892864646271000) (lf 16380783056014) (lf 16380783056014)) (node (lf 15187877449) (lf 17481623728200) (lf 15187877449) (lf 15187877449)) (node (lf 15195742769) (lf 8316176089247764) (lf 15195742769) (lf 15195742769))) (node (node (lf 76435) (lf 16518890971176) (lf 76435) (lf 76435)) (node (lf 8668436978558118) (lf 12528171117598) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 31765065) (lf 29973575716) (lf 31765065) (lf 31765065)) (node (lf 13237654827085880) (lf 67206206) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 10069194215795726) (lf 55613507) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34276212411) (lf 8950047231737896) (lf 34276212411) (lf 34276212411)) (node (lf 6381115388755739682) (lf 8314937528044552) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 205077) (lf 12116923801638) (lf 205077) (lf 205077)))) (node (node (node (lf 39131781) (lf 202083) (lf 17624176057392) (lf 39131781)) (node (lf 87595) (lf 28504563776) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 8459667458015290) (lf 28104297097) (lf 28104297097)) (node (lf 65920747) (lf 6908800121466892) (lf 65920747) (lf 65920747))) (node (node (lf 19364385924) (lf 55674512) (lf 19364385924) (lf 19364385924)) (node (lf 32397157033) (lf 7894101596861464) (lf 32397157033) (lf 32397157033)) (node (lf 32405562001) (lf 28508221518) (lf 32405562001) (lf 32405562001)) (node (lf 34557255345) (lf 43546662) (lf 34557255345) (lf 34557255345))) (node (node (lf 40185491) (lf 13219120837667) (lf 40185491) (lf 40185491)) (node (lf 10985779033828392) (lf 14594340323358) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 38427) (lf 16241447183920) (lf 38427) (lf 38427)) (node (lf 26129806178364) (lf 11429460593700) (lf 26129806178364) (lf 26129806178364))) (node (node (lf 91811) (lf 32267929200) (lf 91811) (lf 91811)) (node (lf 66944671) (lf 8459665042096168) (lf 66944671) (lf 66944671)) (node (lf 8530729332999330) (lf 12662653087752) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 207141) (lf 8319477040074790) (lf 207141) (lf 207141)))) (node (node (node (lf 43851399) (lf 199029) (lf 13494536666172) (lf 43851399)) (node (lf 16015909) (lf 37810252) (lf 16015909) (lf 16015909)) (node (lf 16108059722890) (lf 14596228291648) (lf 16108059722890) (lf 16108059722890)) (node (lf 62248164) (lf 8317824282959884) (lf 62248164) (lf 62248164))) (node (node (lf 41754247) (lf 26212341784) (lf 41754247) (lf 41754247)) (node (lf 32662972051) (lf 8950594840072216) (lf 32662972051) (lf 32662972051)) (node (lf 8599858840176788) (lf 16385201724424) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 9023792653377712) (lf 23936918576) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 9857679021583368) (lf 25007288378) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8202774059) (lf 15421658415134) (lf 8202774059) (lf 8202774059)) (node (lf 8811378329097370) (lf 16248963387475) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024756338244798) (lf 8174890991509540) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 31052354215) (lf 20438882328) (lf 31052354215) (lf 31052354215)) (node (lf 34544644785) (lf 7894517940256822) (lf 34544644785) (lf 34544644785)) (node (lf 62245541) (lf 9776971914252) (lf 62245541) (lf 62245541)) (node (lf 219447) (lf 8597654020845610) (lf 219447) (lf 219447)))) (node (node (node (lf 27022135943) (lf 217469) (lf 16799258171452) (lf 27022135943)) (node (lf 62743207) (lf 34129116280) (lf 62743207) (lf 62743207)) (node (lf 6020121941324106766) (lf 16519547361352) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819919) (lf 17614234994702) (lf 34288819919) (lf 34288819919))) (node (node (lf 14317311564936) (lf 13770109259806) (lf 14317311564936) (lf 14317311564936)) (node (lf 32797444244) (lf 16513107025944) (lf 32797444244) (lf 32797444244)) (node (lf 126681) (lf 51422788) (lf 126681) (lf 126681)) (node (lf 31780455) (lf 25549634616) (lf 31780455) (lf 31780455))) (node (node (lf 79499) (lf 26222850112) (lf 79499) (lf 79499)) (node (lf 31291) (lf 12529524829224) (lf 31291) (lf 31291)) (node (lf 115297) (lf 24731742216) (lf 115297) (lf 115297)) (node (lf 207763) (lf 8316590553594916) (lf 207763) (lf 207763))) (node (node (lf 7663276581) (lf 17475991305246) (lf 7663276581) (lf 7663276581)) (node (lf 10353936901) (lf 16521176342582) (lf 10353936901) (lf 10353936901)) (node (lf 16270021223) (lf 6485213263710220) (lf 16270021223) (lf 16270021223)) (node (lf 206149) (lf 8319477576945706) (lf 206149) (lf 206149)))))) (node (node (node (node (node (lf 69253) (lf 218441) (lf 12668021796912) (lf 69253)) (node (lf 14103628297) (lf 22586365992) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 8952248134058038) (lf 28641168005) (lf 28641168005)) (node (lf 16270021161) (lf 8314800625960972) (lf 16270021161) (lf 16270021161))) (node (node (lf 27017941637) (lf 213375) (lf 17623911290942) (lf 27017941637)) (node (lf 44912271) (lf 10878098357272) (lf 44912271) (lf 44912271)) (node (lf 32132404879) (lf 8458432386473032) (lf 32132404879) (lf 32132404879)) (node (lf 62772943) (lf 8316175283941390) (lf 62772943) (lf 62772943))) (node (node (lf 47000211) (lf 15419376713758) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091158) (lf 6766965536346142) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114375) (lf 61974124) (lf 114375) (lf 114375)) (node (lf 66973427) (lf 49839164) (lf 66973427) (lf 66973427))) (node (node (lf 49100435) (lf 28506670664) (lf 49100435) (lf 49100435)) (node (lf 17062723131) (lf 14593537635368) (lf 17062723131) (lf 17062723131)) (node (lf 24202299617360) (lf 5851894024521736) (lf 24202299617360) (lf 24202299617360)) (node (lf 222127) (lf 8177090014781476) (lf 222127) (lf 222127)))) (node (node (node (lf 5509637) (lf 218459) (lf 17618538891312) (lf 5509637)) (node (lf 31317117577) (lf 13768897630266) (lf 31317117577) (lf 31317117577)) (node (lf 14114132549) (lf 8950599403475002) (lf 14114132549) (lf 14114132549)) (node (lf 16042568028328) (lf 6274931663331340) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 53287563) (lf 25007300666) (lf 53287563) (lf 53287563)) (node (lf 29647401) (lf 6767926803721240) (lf 29647401) (lf 29647401)) (node (lf 15192072777) (lf 32267886668) (lf 15192072777) (lf 15192072777)) (node (lf 12955629021876304) (lf 43022372) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 40184453) (lf 13426115510326) (lf 40184453) (lf 40184453)) (node (lf 94777) (lf 8949358694788126) (lf 94777) (lf 94777)) (node (lf 56994457) (lf 15348109172774) (lf 56994457) (lf 56994457)) (node (lf 33355323) (lf 67215440) (lf 33355323) (lf 33355323))) (node (node (lf 15281266963606) (lf 51179596) (lf 15281266963606) (lf 15281266963606)) (node (lf 66945727) (lf 13766475419688) (lf 66945727) (lf 66945727)) (node (lf 117411) (lf 7330049980126216) (lf 117411) (lf 117411)) (node (lf 217369) (lf 17615851905062) (lf 217369) (lf 217369)))) (node (node (node (lf 51726981) (lf 207209) (lf 14318368225336) (lf 51726981)) (node (lf 16105366963338) (lf 26881333320) (lf 16105366963338) (lf 16105366963338)) (node (lf 7614145052117128) (lf 13769685110848) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121453) (lf 8597649994313740) (lf 121453) (lf 121453))) (node (node (lf 21378702987) (lf 37810243) (lf 21378702987) (lf 21378702987)) (node (lf 10770410849977362) (lf 13214560583704) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 16522794078352) (lf 17484867501152) (lf 16522794078352) (lf 16522794078352)) (node (lf 34557254353) (lf 23935345706) (lf 34557254353) (lf 34557254353))) (node (node (lf 48049811) (lf 13770116599866) (lf 48049811) (lf 48049811)) (node (lf 25952612009) (lf 14595414069278) (lf 25952612009) (lf 25952612009)) (node (lf 113355) (lf 16246163167282) (lf 113355) (lf 113355)) (node (lf 13449173917023294) (lf 6204153822991396) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 15690632610948) (lf 16522790363232) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740696625) (lf 6768205708162102) (lf 8740696625) (lf 8740696625)) (node (lf 27576869) (lf 15961199507464) (lf 27576869) (lf 27576869)) (node (lf 207143) (lf 6697148158074922) (lf 207143) (lf 207143)))) (node (node (node (lf 70153) (lf 214393) (lf 16244131530812) (lf 70153)) (node (lf 28598797) (lf 27686662222) (lf 28598797) (lf 28598797)) (node (lf 14651005453) (lf 16521178964032) (lf 14651005453) (lf 14651005453)) (node (lf 17075330639) (lf 8601223407130636) (lf 17075330639) (lf 17075330639))) (node (node (lf 23794622093) (lf 15419375140888) (lf 23794622093) (lf 23794622093)) (node (lf 47008405) (lf 17475181254680) (lf 47008405) (lf 47008405)) (node (lf 42567) (lf 58543142) (lf 42567) (lf 42567)) (node (lf 8813030826419378) (lf 27963465776) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14863981684872) (lf 26222827584) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684694683) (lf 15414400696350) (lf 25684694683) (lf 25684694683)) (node (lf 59095765) (lf 34422242926) (lf 59095765) (lf 59095765)) (node (lf 34560918209) (lf 7331015810904100) (lf 34560918209) (lf 34560918209))) (node (node (lf 86569) (lf 20438904856) (lf 86569) (lf 86569)) (node (lf 17618139967664) (lf 14595420360758) (lf 17618139967664) (lf 17618139967664)) (node (lf 29151847) (lf 23659044876) (lf 29151847) (lf 29151847)) (node (lf 209815) (lf 15965762910250) (lf 209815) (lf 209815))))) (node (node (node (node (lf 99973) (lf 218445) (lf 17616928272432) (lf 99973)) (node (lf 23800925861) (lf 16515260801064) (lf 23800925861) (lf 23800925861)) (node (lf 8036632260609156) (lf 13219123986490) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765219880) (lf 6485350702664716) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27022144137) (lf 221567) (lf 8389851421921360) (lf 27022144137)) (node (lf 62740111) (lf 8947708622027800) (lf 62740111) (lf 62740111)) (node (lf 8389164252630158) (lf 28506648648) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324476622) (lf 17623898707982) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 76309) (lf 17480961031198) (lf 76309) (lf 76309)) (node (lf 25684176551) (lf 7892865451577374) (lf 25684176551) (lf 25684176551)) (node (lf 102039) (lf 131283) (lf 102039) (lf 102039)) (node (lf 64868023) (lf 61921340) (lf 64868023) (lf 64868023))) (node (node (lf 40446092) (lf 15420057501768) (lf 40446092) (lf 40446092)) (node (lf 8471211551) (lf 8949634914874408) (lf 8471211551) (lf 8471211551)) (node (lf 17622443342040) (lf 6907425195051016) (lf 17622443342040) (lf 17622443342040)) (node (lf 208137) (lf 17623367602212) (lf 208137) (lf 208137)))) (node (node (node (lf 9710085) (lf 215393) (lf 17620149510192) (lf 9710085)) (node (lf 31321313929) (lf 15418165084218) (lf 31321313929) (lf 31321313929)) (node (lf 5912387943877872708) (lf 24995993658) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29153899) (lf 8174887770284044) (lf 29153899) (lf 29153899))) (node (node (lf 44906123) (lf 26222862400) (lf 44906123) (lf 44906123)) (node (lf 50684585) (lf 7893826718952472) (lf 50684585) (lf 50684585)) (node (lf 28105872017) (lf 30096277580) (lf 28105872017) (lf 28105872017)) (node (lf 32409246441) (lf 31181557796) (lf 32409246441) (lf 32409246441))) (node (node (lf 109205) (lf 28505369654) (lf 109205) (lf 109205)) (node (lf 7664849433) (lf 7260783699850270) (lf 7664849433) (lf 7664849433)) (node (lf 15422343712920) (lf 15348110221354) (lf 15422343712920) (lf 15422343712920)) (node (lf 65922747) (lf 32005741676) (lf 65922747) (lf 65922747))) (node (node (lf 18979) (lf 15420862808142) (lf 18979) (lf 18979)) (node (lf 34275686071) (lf 22580074536) (lf 34275686071) (lf 34275686071)) (node (lf 118435) (lf 6697143594672136) (lf 118435) (lf 118435)) (node (lf 213279) (lf 8316178505166886) (lf 213279) (lf 213279)))) (node (node (node (lf 18616839) (lf 207215) (lf 34408003640) (lf 18616839)) (node (lf 28598827) (lf 16519555768392) (lf 28598827) (lf 28598827)) (node (lf 8177645701662856) (lf 13769696645184) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 57965) (lf 14312462645260) (lf 57965) (lf 57965))) (node (node (lf 38084231) (lf 13421544225816) (lf 38084231) (lf 38084231)) (node (lf 49114803) (lf 8457463871340568) (lf 49114803) (lf 49114803)) (node (lf 108227) (lf 16522770702432) (lf 108227) (lf 108227)) (node (lf 34557252273) (lf 26351274026) (lf 34557252273) (lf 34557252273))) (node (node (lf 6414433838244998) (lf 28502946851) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50688665) (lf 8950595645378590) (lf 50688665) (lf 50688665)) (node (lf 114331) (lf 31730751548) (lf 114331) (lf 114331)) (node (lf 34560931567) (lf 8174478674646052) (lf 34560931567) (lf 34560931567))) (node (node (lf 10351220159693830) (lf 34142485624) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 21998972991544) (lf 7894105623393334) (lf 21998972991544) (lf 21998972991544)) (node (lf 26511909) (lf 8177086256685064) (lf 26511909) (lf 26511909)) (node (lf 198961) (lf 8315629286219818) (lf 198961) (lf 198961)))) (node (node (node (lf 9293627404848132) (lf 221561) (lf 16245742149692) (lf 9293627404848132)) (node (lf 28604941) (lf 55648376) (lf 28604941) (lf 28604941)) (node (lf 5984585725245949964) (lf 15418964099136) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 12886153900117070) (lf 23659569166) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 28089588361) (lf 12528863702046) (lf 28089588361) (lf 28089588361)) (node (lf 64320149) (lf 15421656842264) (lf 64320149) (lf 64320149)) (node (lf 60999) (lf 58548272) (lf 60999) (lf 60999)) (node (lf 25579782202468) (lf 32795322416) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 14868143220872) (lf 15418957791267) (lf 14868143220872) (lf 14868143220872)) (node (lf 17205419664554) (lf 6556822717099048) (lf 17205419664554) (lf 17205419664554)) (node (lf 48719) (lf 9638996088840) (lf 48719) (lf 48719)) (node (lf 34560655552) (lf 13078728570916) (lf 34560655552) (lf 34560655552))) (node (node (lf 14103629349) (lf 12803066852382) (lf 14103629349) (lf 14103629349)) (node (lf 36419) (lf 28501907510) (lf 36419) (lf 36419)) (node (lf 62771943) (lf 27954028556) (lf 62771943) (lf 62771943)) (node (lf 219457) (lf 34404333610) (lf 219457) (lf 219457))))) (node (node (node (node (lf 99975) (lf 216399) (lf 15966568216624) (lf 99975)) (node (lf 24876765863) (lf 13218604941366) (lf 24876765863) (lf 24876765863)) (node (lf 5876288089845695494) (lf 8457468434743354) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 6489413298764681256) (lf 6274519346467852) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7048439726935172) (lf 20438877720) (lf 8390129521055848) (lf 7048439726935172)) (node (lf 13080367549582) (lf 7048439709847576) (lf 13080367549582) (lf 13080367549582)) (node (lf 13040393805) (lf 8952250549977160) (lf 13040393805) (lf 13040393805)) (node (lf 15195757105) (lf 31714236436) (lf 15195757105) (lf 15195757105))) (node (node (lf 37050395140) (lf 13770111881256) (lf 37050395140) (lf 37050395140)) (node (lf 25683650199) (lf 6556821374921758) (lf 25683650199) (lf 25683650199)) (node (lf 25473609) (lf 14523474927652) (lf 25473609) (lf 25473609)) (node (lf 13237654830239800) (lf 31188373566) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 29568346252) (lf 27700010060) (lf 29568346252) (lf 29568346252)) (node (lf 25954186935) (lf 7894516061208616) (lf 25954186935) (lf 25954186935)) (node (lf 54885) (lf 6203875186985992) (lf 54885) (lf 54885)) (node (lf 208143) (lf 17624172911652) (lf 208143) (lf 208143)))) (node (node (node (lf 39129733) (lf 221537) (lf 8390122004863024) (lf 39129733)) (node (lf 8175441434724488) (lf 13769702936640) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31327621831) (lf 16521177391162) (lf 31327621831) (lf 31327621831)) (node (lf 65919723) (lf 17615845089292) (lf 65919723) (lf 65919723))) (node (node (lf 18427023725572) (lf 55648291) (lf 18427023725572) (lf 18427023725572)) (node (lf 63275697) (lf 12802243720216) (lf 63275697) (lf 63275697)) (node (lf 32405562057) (lf 34124394572) (lf 32405562057) (lf 32405562057)) (node (lf 34557255401) (lf 22860551206) (lf 34557255401) (lf 34557255401))) (node (node (lf 14430743) (lf 16518894641206) (lf 14430743) (lf 14430743)) (node (lf 16257413673) (lf 8949633572697118) (lf 16257413673) (lf 16257413673)) (node (lf 42571) (lf 34418283562) (lf 42571) (lf 42571)) (node (lf 30726717) (lf 67233908) (lf 30726717) (lf 30726717))) (node (node (lf 84643) (lf 30120429152) (lf 84643) (lf 84643)) (node (lf 50163359) (lf 16521172672552) (lf 50163359) (lf 50163359)) (node (lf 124611) (lf 8315624722817032) (lf 124611) (lf 124611)) (node (lf 198949) (lf 34403285030) (lf 198949) (lf 198949)))) (node (node (node (lf 43848327) (lf 216433) (lf 8319479455993912) (lf 43848327)) (node (lf 16012813) (lf 55648332) (lf 16012813) (lf 16012813)) (node (lf 20223499) (lf 15418957797440) (lf 20223499) (lf 20223499)) (node (lf 32274502884) (lf 16786373244940) (lf 32274502884) (lf 32274502884))) (node (node (lf 54338191) (lf 13216056901656) (lf 54338191) (lf 54338191)) (node (lf 63796915) (lf 14595412496408) (lf 63796915) (lf 63796915)) (node (lf 8600134121530564) (lf 15346759126024) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 9023792654438576) (lf 31988440106) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 9857674860046344) (lf 16517668303907) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 95803) (lf 21237897246) (lf 95803) (lf 95803)) (node (lf 128715) (lf 15968447276606) (lf 128715) (lf 128715)) (node (lf 34560925375) (lf 12116655366180) (lf 34560925375) (lf 34560925375))) (node (node (lf 44387975) (lf 12802261546008) (lf 44387975) (lf 44387975)) (node (lf 25954185905) (lf 13218587115574) (lf 25954185905) (lf 25954185905)) (node (lf 61196965) (lf 17623897135112) (lf 61196965) (lf 61196965)) (node (lf 210231) (lf 8315766725174314) (lf 210231) (lf 210231)))) (node (node (node (lf 27015844487) (lf 212349) (lf 16386402865212) (lf 27015844487)) (node (lf 62743211) (lf 17484849675360) (lf 62743211) (lf 62743211)) (node (lf 106063) (lf 14183076239432) (lf 106063) (lf 106063)) (node (lf 34288819943) (lf 5992632319232014) (lf 34288819943) (lf 34288819943))) (node (node (lf 14313150027912) (lf 13216058474526) (lf 14313150027912) (lf 14313150027912)) (node (lf 32797451412) (lf 8459662894612504) (lf 32797451412) (lf 32797451412)) (node (lf 111315) (lf 108092) (lf 111315) (lf 111315)) (node (lf 126583) (lf 31722100786) (lf 126583) (lf 126583))) (node (node (lf 15482395) (lf 16518473613347) (lf 15482395) (lf 15482395)) (node (lf 8809174868251802) (lf 7260510164118568) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114383) (lf 22315813896) (lf 114383) (lf 114383)) (node (lf 197891) (lf 16239836559396) (lf 197891) (lf 197891))) (node (node (lf 7661178377) (lf 15414406987806) (lf 7661178377) (lf 7661178377)) (node (lf 104131) (lf 14596225670198) (lf 104131) (lf 104131)) (node (lf 60657319) (lf 5851894561392652) (lf 60657319) (lf 60657319)) (node (lf 200005) (lf 8176266186360874) (lf 200005) (lf 200005))))) (node (node (node (node (lf 99987) (lf 214359) (lf 34405906480) (lf 99987)) (node (lf 23800924809) (lf 16517139849270) (lf 23800924809) (lf 23800924809)) (node (lf 60661447) (lf 14595421409338) (lf 60661447) (lf 60661447)) (node (lf 32407669417) (lf 8315212942824460) (lf 32407669417) (lf 32407669417))) (node (node (lf 11279883) (lf 26216570920) (lf 17624997095532) (lf 11279883)) (node (lf 16380783053966) (lf 8455814603886616) (lf 16380783053966) (lf 16380783053966)) (node (lf 15192072783) (lf 28508200012) (lf 15192072783) (lf 15192072783)) (node (lf 15195230801) (lf 22323153956) (lf 15195230801) (lf 15195230801))) (node (node (lf 55913107) (lf 26216558632) (lf 55913107) (lf 55913107)) (node (lf 8668436978558102) (lf 7260508821941278) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23368217) (lf 15972892200996) (lf 23368217) (lf 23368217)) (node (lf 13237654558650424) (lf 31726819396) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 10069198377858070) (lf 55674444) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50691767) (lf 13766463885352) (lf 50691767) (lf 50691767)) (node (lf 118501) (lf 17614501858312) (lf 118501) (lf 118501)) (node (lf 206101) (lf 6908253855309862) (lf 206101) (lf 206101)))) (node (node (node (lf 43326085) (lf 207203) (lf 16241715607602) (lf 43326085)) (node (lf 28079659) (lf 15418970390592) (lf 28079659) (lf 28079659)) (node (lf 31329723081) (lf 15418158792762) (lf 31329723081) (lf 31329723081)) (node (lf 62772939) (lf 7331012589678604) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 30115962976) (lf 73231) (lf 73231)) (node (lf 32392958609) (lf 8457051554477080) (lf 32392958609) (lf 32392958609)) (node (lf 16522794081480) (lf 17483255315534) (lf 16522794081480) (lf 16522794081480)) (node (lf 32409232049) (lf 31182082086) (lf 32409232049) (lf 32409232049))) (node (node (lf 41759383) (lf 13219146793018) (lf 41759383) (lf 41759383)) (node (lf 10985778093510680) (lf 7894514719031326) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 63003) (lf 16246162642992) (lf 63003) (lf 63003)) (node (lf 26129804081212) (lf 7329778860313636) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 84517) (lf 55658104) (lf 84517) (lf 84517)) (node (lf 8950050334534814) (lf 15415742873640) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 117349) (lf 8175436989231112) (lf 117349) (lf 117349)) (node (lf 208165) (lf 17623904999462) (lf 208165) (lf 208165)))) (node (node (node (lf 52240007) (lf 205173) (lf 16243326221372) (lf 52240007)) (node (lf 12864013) (lf 34129116236) (lf 12864013) (lf 12864013)) (node (lf 10891859525) (lf 7895481355115584) (lf 10891859525) (lf 10891859525)) (node (lf 63036132) (lf 17620140072972) (lf 63036132) (lf 63036132))) (node (node (lf 54337159) (lf 14182424550424) (lf 54337159) (lf 54337159)) (node (lf 8527424342803602) (lf 28494043160) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8600133718083732) (lf 34418266120) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 9023792384942256) (lf 24742228016) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 9857679021582344) (lf 26221277242) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8471209515) (lf 16521170051102) (lf 8471209515) (lf 8471209515)) (node (lf 113245) (lf 16386432490600) (lf 113245) (lf 113245)) (node (lf 9024755801373886) (lf 8315628480913444) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 48057991) (lf 14176651090968) (lf 48057991) (lf 48057991)) (node (lf 25953923248) (lf 8457467897872438) (lf 25953923248) (lf 25953923248)) (node (lf 64342725) (lf 8313288797461516) (lf 64342725) (lf 64342725)) (node (lf 198969) (lf 17616926699562) (lf 198969) (lf 198969)))) (node (node (node (lf 20573393541) (lf 219517) (lf 34421659708) (lf 20573393541)) (node (lf 50160271) (lf 5921852599843864) (lf 50160271) (lf 50160271)) (node (lf 6020685853485732878) (lf 26875041864) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66970351) (lf 11701385712654) (lf 66970351) (lf 66970351))) (node (node (lf 14317311563912) (lf 26213914654) (lf 14317311563912) (lf 14317311563912)) (node (lf 93751) (lf 8953343619162136) (lf 93751) (lf 93751)) (node (lf 111255) (lf 54568528) (lf 111255) (lf 111255)) (node (lf 31780407) (lf 27965562936) (lf 31780407) (lf 31780407))) (node (node (lf 95899) (lf 17480969944128) (lf 95899) (lf 95899)) (node (lf 33341) (lf 8949360036965416) (lf 33341) (lf 33341)) (node (lf 12391577405141072) (lf 35682312) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 208131) (lf 17617730436132) (lf 208131) (lf 208131))) (node (node (lf 6587435529) (lf 12529531120680) (lf 6587435529) (lf 6587435529)) (node (lf 5840188786643076100) (lf 28501930038) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16267923017) (lf 11288800413708) (lf 16267923017) (lf 16267923017)) (node (lf 209221) (lf 17623369175082) (lf 209221) (lf 209221)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f263df01a81793ebd10a3eb630b2b482f22bd827e295a14a86a8b1e1ec832a8c283258b8cad68b863db342a3418f5c74e78e63d38bd90c540ed10a40e89e98d0ce0e3858b793d6c7123d6a34187dc99a87d63cf29fa2dd26dc99a0928a4e26d63873748e318b1caea25b8a522c54f5b3d686f68b14fe7391a3868bb4fe33f98fe18bbcf428bb82b18bfd0661bda2fd8f2d11640bd0b240b42df2b9872a0b763c71a782c98f0ce8e8be8b058efc97a2c863bb2bd876a85663b728ea3b33028e398ebcaea8e845b722785b58eac72e1ef47430bc87418b6c9a22ae45b71d586e21b985b68b663a785080418e8c2961dba1498e7c1b2010639b25a891d8e5c2460b46393391a2dd8e2caf68e242df39182de851638f2848a228e2c736856638744291068bc631f3f48fde442906a3d690668c7833d8e0e2d209a906e0cf8f6b3f98f693edd0d23ed637f417a37b4348f498ddcad28d142df0b7a2dd8dcc23e010627789d833d8bfe2fe1e7636f43c90ee39f636b16286e18d9cfd23f7910a41a8f5a419833e29a8b058b2c7168b2a2f189be26e44163632bd8762856625f2bd8762897635f33e89118d6caf21d4834e2ad8eb58d5caf21d4a1498c1e3063d663533958e522de4f673d9a2fe1e8634f2bc8e5a1da8ec18d2c1aa245634726689b58d0c2768ab633f2b18ada3f4905643a87a22c28d4639f633b77e8792771633703382b98ccc296852632f26689ad8cad06a419616785982b18c9c26a8ab63232bc877a33f8ebd04dc83a289413304c800e04d631f2728b058c6cd0a3458b798c5c59e1b6631339286f639e630f16786e133bcce233b8b798c2c2da05080a608c62a32b8a2a18c1d10a41547432bd87420a5834d8a8cb06415910a3d691068a842432b8824186cc29286c63032b483258bfd06a3f762fb415a2f744291058bccae238287163a362ef08783258bac18e05d80418b9c2460c962e309283258b7cae2382872a3a362db1228b798b5c75a0a5a1598b4ca362c162cf3a3a2cb441a2c74428fd21e762c31c68ae6090cac6898a2aa43b89c643c905a2c14233090823201062bf2ba8ad22c762bb20c88998ade18e39e62b343c90ed8abcae61c282ee0cf62ab2b88e468988e8e8a9d0ee43c910d8a8c33e2798e8d8a7c7663ad629b09f82d18a5cbde3ac629339e8b06863e18e43b628f0a182d18a2c59e18f62873748e798a0d06a3d9627f38ca27b419906a43662771e7a2733d6a26f4428fd189ac286386863d899c7121969df9898ce4639e625f09fa15932fcaea32f625b2928ad626c625719c8a420ae4f830378bef3e090e23c44beb2fb8bea2896253396a24f3868eb5031c3722fb80c53f0d0da3efd06a3d44b2b2e88c490e6cba232c43830dd83990d7c35e0e0439b052848d057c15e2ae43970d78fbe3f090e24268f823dd839a0e58b2a00083813fed0523fe624b3e28f6d891cbd6309620b052a209890c83a01048031f6880188fca4a28940c703183c9867c08a867623b31a8cad0c4c3120c3804188dc7321b64eef3bb800988cc30e1b84f9f2ee8cad156cf9e156622f8888cb988acc6e32e4fa34388fa13d5c2ba3c3cf0e3d550bf02f8a25208c7e620850833fd909a42f4f8b4388f813bccef23e24f032ce8f02420622732aa22331b8c722ae4f9f3e090e23e7621f0a68645163c202163621b0bf86e1885cfa24388fbd884c7e60238bc6206620f2d88cad882cc761234f3f0d883993becefa3cf620731d8cb13e9cf864398fa5880c9fe19161ff30b832d87eca4a87dcad626d4f233c88ff34308ff187cc36e0238bc60e361ef3228162123507b3bc907a2ce4cbf2b38a462c64cb732d8b4232f61eb0d980a20e761e74428f59878cbde31161db396982d524d492876894624a94c9524e1da5278932524552319b865a19c9521553c66219d954d877c946302a119876d4aa52d893a52361d70268bd60e761d311c84622eb8c45873c1622ae61cb3728ba637a61c71a687d1870c15a2ae56d743390d23f64f0b5b596125a68c0e5a54f0743590da3c18f0a4028f5221989e20ad61bf435a1bb42c900986dcaea29489722c661b3066a1a95b5d6d65898c0a58856d73048c165b54c573668c533158b3e31461af0fa83d26c861ab0bc834985dcaee85d61a78698d4a351a0ad869e01634fa019868c6ea227ce623978b790c1c306010489322789f6224619f1f989aa2ef8821866c7e62f1825e2084c7b31f8c7a2ae619729682d530bc2f60be804130acc2e2ca8c29864c306059618f43c9059862c8a6236618722d892140ccf0a40c61831d8984185fc6a209482d5276c9e62768e8d85ecaea255a17720c891d85cc8322ba8956245616f3968eb985ac51e1b961673d6910a3d046df3a382df3d9906a44642cb0b789fe0b246db1b78ab61b661632f38c66335615f2e98c45856c30a0d36157290866638c61531c4a145853ca2227e811e09186a20b5614b0bc834d851c2760cf4aff28d8afd850c1460538ab9) (ReplayFast.packedGroup 6 0x94dc9be88485f994ccef6411652f3868eb594ac84a40e65272ea8819948c3aa14f64cf0ea8645887c3b688764cb9338e29925d03e925a4ca1fc8dd226f651f0ea84713bbceee3cc651b320848d945e27a2c364cf277885d932cc0a38f6497401903e302885e2778e39914c8a623d639b0eaa36716786358d7c08a206631f069a439875c70286bc3aa18d619b33388f585fc38a0e18821553c06e01d89b1442c29a43cc0b228950e72b38b15438c28e01050d3197a451433cac693250c32b6a3653c1cada8c74a3f28f8f0542cca5a93349e30bb89e1428c2ee925509b01fa199424c95a8d7507f2bba39941dc66e55350730f9a1ad163c36a163506b0fda1d5414ca4e85f4b0f2b68b0d165c36a16545930da8591166c36a166439f0d8839d0e9c3620e944830d984811ffc7da1ff48071f6880523ecade23e4b0b2b68b093a3cae23a343472b983450cecae60ce43432b983413a4cae23a44e8b2b88e89240cade24048f72b788f523fcade23f4a8341a8a813bfd06a3bf500f41a900d3c5d0c23c5504343990413fbd0e63fb4f374398f353dcd0e63dc501b42c901927ad0d227a503f43490cd400d0f2400501343c90113f3d10a40f4fc74428fc520bcfce20b504f3f390a1412cfce4244fff3f38ffd3cad0523ca4f1b4148f193ced09a3ce4b3b4388b393bbd0e23bb4b3b41c8b39411d07e2ce504341d8b392a0d04e2a0503f4118a81400d04a2a049eb40f89e93bfd04227a482f400882d002cefe002651337da43f39382ee90f650f2f583a30d883a1942c2760cfcae60cf4b032b68b01941c2f2940c27e0d34e972b88e95855cdfe85561532b9a1518a5caf28a564ab296a4a9896c99a89661b32bda1b186acaf686a616f2bca16d861caee86148131f98811207c7e62074dcf2688dcd086c9a6086438f0db838d0f2c3720f24b232ba8b212c7caea2c74b1b2ba8b192c5caea2c549bf26689bd26cc99a26c49bb26689b922ec7ee22e48171f98815206c7e620649172bb89152c9caea2c9448f0dd848d246caee24649132bb8911247caee24749232bb89213b0caf23b04eb32bc8eb13aecaf23ae45bf0de85bd0d5caf60d5434b2bd8349856caf6856434f2bd834d3adcaf23ad4ebf2bc8ebd90ec75a90e620b0dda20987bc37687b64ff05d817293ec04208c827a0b364f72b4a3bd0d6caf60d663a32bda3a1852caf685264f30bb870293164ef32da4eb3269e05939c8322578899938c8a62354aff28d8ada0aea37e2bf4f573d5906d937c1a6936c30a1d883532bd83518cccaf21dda331935cba637a8b5631262d32b18e4637da4c98a5ce168a5629f2b581760968321419cad60c9832a096823e407419b3058199407c172010500b2bb88322894f533f28f5d3d3d0fe3d2d06a40749af2bc8e5a8a742ab2b6a2d2419905e41a90d24368f4a921419b26680d229086760aa89e627782ba3d38f5242c906a40290da2188e3e1fc8dd226b418f063819a010648729086760348c1692164d309fa3b92c1cada2c164cf25d81160b38a1e22664cb28ca4c9913c66237f8e31278c26a91342ab2668a4219d8c163f08e3a27890d643690b241a900a3d488620aa87f208789b13f0ca4219d80d230582ba3f08e39932e42639e641b1a2a419931cae609a833d5b5d6d61e664c3087a34592fcc1638e64bb3f487a192dcc0e37d8e39401d0d240164b38df82a992bcf4a4348fda1e7648792182b992ac27e04582cd8fecae2393a3f9929ce3a43191074428ae24418e8d928e27a38e649f4429106926ce4e2b887223828e8d8a8e2a227289c61b763bf2baa3bd925ca3239387268a8634b2bd8832257a349924c662923cdfe38e624f2bd8776893648b22988e18fdcae68fd64872798e39920c82a219647f35690ce43490a991ec36e17a647317aa47217b4ef700290523bd644b1d7a4498e0cae68e0647709a82b1851cae61caa145901caf29016473021838d8d7c8328d7646f28782cd355ce3a3338d5643550233149e590afd10a40842ab0af89ca0aa646b8bd90a5919cfe21ea4d5735590af42c90ad912c59e91264630f69b55917de3a1e29e29916cfd21e96457256a175914c26e18483f60ae644f3928df690f62772b9a275912c68a89a642738c90ef90990ed911c70a09a879e89ca2ad910e2b23f56437396a43590fc7261b7cae21b7642b290a4298b3cae28b363733798b79098c2628dc643b2bd82960c2835990dc2fe8c3643333f8ee98f0cada2b18e468f0642f3b386821f1642b0ac8fc238c62531cb8aea3b3a251909d0f24326423167863b1b684e218dc6362888639907ceca1f146df1b7833d906c24a0a1a41729382d1904ca922a586e18b5caf68b5640f1bd879d902c19e07e64071d7a251900ca568e563ff0bf83258e5c2861a2a3958fecdf61c3a2cd8fdc33e89c87a58fce26e1e863ef167868a17b63eb2ba8ed28ef63e703f80e601062932b68a322b1a29187ec99a87e63e31d387bd3ecc60e1b08fb23f2d0f2)) (q (ReplayFast.packedGroup 6 0xa10c2fe0ca64c3290a4c2855680b12288b923dca7623d64c393082b19a8c8a633388e29a88e8990acdfe90a639f9f5a80a85282f20d4825a0a4a39da0fca922a586e58e1cdfe290a63e0bb8f62859903e087a385a0ec9763108899a0dccfe3af8eba27e8e162a489b28d18bbe8d4683322d8041a0bcc7222e682b2928899a09ceca1d487c9a08c07a02089b195ecad6096a579a07c19e07a681b0bc8329063e7d606368172e88469419cc2e419418f06383079f583560d482920c168138d08ebda03c1920678041a02cad6852a7d60bc89fe0a483520c889b20508082010433304080ea010431f0c78a960cc68073928e798bac2f286ca7d60d4a2ea0c763db3ada3da3ae68032568cfa36e672b23888ea22aa72a2004c9328d8b052bfc9422b18a362b68afe0ac804e212885640e8a6e26588d632490463be82299ffceca3ad4f7f0d78c224128f7d9fece4e9ce67f703a8c2d9fcc30a0d467ef27f8a1e22567eb21081a22456793046a7919f9ce0a8f0501f05d901d9f8c97607f653f0c0a53d9f7c28a8e267db38c90ee3a067d70a2a1499f4c2f20c967cf89f8b059f2cc229f1c0de9f0cf1a42367bf396a38e3ad67bb2ab8eb995ac29295a619b25188a620aa1999edc1a60d467b328e95ad983cece98367af0698355983e60e2c789fa27fa3593bfcefe38e660f2a58a921d4a60e1d48eb59eaca5225c8b259e9cc9a3928e7d9e8c1c20d4679f1d387c9942c2ee1c7a16709da166942679b123851e3958ec19e5cca639f67933108976224678f27f8b1d7e9dfa69e4a78e7e284d270a679312484be12e9c359e3c4a21299c557e9dfa67ab9bf612b9e8d7e9dfa66fc84c67a5678b12484c212e9fd180ec4a212aa0317e9c49a1259bfd71ae03a71a84ae7e9678328ca7819e1ca662c1678329095dd21bc87e21b8a25662cd1e14d55e75798a36662677f12884ba7ea673b9ce8b019decdf637f94459ddc26e0ac677337d8dfe600676f8ca8b019dace3289ee27a2c06767290903e8de8e3a27982b19d8c9622c8675f29a8a661b7636b1eca36990ac26e90a675b2948b1d9d5e3d2926675320c895a226674f1c48276430879d9d2c2fe9b1674718d85ce11866d39b48b059d0c80e096a2599c1e706222673f167a4119ced10641567378ac8e79947c55e947673305580419cbc1c2248672b2ce8fe99c9cc763e767232588d0236e671f386a6f99c6c73a9c5ccfe3ae67132a38b159c3cdd240fa1559c2e5ce415670701d88219c0c7ee2ae66ff2f08de99beccfe3af66f73b2873a9bcccfe85b66ef15b87321f066eb28883590efc4860ef804118ec68218e66e7345a3518a2c9fe27e872e8a266e33ee8fb68a0a3cf444a3cd9b7c2ee1c98e4e8a866db37d8e3120bc3aa119400b20b80099b5cc6a2de66d389ea1559b3c74e3ad66cb3918df63a387029ad463b1cb859e18e87c19b1ce5a1b866c319d8c0e38f66bf12286e59aed05e8de90563eb826e0ac82ba08780ce17b8472162839218466b715787c1989c2ee9894d133ff8f7d341cd123418b799accbb620666af32d9e1d97dc27697d66ab43a8e719a9c8e29a8cf4a446669f3928fcd9a2d03e40189ea38e8866099864e9a24eff3bf90d93dacf6a437669b8ca8b059a5c6a20b266933968ec19a3e6220cb668b03382d99a1c832244668303c82820b364cb40f900693265fb326a5fa235667f04582c999ec8a63f3667727e8a220b36673020881599bca220b4666b20aa45106ec1b206e8041999ce267816663305a49141fcd0241f665f0eb80c9996c1120b2665704482d9994c9f628782d5957ce0a957664f2f18821992c5e687285f9991d02e418664324ba45198fc71e0bba50993ec28293e663b2fd8e2998dc8322616633286892198bc7760d3662b40b91163a566271c9a4c5988c082206661f34089118f2c8f68f28e89986c14205e66170be8179984cad20ca660f288834d982c96e981cad22948b19980c29686a65ff238a5fb29d8e71177c5de0c963878e1a34597dc2ee95065e33918df697865f31dea5ef3968eb504dc0b604d65eb3918e89979c9e638c65e33338e89977c68693365db29d8e89975ca7e3a365d38508179973e1e68bda3cf8f3a145972ce1a1dc8eb5439ca4643965c722c8ce624465c305286d996fce4696ecdf63a265b78b7a3d285565b30c2835996bc06e04965ab2d58de9954c28e95465a737d8e8d930cdd2930490f31e890e22e648f199a48d968c832245659f2ef8821966c26e19982b9965cdf68f05043307904242250e30a690e1964c1ae246658f06b81f9962d0562c165873408919960e2fa2c165732ad8ec195be1b2074817205da56d94ee53a86a50b786c8ad695c503323d8d4e40c90b595fc25e37a657b05d833195dcad287f65738a78322074817295be1aa95ac28a01065671c0a56337da55f3918e8d956ca362c3655727fa1a9954c5a2086654f2ef8819952ca3e38e65472b48b19950ce4e1c786dd94fc28a086653b05f88f9) (ReplayFast.packedGroup 6 0x2bc8aee6318aea638857207898ea24f9a01284e96258f8a122bc8aee6318aea6388a9e2a19a5a15c98ea24f9a020788329284d63e6848702a588aee2a78a9a2bd8a1213e84f613886e66719a6a6929a521c99a6e59d8da623c9a65284d63e1c0a9622a78a9a2bd99a6284962a58c86e2a5c9ab1284c7022848a16191a97219259a758f8702a588a122858a8627c8726669a30e191864a17185ca8d19825669c72a1c08a9e2a6962a1b984ee66997be15c942d669c72a2bba9265ec563f684870215a99a667299ce693963e1c9872a50a563f1c099ce693856e1578aee2bd99d613ba24a581963e59299e633387ba69599ba6a459e72bb8af658fa92259259cb6699a1267299cf13899d5672c56a1c08af269399ca51a871e51159cb2bc8af64fe59a76698a9e2a687021b984e28c3856a2bc9a2251187ba6ac59a72a78a9a1c086e613884ee8c3856e157856a2bba65e1ca9a3e6859a425bb99e667383ee0f583f266999caa529a05690ccce50f59bb0fb83d60fc99ba690a94a6af665f2bb8af6997a24a58f665f2bda24aa499649892da3e6acd9e618299cd68fc7ba6885a132a78a9a1c0847a1b999f268f84a212c84ae670d9ca670a8926845a5b2bc9489694caee2bd872659d8cce5a05a4b2bb8af260d98225128572a49982d68fc7022848a160f3855e6ac9629689d9c212b99f166fc23a01059b701fa96941ac37a0dd86e90d8c36241a44532838a16997442f0f38456114842e10e99ce67299a668183620148b8e41aa24a0d759afa5086e166ad9aa3679a5a69283da66f59ab66b9a2668f83f666a59af69499ae0f799b5694c3da1039a51a60c0ae0486973171a9716aac85a5025a876a19a4a12e9aa9a5fd0c21e9697b0dd848e2d9804168ec49268e6977a419aaa69b84a269269732a78a860c9696f00e801e05e696b2f0838da24c07ea246967052848e01f8b420e35ab3933962a1a19609180dab21809a85a58c782a43695f2eba95b01f838da55c5161ba69533708599a53c2ee931694b2eb844ea51c0720e3694313986e9180ca122bc8a162bd8601a4dc8f251d4b2b3608b29a43caea2bca9350f1cb5a0f180412f9cbe60f2562b2bc8af658aa942a459687a439685a50d62a2bc8af658c97c6a4fc7265e3693b02b83c9a4dcede68869331ed9a21a3ac5c21b85a4f2848a16a3a59b3a4c9a4e66c83da68c6933a4c83d20f999a9a4cd9ae0ff9a25858c8f2858630f2a78a9a8c3692f02580dd97dce0a97d692b892a8f9a49ccce68569233339acda47cac69b7562b2bd962aa46c71a1c5870e58b562b2bc8af658a97aa1c2964d58acaf22bd87061c4966d582caf22bd960a2bc8af658a960e1c9973958acaf22bd870a1c39629a45c72a1c89651a44c09aa3d690f1c79835180c77e13c8641164c6be1808591a42c09a0e869072bc8aea3b8690334da8ff2f38c21a3ec0a2a3d560b5c0960a1c6971da3dcbda0e768f305081c520bc68620b68ef0288bd60e768eb1a086455c9d72e5c9892e5c868e70e7a8e3308a8df4128f91a36ca562c75b57100840e6d54f2317a89aa179416f01687fe3c8816da35cbba32e68d31d2a7b5a33c82a24d88f9a32d33e4cd8041651c1c290e590f15a87bd149ca223ac85263ad4cf333c98fa24d994563bc94a63b58f724c893a63d58ef24f894e63b4cf324b894264341d72448922075898d20fccf220f8911082c11642c82ce30e8a1e208888d054c20a0548041a31ca2e2c34e3737f8c1638d68c328e8c0a932662b333a19a382a6298a7c24a2b58a4e26ca3462efa29e0c88172206811693e82cda2fdc567ab84da80c60a782aa012350a0a55d2cc0e3029749a2ede5e7768d4279568b709289b1a2ccb662d28cb16dfdb7e7b49e820fb9b216dfdb7e0f584066cd5b7f6df83da7d6506342b9061a1cc5821f25b2f6cb84020fa84166c35b2fa1c840e0f79b2da2be8aea2ca03da1ce8726c468b37b184d271b68afa2b9ef612f9cb1a2bc4ba1319c15a2ac06e04b688ba229ea671284d27f7688ba2284ae1289c15a22e88a7bd420f17e820e16f687fa2aa87e70d84aa6ff687f12da87da2adca67bb84a67f468a7a2984ae1349ea1a29dc3e1289c0da28c1ce0788915a27ca32252a7699adc69a9ad5fff83c9ffe1289f1da26cbf600b801e1f9923a48f81222258c0a48b6897a25a89a7be84ca7b7689b12e84c282f68977aca042135a021a24cbba0e3688f9da9219928c662928688b72c84a67f76887302a0f1a20dbca1289bc1a1fc4da7a5687b1af9db5a1de27a38e68730fd9e71928ca32303a4a22c1686f2b38a462c7686b28c8b058c8c9fa8c86867310a751a18c9fe1d2a149a17cac22c0685b2b0894a2c043b314c83b2227685702189bda14cad68cb675f09d8dfe28c872a9d7a70b9c28b05945c2fe0cb4eef013a4c60d08a720ba82e602589ea08a87de3bb64c340fa37a9304bff28c894e945a3b1184c3620da86112bfcbfe2bf684f2b5a3fda12cf3a08a684729082b1))) (q (q (ReplayFast.packedGroup 6 0xed8471a9dc5521e9643f09aa43da46e67281f88155eac7121c297a966ce91a66c966da9cc79a9108e758aeca52255a2b9a9bcdd2a63970da9ae47e38e6a678c68ec1a95e1e68bdaa55a98c71a89d8a7e8b3616709b82b28598f4229fa2f68b764471bca445a97cdd2a6397998fdc2ee1c2a3f5a96cdfe09a867243190ca436a1e63eba2b23efa4c618399f629f858a0878e7237485f5441cdf61c687a68fd8fd229f9105a95c71aa94e5a629fa4c5a93c7568d9689f2b48a46a276a4b290867238e50ef43b8e71a6bc8a620aa9ada91c37695d814a0106a4330d8c3e8d46a3f33f877214f6a3b2588d022c689f62476a377afa03a7e769c737f8df65f16083091a9c581fc2560c75d037459cf61289d01662cb5e0dd8b6a6625faf7eb9fe282086ba82f5faf81f9fd21ac9fad81fc6be1ada07da8cc7ea2678a2585fe17e11d606ba8ca06a361a075a8ccd9a363a061a8bda22293a54ea7064fb27fa4f9a8ac5aaa876a2727b8a0a0b36a232d08b523136a1f09e8219a86c9ee28282d199bc9fa99b43c70f183c9a85c2820326a132a48ab60c86a0f8478a5a045817693f8b4e2d78822312a7eda82c57225aa58da81c37a0dc864191bc9f691b6a0320e80c9847c1168479a3966cc70a66c69ff226888e2ea8821a7ec0a601a8129a7dc2466888ad6293a9c22ef881aa08831da7cc2fa09186a28f782c926bc76626ba4329a469eba7a89d5a7bc2f60de85be2db8c2da7aca5a688824a21a82cd531c94a24c94c5355cdf63554c97094a9dd1fdc94632587f62354e2f38b89c638f69e7340a6859a7c2ee9a769e30a181121a582d9933c77238682861a5a4cd478c70a1bd91e1a77c6a299669db17e85e637285bda75c17a0c869d306da185478e7a64408fe2a6a51df47791e201069cf1c2871250a40f70a080f60b369cb0bfa2e5a71c11e9a569c3092a1f5a6fc2461a882d19e3c3520d58a969e369bb2b582fea6dc25e0c965a3257a5a1a6ccd0285d69af37d8e4e333a3c9a6ac6f2154879940cd5e256b95d23268c0a25188a620a9031a69ca522558b19a02c2fe0ca86e605ca809a68c48605e699f374a98f2b4a98da66c96686fa99727d8b1986fc1ae346891d217e34626a8dd21fc8e3e86f885da64cad237494e2a63ca46097a345a62c9662c689f627f89162ac8349928c292081804154bcc0e302952d66cc7061c3964d66ad9aa66c4e371988e35869cdfe92860a7869a0a59e9caca9e9679b055a7999b0ca429b063b328ba3b10f1c3720f169171c5a91533cd8ee33c58f724f98f56d5c40a6d5698731da8d59efc76a9ef603b124a039579e782579648f290a48d966ca4296659cf2b499cd207cbbe2076977391a2f19ecca429ec628b1a0a28990dc75e90d662f0a5a62d424caf2424697309fa389a5acad286d49ab29189a9a50ce4e1c3a5a58a8ce461c6a2a1a0cc91e2468842a0c59e7167838a0e199e5a4cc57aa49ceca1f0623f3858e0e8d48cee3ae49d7266a23d243e1e62b98e4a8ab82ee2758fcd056caba056890d909cdf6909a261a48c5fa1798dca37a69070c28349a2dc7e62b5a89f09789b19edc6f69e9633b8ce87861e29dbd234e09671d88d2822676f0bca7b59d5c2f2a3466c707d81ea046897d698c7e61fa8b5a2d28a4a698665f7fda056125a0dd8e1c7e6688801e2db8b4a091a65a0e38dea17e630f15da24b1cc87bd84ccc0e84c611f2d68b4a3139a123125b379db90fd6b4caca39c8a76238816a0c75acf3298c9e4d25ac70bf873a9b15abf1a787bd6acd10e8ac8e716a5c9329a85a232b59a216a4c7269585a771c087bd69bca462b3a32d69ac7ee1fa896606b8915699c7e61fa8b5a2d28a5225c9a63222888e0468c49697c7e66885a5b3998ab9695c2460c75a53846a05234ba11d693cdf69fe5a4b10f838d690cab60c95a3f2b0a89d684c97668550736cb9a1241c9e820ff9b3568ec7e61fa8a5a2255a331c98e8e68ac9e60cf5a2715e87d10dfc37ea1f84d6a2946cf1b38ab94cbd63e1f253074cb892e25093054cbd32e24d9301688ca4ea2d5a171f987ea0458a5a223420b2968209684db2e6da9eba0f69f45681c442a575a032b589b167dc672a1159e718d83b60ee831222786e1065c19622d8915673c9662c84e833308bf636b49ab2b389b1207c9aa2074e7739d8a663a059cb2b4a8d9671c71e199a385670ca6629fa38166eca429d5a48d669d63e1ef58c363099a669884ba68a59a71259a39630da7668c84a2697563f1cca20958ac00e008817933ac0822a6cbb62084a8733d8cea2de4a1331d8cb9180c8f25ec442f10b963e13999d667c84ae58a442f58f84e61578566a5d8566157963e1408af22ba8ee66b38aea2bc855e159842e1108ee6669963e1398a862848546a588aee2a78a9a6309ac63899ad217486ea18059a710b855e159a9066a558c36398cce630563f28499f52a1ca1267da9322a1562b67584b212899c12a1ca122a184e667d4a872a19a266754a87a589a5a) (ReplayFast.packedGroup 6 0x92aceca9e7642b1a687bd69dc69a69d62eb1d387c5636c73a97b589b22888a638d97ed60bc74ea4c505358196fe42896dd38dc95aa794d0b3b2873a1f0446f11b8d0a63a98da091a5062b0989a60b97be37f8a322c0905e40f905238c864e38da299626c942626a4aa52058eb091827e86aa3c60c790b7072806a9864d0b11b8d0a932846e34298da8ba989a52089424bd92f20bc8eea32d8ca663390b684a582f8b598ea60b62eb11b8d0a636959e8ba97be90aa4cb09798cd90aca322b08b06417903e8558dd287e98cd8dcc5fa693c07e05e58eb28c87021dd9a4e63a62eb11b829634298da28c82f298ba14a63a87029654d0b34299868ba8a322b0825e09593764de991a25094da2c0818e41587021d4a34b8bda56266562eb8d28a322b082f20c98ad64dd937a64689425368b028ba90561c087528bda55e665634b1d082f25fe8ad60c94d0b3429987661a1db0978ad69f458473919845342cd0a097a1d9342cd0a374a1fa876e756536538b0bca1da8524d0b1d08d0a4e261db0d48142928538b1d082f20c9821e09795e25fe866690a4d0b28c8a8e2b595e25fea156436a32aa17892e536a34a65d463b225a636224446f342863a6368a322b0905211b97be0a1938a62689422c098ce4179a222b58a4e092aa2e1fc954e93282d630586965cc538b4e298ea4148e4628c8ac22c1905a86be2b2611538b0a18af2386a9ea633446f18e8d0a4148eea6368a322b0968237f938a626846e25098ea853c72a391a739414e14e38dca4e633446f28c8ac262689422c0905e40f90568798dfe38d8e3238a9732633864e2fd9a22a8ba212042846e414852698fa1d94e2cd0a18e98da5a08a5a853938a9d798e9853cdd2a7098cd4e2cd0a18e8eea6368ac25a098ce2668ad60918af22968dfe6368a322c19056417a1e640fa63e9138e3238a982e5cc864e2fd82fe396a14e047a65299f889a2ae8eb22418985342c63a342959d4bbcac2250aa95342c63a5a098da3ba8ac2aa2905e415a1e64bb97be8de903e3428dd26338ad6097a1f6292989a92197321a197a1342cac2aa2905e415a1e64bb97be8de903e8bd92f64bca1ae63a8e1a90d938a60b989aa53a48663387025cc8ad60978ebe3ad868694d8d0a3458e528dc61af28c8df6428a56238c982e1c0864e19d859e86b97314e2cac2aa2905e415a1e64bb97be4bd92f2386a43660ba94e6338702097a25a3af8eb6202a6e54bbe37a40f826a28c8ada4bb8dfe199a59a855a70a98fa4763bb98ce37498ea60b821e1c0a1f6484c9fa97b463b18e938a4846ae7045a3c7091a3c5484d21648482461a7831e0b2806a59a96bdab8c8be3f36aaf38687460a186920c782ca0b4aa87296aa854e2c2461a7831e0b2a66e4e28286906a396296a28aaa18746aab9985aa1c06a1ef864607684325dec0ae04a538b091831e1a782ca01a977a3b587d2076aa864e2577b091831e1a782ca01a977a4e2d38e4e2998659ac24659a67cf329a65d5deca32aaf82460c7869e0b2806a2b28b06415a1e65dea63e518a67ea7d986d5dec24649a926e5fe966b293a9f68b880f630b463b18e951a5de966a59256db37da7cd59ad6ca1a0966a3b596da37d8a428f087021f1566b2908aca2c1966a4166adf1be9df5ab6cad65e8566b8aca43659a8e4a1a08aca5af8ad609797a237498455ded6ca5468aca09b86662908b0641796be40f8ad6097a156923a4c23748a4a5e8869a3c2463b18e977a1a0aa9e5396ad7246892220c898d5ded77a57b5807825a0fe1eca0bd5ded8061998dfe09a8a42ab6aad661ea63e1c78f6240fa37a3ed8e32923a59a1838616374858a0fd85ee1a69779ab6c25e6616ad7a6e9985ab4c32e39682fe2668af22b58aba32288ba05ea82234689fa9a46acf8bda561873caf2396a1ce1b96acb1fc89bdab1cca639d66cb1be9e1d4abcca66b4463b4ab868228c8aca2c19056417a2f68de863a087825e578826a91d82ae19d80ce5dbaac63b5a6ca6656ac71a08746157a7470eaa74518ec63aab0c682aa752b319d9e0518ecaca53692b23b5863a518a6de53d52b31a08ad65e88dd22b28a322c1905a8ac92b239298473298e710eec3ba85757a3ab0a3454ace43651852af2b28a322c1905e8de903e4169012415a1e65e88dfe09da63eab18ad6a6e957e4ac92ae855a48e199a4c23758dda2928afe6116ac72b28a322c1905687997a298fa2f68e495e237f8cb62b28a322c1905e8de903e4158fae9238666665986e329873a9d29e06162869a434976d5e8ccb63299e1e1be97a2a6e97f9ab0ca4a94d6abf1ce82fe39686e6091869e99b87be13ba691aaee21226f6a0f296811603daa0e0b36ab70db85e5aacc9425276aaf2b0986e9b79995aaacdd2aa9ca4ea706aa303b8891aa7c73e643651f1a3a51daa6ca420ae8e3a0338bf611c6a9721588e9aa4d9c23a36a8f0e285f9aa2cac23246a8753da75e50f67fb25087269fe6a831a385768ea6a7f91da37e3246a7b)) (q (ReplayFast.packedGroup 6 0xa0d409f09d8dfe28c8ac2aa286669c29056417a1e640fa63e923a1562fd8dd2a6c809e184a84e6138fc25c746136488fc25dd409f28c8dfeaa2905e40fa15637486669238bf6a6c82768de82ba415a1e698f8ada3b2809e1609a1a77887ca27a84161ce884a5c1409f3b2aa8a417903e8558dd2199827628ca37a0aea47637f90563eb86128798ac29c28ada3bba4be1c0a1f627ea6f9002c13611b800a02793a2160a4aa5478ac21f08ca6391951239ca84e43aa49e54047c3374a1fa54442eb1cea16d027c09e25d858228c8ac20ba87c2374a1fa598a6e643a90fe8bda32a926a85e5b1892e30e96b51f0ca322b0a15643290da8aca32aa17892e1f08c3a611a6e659b4c3b3b28cfa4248c3aa0047c39b9965d0bac31e05c81761608a328ffa84e2a3a71a48292065b182eaa17892e38d96b50bace4625d8dfe415905e8bd903e9578e8a92387023308bf69048db216a8ceaaa88041027ca322b0a6d2374a1fa4fa400b027800a2b087c255c82ea374a1fa2f4c7de57aa5ce43a42eb2b0800a1f095720ba8a322b0a44ea17892e5768bd2198aa0a0469545913d056416a2f68aca3929b9958555cc58292a4bd337f8a322b08e3243290da8aca32aa17892e1f78ad6292a8b60c98ab29b995711f7e6e655d47c30028dfe28c8ac28ffa84e2a3a71a57a872a391a73a24b8e3657442eb8e48e460b9e1ae443409f002809e374a1fa4f0409f027800a28c8ac20b9a58a879a2f68e4a63e56142e728c8ac22c18dfe28c9056417a1e640f8e32913864e98f982e549409f0028a322b0a6f62c190568bda3924f4400b09d884637f8a322b08adaaa286669c29056416905e3eb901240fa37a184a48e855a59a91d8bf637480ce013a1fa92f858225d81fe1f0889205a8a7229e82e60ba87f2236903a24b87de2f4809e00269b315ea9b192fca32199905e8dea4769668dfe09d90563eb8612879a63e2b68eee1c094e292f9459a6cc69a9ae64bf3b2a6f153fe4be53f69270ea85319feeace43a623f2b090a255d589b443a5610ecc95aa6c41370ec846e6268ad628c813688fa3feab08ac258d9b3658b623f11b83b204d989a4f6a9262b5868294d8dd23798de29fea23da49e6364f7623f98daaee88f63371d1a92588fd66e47991ea1d1ab0504dd89a2b5899a9d08a4a87e8dd288f85828ff89760c7832605c8a9e0bdaac228c8ac258b91de04da6e588fd89a896a1fa3788de63748a4aa2d93da98da23e8cd93de9fece4eaba633798daaee59b50533b28cee36d887636b43b311b989a2b58a320ec85828ff83260b8a336414aac2968cac2554954a6cdc9426cda6e5414cac2aa29056879a4c61c087be1f286821a68eca41482aa5e4a6265f663372b583262a782e28ff858228ca1fa25d8dd21f0aac28cd557395e91a655c9066068a5a18cdca4aa2da57a2668a322b0954a4688e4a419a71e04dc0ee20e90f607e889a40faa9604d47c309aaa8a415905e879a37a931833a1c0817e1ef81fa193a3350ecc46e6268a320eca9e698d87c2ac28df62b093b69fe93adac2c73e2b5868294d8de237993d244c912aac1ceca3868cee3af6a972fd8dee38a47c32b5868294d8dd298d8a322b0aa8a415905e8bd903e1f08df69b7a56238c8e2a1c086762fdaa951f0c73e2b5868294d8de2379a636aa290568798ac215b826a1f08eca46694a6465946a0aa82ee509833a05f83aa2a1853d880c9fa88069e72b0a9e69b7a84e50a65c39708179a79d4463b2874e4509146a0d43b36268a4a87ea25aa2d8de637883b288fa9e698d8a322b08b069b790568bda5621c093ae37d8a323748ac22c1905e40f8e2a2fd8e329b7a6361a08676aa5d40215b83aa20b85d218d69e72b08a322c1905a8aca63651aa6e7392a71d90ac2f6954623f1a0874688f43b3626a25a87e8de23798dd2292a8b69d08ad628c8ac22c1905e40fa42a37da6de38c942a0bf832e4ea8df62b08a322c190568bdaa9219d870245093fe15e8a86a6883b21b9642b2b08a322c1905e40f8dd2511a42a1938e3237b8eca1d3a6f990ac74e88fcecaa4ca1f2179837a33ba23e3af589b28c8ac2626a42a5a3964225086822c090568bda6e6160a41e1efa5665b166e728c8ac22508b02416a2b298d9662932a9e65b1642b6268a322b0aa969b9858290aaafe1a087be1c0a562446a32aaa2a85eac0c94256b6aff428979990acdf628caafa5f3955a09aa3c23f0870290a96f19b9ea96abf8ac29b96aff98d9435aa5ea96160aac292a9801aa5ea9650d6afb1a0a3a99c6ca923b2a719626ea966266af79588e46abce2a69c76aef392aaeb1bea291aa5c6821cfa9eb15b87bd907c74690769e7393a71f1bea7959b9e6de516665324b94c198dc6821cb82fe167a4121b685e60cba5ef0529a4d932c7463b2a71d626cac250d8582626892e59097ee92a98029b7a4ca5e64c3b30e8db622c8cb9932e3fe2a38e35626d4360c7816a25d858228c8ac22c0905a4049e1677384ca62688e1) (ReplayFast.packedGroup 6 0x9796c66a893e92f4cbd22b0825e59891a692657f309795112f4d7f2160825e92a96c5218c8622f497f155cca4aa194bd355c8582abe486321895722f497f309793e95aed7f2416557309796412f4cac2097868269d8702958910e8aca6e6598486321893fa93293d9218c25e16096c6218964128fcc1628f42af09796b9027c00a11b809e2f482ad470c92ea174bd3087a1662f491c29bda75e4f451c3095823a097821e8598a322b08dfe1609aa257a872a391a73a249894224b95ae57491c24718c3b20c819630e80412f4c21e8598bd209793c12f4c21e8598ac209795722f4623f8ac87dd859c276aa286668dfa8450abc09e00282ae11b4bf392382b60fd86150abc38609d821e19982ae097a8468dea3369bd998d0efc72a85942af0878666290825e9429869027c00a11b809e0ef82ae2fc5aa33b2873aa1c4bf309795590efc46e002809e0ab8bf21a083bd43bd0ee38c43bf1cb825e08e825616786da18d837647183bd342c14a05e4c3b06880ee07e4bf30ab825e932a23e57a42af0ab8a32087aa8a417a37a91d86761938bf209796f215e8d0a600a7728f0870264394352fcea8a28c821e417a37a91d8676193872e097823a095859e1b686368e6837648c83bd0abca32087aa8a417a37a91d867619390568798ac20ab8bf2097aafd2fcc25e600979a5bca4f2a4c42afaa28a32087826a417a37a0ab80ce91d867619390568bd8bf237daa929448702097970e15ba7452fcea8a28c821e09a905e8de82ae033a47619d864e415a1e6097a4ca5dd987615ea94e1c0a745027c00a027838709795dd027c00a11b825608e825e0e1809e5fd859e1cb86da18d83764dc83bd20dc8360f08cf62fc4387097838693297f50e1c25e61a89e2663409f1a097f5002c46e002809e30e95168a983869bd96d10e1ce4609b8dfe0e18dd26a896ba1a6a1fa5878fc25a443872b2838685562a7599a2a65b48eca59986fa78a62a709ba49a1c8911240fa2a6923a1561a68dd258796ba305a1fa5a44c3b027800a11b8c3a8daa84e57763cf25a89198dae6f6199827637fa36a8f3872a8e48e46444a5b63ed8dd2183858a17da49e535a51f2b5a4bf87eaab9927c732a1c644f2ec8de98f3e84e663636b19982fe09d8dfe8ffa84e2a4998e1caa3924448fb68a9a36a18363373d8a3cd8a9c66637f903e3eda156611c60e374858a17b51cb7f79faa12e9ea530ecc3a55ea5f657d874e3b291ca473a8365774c3b611a2a6620a392391a5b64448dd240f986a9238ad65e8a1fa1a68c398a9c74e3b2a87251758478a9a5f661162a73b2874e1c786fa83058471c782761998a422b28dfe32986fa9b9a7da43a8dd23eb998e18396472b5a1fa26f858a88485f5027c00a11b809e59198461cb859e86be4128ff5aa3374aada5ae58471a098464fb5a932b58ab9611caca59985828cd87be5b48702abd409f002809e557846e1a0984698d872e69dc5821ef58471a0957a61195f68cd85824f158473928aca1c9aaf2958582f8aca71d5a2c96a340a59130ed8423059711219c726abd48631d18eca1f2409f002846e02788621a0aa9e21942e739182e6958486721989e293294ed219e63651748632b28a422b997d250e858230e864e1a6968a5bd979e30580d20bb8e4a9b990ea43f90f6403903e38e89de2748866ab8886130ecaca1f487be3b28702603a562443a2b29b9968a5e7409f002846e027aac22b28ae65a2979e0bb8e4a9b986fa43a90fe8bd8c3a6a4980d30ececa30e9aa22a0568ba1397f51f0c3b601045a72b291a5027c00a11b809e1f0943a1a0968a169945d5fce2b29b9568b1d18eca386a3363afa09e13b8d6a53fdfbe12ca0b530ec8a222990925fc482f38c838786b90c9027c00a11b864e0278dd287e85ee5fd859e168882d027c00a11b8c3a0e1809d20be4ca20b43871938676932a42a0e150532b2a6e520bc67619383870e185a727894ed0e1d2aa4a9971215e8c421cf882e94783aa0e2838603e863601085a62a18532202c15614f409f19d864e2b2926649896f65e7809e15e89e23928f5e603a2b239c97f6323a1fa896880a378905130ec00a1f0e63650e413706f8041027d6f65e7982e989980d002c13637f8a322b0846e002809e1f0950a2508b02416905e404a2b240f8c3a4ab8dd25448ad694d4c3b193869a53f47c330e87c2160831e05d8a32611a85e249894224b91f647e968a5a38ad6419832621081a22ac8915611c31e17f9056417a2f640fa48e8558dd238d8ad6a1389be0c9a21298882f65c1c5f6576cb4616f4e375a396c6305a55e69d961930ececa30e87c328c87c2a1789424f947c3417903e8558dd29238bf61998dfe28ca9b24f98c164f5409f28c809e1f08e362b0a44ea17894256e956a8e491a78a9a6e538de84e37f8a322b095ea1ca8e46ac0a7391f0ceca1f08c3b160a79d212cad626f47c30278a322b0884a1f08b01212c9424ed47c3027a6f6415a1e698f8eca46a91a655d874e)))) (q (q (q (ReplayFast.packedGroup 6 0x20e80fa22545cb2b28e36172863a5499716326a2ea32da37232d86821a6864e2b483260be82f60b8831e8ff88e605e800e01f806a17d85be2d18b5631283ca79995461ee907248196f1239c6821a6864e2b483260be831e8ffa96a05d8c5279987ba1ec954684c85c20e38b421239fae239970d84ce132a25872a1c9aa5d84cd80261d871ea25554784c9545927c0a604862eb2b483260be831e17e807e8ba8ece2c887d207881798bace3632d8ad28ff85ee16285fa2b483260b88c9a2b2a2ea7818e2692787de57a957643a8e461be87263f186c1927da0aa529e516acce466ac63733b39e658bacc9a798571718e8ad28ff85ca0c98ab65c58ece2c789fa9b3571738d97156e9cece1d1a52d69ecece8ba5a4f6829e055c5d5e261b89e2665552718e8ad28ff85ca38d8aca37497f20c98ab6549864e1a6868293597163269e661ee87b22b4a3fe1f28ece55196ff3039e51551d6fe55190ee29095355bfcdfe37d96fd5d2cb422d88de95c5cad25c58ece2c789fa9e787ae3ad57175c597fa578a5b6665553f29095e1549c63a2b485ca0c982f60c78e365fca3fe5d2855e93599b6a4885e654f8b422d185be326aa9e54995ff1ed9e65549c31e2b4a3fe0e08c9a0c982fa1f18ece54995fd551ce4a391971d549c17a01a9a0a5498c0e7c684066e9552755195265e2c6fa1c9a0bd57fe0967ed84a27b5553f2b483260bda3fea4885e62d185be1cf831e2b4a3fe38da4d60c982fa5fc87c63b39a4e54f817a329806a69e95fe5e286761c9957d69ee0ae7b5840e6e05a4fa488b462b483260bda3fe179aa9e16f5a0b74b82a66c2574b2b483260bd831e38da3fe1ef974a66d9a795d2c2fa0bd9a0a693807ea5a974969ee9221798b461cf85bd693da4e682e92299285e61198b4618a85bd65ccb42123578b2b295fe958910e8ac87de19d976d57fd5fe19d97895d2d74a0db8bc237a8b562dba15e30b80ea0eb84715d2e92299284762d28b4e9fd510b2d0a92118ec5ca18e94d5209e83e8ff463b38d87820cd809e3268cb67998e3632d85ca1e083360278c9a18e869a193a7822b98ed61ee8682577976a5fd826a303854e37faa6a69e8efe2498932209a1be65c48e7303854e818463b1e083360278c9a38da39a2398e363b5863a442a3fe1ce831ea0f814a8dc510b38d85ca1e083360278c9a32da6ca61a463b38d8ed623987820cd809e32685ca0c797f2950910a8ff873a9d2a83e1efa1ca34284ee01aa69227e863a962510b5fc8dd23b5a49e4f1a5425fc8dd2326a58a7819d2e6829e3e0a99b0a01aa59e79188825d29a0e2bc8e1a442855e048659f3268aca22fa4aa517659301a8d09962c98e7918946526649f3268aca1efa49e78165432ef808220857f35fca44d239c7820cd809e3268e3632d88e6799561b303a135239ce363b58cb61e083360278c9a17288e617e831e8f8857607881daa57a1f22249619239ced632d831e05da3e215d81e2076a4d6586a59e22445cb23985ca2918ad60c78326a08a615621ca4209a8e323da83453d3caca23a8f4e39c57173928e46621553f54f9716278978918bc63218b8a2594dc4ba7ca650b2b585da92f574b1579749927c70292787469428e4a39c90ea879a94e98f955d942d57a199979d92ace4a218a6a9927e49e29f82ee39ca7fa620649f92790ea39c8e4a3919881927e1e68bda4c695895f5172c5ca1e083360278c9a38da39b32d9e656acdab295852af27c8ab9172c7820cd809e32688e638d92ae1eca84e1a68cb6172a1fa2638c528779499172c5ca7879e3277b86b251752af38d92ae3b5636b2bca1ee0528aba8a9ce56123620f2ec8bb626f57f32d1a20d4abc7820cd809e32688e638d92ad5d2c66619d96f54abcad65e88de237983260be82f62ad831ea138cb605e801a007807ea08a74217989fa26385be1d18ec2341949279148e795e88e6a63a89ea5a8de620648e738d8cb61e083360278c9a79987820cd809e326831e38d8cb62b5a3fe4ab864e1a0869a1ee87b25d288e655e953a1c7854e81048e737f8c9a05a8aca290961a87ea25a37487f285590ee4328a7640488e55d2d79e5bd86fa153a031586cc525d29e514abce363b5874e64351a71999e0538dc7820cd8d22002a60a3b4a86e2b4a3ea30e869a38da7b204c8ed22b483262ad8b1e27ea6ce0c78ad20c982fa8fa817a01f800e3b4a86e1a6868219382f60b88b22249a3fe98291a637485f616f8b462d58c4e0f2920615b9071481c27637faa6e9509775469cdfe38c90ca404a2b24ab4e371e08336348800a3b48ad28ff8c3a1e08336348800a2b4a3ea3b4868278a86fa50a4c3b15b87d1218cae69a742af28e9915002c46e002809e21882ad2f4c83a226486321897f22f48dfe28c8ac2087866609b91a63a18e46097823a09593ea1608c3a2c0a73a415905e1c0a2f640fa37a69da48e0ad85c6175869a38d80ce1b6961a25d81fa1439b2d30ed20a4818926250892e5a38c3a5ad51a7) (ReplayFast.packedGroup 6 0x20ba3cf37498ca097982f94785f52a0c00a2b2982a39289e26388e1a1dc8a82a53982e3d758bf3ada4323b04a83002982a27898e23928aca09a8a42329a6e643f90f63ef903e0ac82ba0878a8262f947d2a0cf4a002982a0bb8ae62a089d28dc8e3238e8ad6374a1fa26f98961fc885a23558bf22888a662f8d1a06b8ebe8f38ee98a0cfd629f8ca68db511b8dea8453a3c67209a8a422b98df61c68e463a38842444911a3d0a2828958eee0ac4843879a2f6a9443b70ea9539068d0e20ed80ea06888420324fcf22982be3f389ce9145883908982a1c69881908c70a1c998e18fac7125e763cf33ea3cd8f8ca926906373632870a61a634b566870a55e482719ca445002c00a2098ad22958b1a90082461a7a3c6a7282d28c0831e077806a0a08c3a04aa9ee21e85ee1799a220db8bc230b8b6e37a630f3269ad12facbea0f2624b2d28b5a312613f2d68b6e388aa31662c3726625a5b2db8b661fb9a593c8cb4a2d68c4530ec246a77a9f12d7cb4e2d78c49119cb4e2d783720db8c461194827002869e09188261f4831e8f1a3723c8878230e846e32d8c9a8f8a13e8c3a34aaafaaae89263e382d8dd238985fa84d843ea57630f32682460c7a3c61a787d207687c61c0a30d30ec00a209869e30e63ab1a7a9e9209c00a1a78f2200282468f1831e2098ed6aafaaae8f8806a8dca24a10fa34a0e395da17b6373076806a00c81798d2c43e66d624ba4895da179482700282468928732209630f2b29ab253b62eb8e181728f9482769d8825892ceca2b28f22a7a8702663aaf661a48270b2831e964882588dc1169f84f23002824aa138ad66978a4e6888f22a7d80093c8e74203da2e21a7a41a59aa9ee0db8f21877c08e993613337d8e4e1c9a4a5600cb422d48c495fcc07a342578b9b8872a183577738c90c6879a2f6975a4c5221c8863145747257a58d083c20e17a56e71d38ed5586cb422d18e65577cad626fa1fa883a68d551deda7ef84a28274cb32d38b6a32c552f2b5825e5e855272cf8e214ace96a484e57a09791a7291a37695389a93dac87a553881939ac3162ae4a3f20e89d5237cc76123446303a83b611846132378a6223a45cb3daa63d002c5ca55186124698ad239a800a1f0cece1ce92122c7400b1f092b22b48e6a0bf832a01e800a08785c61a0a5c21a6864e1c087b22c7a75a28aa23628f47c339a800a1f09526481a4ea38dce3619d86665bc47c339a87321f052b339a800a087a96a54b92b217585c61a09ac61938d2232da7b2326a3729dc856aa258a3e1ca96f255697ce25180d28ba4a3f57a97766009922303a48e25180d228f52b3a5a8d2254b8c522b48cb60bf832a326a24a078a1de5d192b256b552f1a6a30d39acad20028c9a348821e5fc952639a952e19386828d28ece9d68c52586941554bcc9a2b48d225778ece54ba75a31455df3269e065b995de38d95761cf9789577c6769b2aa6d39ad5265fc800a3268d22a5a8c5239a85d61a095de3b387b21eea131577e0fe577a1358dcc64e3488c521c087b288da136302992139ac56a39a55df30295dd8d2d3c2a64a34a1c9872a5e6634b95891128de8a4291d62eb28fa3b588dcdf6958911240fa3b638ea19f30397455fcc00a54997f2326a6ca51657f31a6857639ac7be1c087d23b3a96a2b28e6a5fc95ea9fe87dd5fccc9a199a6caaa7979939acc9a2b2a01a8258e6a577894682a89661be98766198df6131a6a1577c6fa60f51a718485ca0028d229e097f2469976a5358c0e57785c61a097f692490c68bda3926b1998d577c56a63651a75fc861257785ca0028c9a3488cb61a6920646997f5636c7d21ef873a3b557f3172800a1848bf261a8c9a9b257171f487be1d18ed5219c8662ed8aba3988ca957fc87694955471728612551800a32695fd5b9d77619d95e9551d5460028d2286797f293585e25c5552f3b3a75a1f1a0b684d952e1d18c0a30386665b957173269e3e7589e523028c0e11d55470028c9a55195ff5499e61551c00a34897f21788c9a54f95fe3269e1e75884ba775553f1a687c1549c00a2fccd2232d48e70bf8e5a1b948672ed8c7232a47c315787bd184c25e17244770198b9e2008ffa3de835d002c21e1e083360028ad20978476193869a184953e5db868257897fa37f87c23b38b229d6892621999191f0cdfe09a99968e4872a44487c240f8fb62fc486730580d295246131e083360028ad23b48b1e27ea60a09784761a6a3ea04c861263693c221988e5184c7820cd800a2b4a60a09784761a6a3ea193821e09585c61a086120bf832a342a235184d3c29dc826aa1186128dea5128cd9799239d49650580d26e648671be945911dc25e1e0833600288e632d84763b387c61d197fa5788ca6199a0b511dc21e09788e654f8866578920666597fa11d83bd481c72e908a3a9219caca61b88666654e3754d8662556447719997f90eec4620ee84751f0e34a3d0464327f89fa190aa061f048e71e083360028ed230e463b)) (q (ReplayFast.packedGroup 6 0x22d82fe19c826a2908ad23d1aa568bb4f470bf8f42a649922665a4f625ea91a1bf8ca67849e16787884e3609e1922dc26a0bf8ad20c9821e67d8f468ac86feab1464322d964619057bb404a2b297f48b70668642a5a88b62b4a7420bf8e5a2ba899a4b5c25e3f0e5d20cb48b70668fc2193867619992d63f08666190819a9d0a96a09788b650b57831fc861122dc2fe2b488b60cb4fc31908fc259157771a185ed591e96a51e4fc3190a96a0668a42a638dd23f0a9c638c903e522a33650b4fc30bf8ad2097832e9d0a96a22dc59e1d5a5c1190d64606686423f0a4360bf8f422b4832a05a98923288ad230289465ed8aca92390ca40488b6238564706682fe3d0864251e8386633464319095f73488ca23b6a3994b5d72a4b597b5190c64206655ef5ca953b1a192d70eaaa4d190c6423f0c2fe51e8f430979539190c2fe2b4a9ba0ca832605c817608e8f42193867619992da633972a5ed897a16786422c64f430bf8ad20c9823a087832a05d8172a6e826a624a8463d0a37a09a98ce25e92da4b598d62c6804237d88428cd89fa3f087025ed972a1a1a21d54ecad20cb91a7291a8224695107154910541ecdf6a984f632558832294a7068ae4dfb2ed8ba222247e319c826a41e419b1f8819a3d88df94a7c556303a47e9b04f633d88672911929d515c552356529f61b91573268cb6453c6fe787507b37f87121668fda1e9501b38687723b04f630e18f613efce1a1dca6f93d8c672911945937ec19a37c8672911987537cc672911929e3a34d0719c8a4237d871a5dd434306baa39066cdfaa2787f21f9a98e3788de63748a4619ca4462b2826a2908ad2066a96a55e914e5188c9a0d0945622989322359016406903e93090fa38c942a39c8dee1dc8e42a994343a5a914e9d08a46266867209a8ad20a68d0650aa9ce85ea4c205f8f620d0419b37ea89e1fca98e37486729118aca953819a95e944e37c9461066e89ea63a54e006a2121f98de23798dd20978a4619ca4462908ad20e18ec63018cee51390e6515819a249882a500885e2fda83615987021dc8dae50a8c8ea96a15537ec47e19ca44651a914a3a348ab3b1a6f91f8c7e222a9479301cec69d848ab1f888aa301982537cc946a30901643da5f9301cca61be953922ac7e2609826a94498d51f8e98ea278de637887e219d866622a8c065128ca61fc87e6291899a2b2826a0bb905243a90fe8798f4aa53833a1c0817e37ca7422b4957a456942e520829a51d88a624c88d537cc7e6953801a004942e5018e1a8c683aa3b0a2a61504c0709a95ed22ac25e291a89ea638ad2a5a847e95383865538cb63299a091f8e98e4ac8dd25128ca62b2826a29082ee392905243b90ea43f90f62748dfa37ca1e63ef903e218833a0ae8e2e1f888a622a88ae03380962fd915651d818a8ae8f2651b8c0641e55ef512a512522559b259a7e922dc8a6a6698b90a6ce1a2b48aea4028832255829a4388b1630b88b62ae8e9e244557b3b1a2c5557c4927bd553b0e1a6ad11fe86e32f897a3b643873b1a4f50d1caca0d1800a11f959a1bf8ca60e1955e4b9c65a1c482763c04387167a43657d8df61c68e466aca2ce0e18dd219385ed183cdfe1968e31169d55e1968f5a55e43b737496450d1c47e002959a55ea34a16986f20bb8e4a41490ea440a1e63eb8fc63f886c61b0847a16283b65578dfe1968276185a9aa1e683460e495ee151817e33f85350edc772183864e19b83b618d460f1dc86f2a6a879a57b85461528cfea499539169c47e55e800a56695f6169a941166c67240fa37a3eda48e85599f6895860e1858dc20808599498c71a1c4980d3e0c3620268f813e9c70a8fa459b1668fa60d8447f11f86724b9978200287021c2871a1c4979e603926249982fe39689ae1b989fa3838e161228b7a5fd978b0978a814b9d2e611f86725e0c26a3c052e711f8aca1c6870219c800a4b982fe167a4361b88ede1bf8e428278ca639f868644097823f8971315287a94b9caca1c2870219c826a62092aa4a986fe3868ca662f8e4239f90fe4408fbe3f8a2561ea80ce151854a154971261e86860eaaa4211c52df17e8bb2a484f032b286fe3c04fbb3f58a7e8db4f031e7a28289d41a3068804111fc00a11f86665ee86765cb864e3c0859e90d98e2875a3ce2b282e53c0c00a11f86665ee982a27898e21dc8e1a62f8a922ad92de0c9482f05c8176438447f09a800a20b97ba37f847e60a92e63c098e2391978a87aa5b53c0c2fe5ee8dfe4ba92e2396876626ba74a1b989fa3838e16162848a2de860e3c08fba0878fbea1161eb162a3cd4b9c00a20b97ba11f982a0bf92ea4b887021ca98e2396a74a26b86e616b89fa385848a2de8f024b7c25e6324f036328a83379a1f511fcdfe2b2800a4b992de09a8a420bb8e4a1c786fa329a6e69f690ea43d8dd23768dd68798fae3f1903e632834618586c6923825e2f5847e87e8f026258f92305a1e920bc00a2b28a422a0859e90d98e237d8e46) (ReplayFast.packedGroup 6 0x6888ad22c6a3762ef8f6a0b382820b28dd21fc87e6249a60a9d0a9ca1778c2e0c7927e4bc816a3928c9a3d347e30028c560a6820a2b4a9ca6098a562c68aca591989228e8f426338c9a302947a25998ba1f890513d0c97a51e4c570a6820a2958ad22c682463159a228dda9f69d0887a86d82ca17782fa05e831d315c29a0828ad2a72a4020918a562c68926672904625c896625ea9de31590ca2b990e637f827643e8f4215491e260f8a3a326aa6943eccb6646976e65d8ca628e8c1620a9aba3bf50e75fe91e25e650cb19b865a5bc50470a6820a2b4a402a7290461969435411d4363d694593d2da22a8b824a01d82c93d0cc0a8674e3f193a275275c72aa4f49cf2b4a9c923ec8fa2ae486b1d583aa159853d20dc2468fb479b303846d0d1ce1a1d7a691082c34653583462b2829a2738a5a002947e0828af22669a222b5824aa70a7423748e3e506886a50e871209d879a20d945d1e6cdfe19b86f68c490ea43d91023eb903e3f8861638b83ea1e6486b2bc8286386868a275886a8654e3f0a689ce0928346002947e3d092e650e48132ed8811273c346526800a51f829a3d2941a19b8c16535949a28e8ad6293824aa70aa2e374a8222738e3d3d2c34653583465268a3a002947e0a68ad6293824aa70aa2e374a8225538f4a50e8dfe1968e32273d0ca8ac8c022734f4b0a186960b54ef7296824a9d080f668887e63bd43470a683464398f4a193824699f4f4b0a682460a690460458a5a03d936e4dc8f49411ca5a2b5a9c26978c96906a9ba9d08dd23e9966a4a9904648d50e708283460a6a9f6439864e19b976a091a659439c29a09182ae0a6800a645a9de5da86fe1528c16439a4365fd87125b5a491439c6fe61aa372414a4421e650471bd8ca6152aa710d1c29a00292e24ba834540cc832257a9fd403e9423f0e26ea6a4f430a1811e1a5a1953bdcc2e8a7420b3d094d60a68ef63d09916091820a820aa0e0c74f433f0820a0028ede0a68ad6293a9c2697a9f6374900e53b94e62b28c9a3d0500f9d08a4ea708ad6091833699fa41aa6e80f617792621df8c2e83086f64a94fc3002829a4b892ea51f83470d182466258a5a04580f63d2e4fe0c7420b0a68ef63f099165358246296811625da46e082888e0208f493f0c00a0a68ede3bd8fc20cda41aa6e92623f3c77e78e4fc34b892ea51f98960458a5a09180f693f8f4b15ca2353bdc00a0a688460d1a9f6663871a9588e46443a2b238acaca1bfa795300caca8c449cf945945d0d1c846a7d98c90a6c00a0a68345270c552a9a48ab386877222a490f3038e2d23ece5a87386e6235cc8a22e48370bf8e5a3f0429b243a96a06693c2243a96a20d819a0a693bea67a96a40393ca32690324f4a742266912644b8ad22ba88d64eb82fe39692d5235c93232688a62b28ae60bb8e4a8c4a4aa43a90fe43d89c227389d226489960af8fce3d2903e38a88fa3328cc623588e2300818206190460168ef540ccacaa678f41403e96a2b28ad255e900d0a6c90e9d0899a066a96a44c912a294883625590e640c8eda0a692e64ea50332b4a96a2b28c06403d3d2a638dd23298f413d1c71a9584f431c69ab1243c836066890e3d0900e4f090fa56b8cb69ec915655d8c9a3d18e5a40c8cc21bf8766406955a1c4a0bd455cc0a3268aca9ed87e257450fb2438ad2673a99a3b6500f3d0883606692123268aca4ed8946403a7b619093ad403d3b630290fa42b94553d0c90e20d819a4f295e232f892625995d63d0864255f4f432298ca639286f62b28e7e43f8f4a23587f2a27490f20d819a24393c20e18ca63d1490f4038aca20d819a3d083864ef88a62438b164eb490f24390eaa67a311403c19a2b48c063d093c22b483413d1caca57a871a391a562443a2b21bf8e7d3d0caca20d819a11f93d21c6a562443a2b2a638642374a3124eb483706685c64ec46430bf8f41171c19a2b28ad2a5a958a28e86425678c9a30285c6a66959256587e220da9ba5594837392a99e39c47e320a88a625190ea43f90fa0af8f4a40390ae23e88e29208d5a05f816a033854607a46430668386171c47e565419b2b48836171a96a0668e5a19082fe1ab8f4690d87661b9848645587e250d515739682fe1b9825eab44f472b4957aa5a867209aa4363d1943d171c64217191073489155405cc0a92345c7066883619086720bf8f422c594da1d9a74a39682fe2b48aeaa668326a0285c66788ab92c5cec61d9a6f122dca468dd47e315487e1219ca5220c8956223483722d864219c819a09a88364418ad22948d223b68b162558926a5a867209a94d22298c9aa64929e50994e22b282fe2b48aea266a89e1fc88662359e064058686930944520dc8b61908836066507b1faa24120dc67209a88361bf9079465c59e5dd4837a5a94e2a5aa99253d8a5219c82fe2908ad22ba899a9d0825e2a0832e2b2919646686fe329a5d29f6889e37ba77a30c883557dc16a18448b757d88b53d1c7123c048b7190819a))) (q (q (ReplayFast.packedGroup 6 0x2528c9a68f816a2c08dd241689be40497812bfcaca5629b3655946132b5825ea6e833609aaa8a415905a41790128ac903e8de8afe027831e2528c9a8c3816a374aaca1844aff3d68ca641489425e3928249e9ad237fa48e3758dda2bf50e7292a9ba28a8116439914a455958e1a095c2573952e55b8ac637486fa9095157ab0a9ba045826a607a51262d514ba6e8aca08290ca452a9ba56295ba55a90ba1c99899439ca4a28a81164399156484eac25635157292a9ba04592124554f533d486c5484ca4a27f92121d186821ef9a7615d8c524989e01484d8ae2b182aa5c886864b95157623983a1a0aadd439e9ba0458aca08290ca439914b2508b02416a2b242e905255950e7562956a1d186821be8ca669d8cb682550cb2b28ad6097a9baaa2905a417a2b242e8f5a32990520aa929e250970211b86867829e063639dfd42ee2b2404825e0cd8682027952e2528fa7374a30d3d6d052606419307d81fe06480a60104f4b28ea6613bdcef6a7d4f431e49e29315c30ea8a47e3042824e0b245a72ce90b90eec3aaa8f42270c98ab63a341171e083ba0458e863f34117169824604583ba089800a65242270ee85a60458226a6e87e2193866e19682ca5bd811250e47e31f897f63d698691f8cfa631582ee1bd87e289d8fdaaa9903e37490e5089c1160ee82260029961089c5a604583ba089866e906a4ce5da4227169868a912a41a04583ba1e0a3721dc9df9045c5a60ee87820898fce3d082463d283ba1e0914a4328f4a28c912e417903e0ee878226b876637ba67699b8e3a1a896f2305a9ca5f3a83e0c78116043a9a1452c64e99b89ad432e9ba3d2d14a09183ba3d286fe0a697993d2d0ca193866e19682ca5b7811e3d250cb1bf8a4e28c912e41b8fe20a6879e49192421c0aaa62a08dd2378a31a8f891563b0422716983ba1e085fe45290ca912859e3b79df20a882260919d31089c58e0808faa3be8225432d14a169a41a61d82460ee87828f88e8f386877262f45a70ee85a63a3800aa6e99493a3ce8e1699212a6e955a3d0c6fe0a64e8f16992123a383ba1e08f423f3cede38f4f4328c912e417a37a19ca476087831e05a8e5a0bf906aa6e826a0ae903e41690121ab83ba1e089ae33f87663d089fa2868dee3838e1685b86e638e848a49797de1bf8ca62de92ee78797ce3638df9169d2120ee8fce43285a60ee8fa619ca4465e786fe1e78f423f650cb53490ca4529549432ca3244b9056879a15243282e253bcad6a6d4fcf1e083365ea8ede3f354d31bf94d13d0c26a3d054d328c912e417a37a19ca476087a44641b8fe2416a2b20ee829a1e797961c087823298e2a39d8e4237498be5e689fa87d52133a383ba1e0921219c8a4291194d253b912e41b8fe253d8ede78286865c786fe5c454f719c8a4244b905e8de953291d54ef534867291183ba315cc5661554d30ee94d238f4dcf3788dcd484ce8e0ee921253b914a53d958554cc21e8f89019452ca3244b906e3f8905a8ac90563f18ac60bb870a1bd914953dd5762b5825e690901953bc00a57052133a394ee901921153bc3ba534c7823b794573969019514c5521e8529f253a4954a4c21e9d95213a6e95e93a3c7820ee8eea38fc6fe78a480f1d5a4110eec3ba295a5460eea4022be880e0bb870a1bd8f5a38f800a5f74e3f2958ace09489aa8d18bbe3da82ce0b2826638f480f3a38afa4848afa3a383ba2b3825269789aaa7d880e002929259a52133159851452ce4a1b187a21278e7d3a3c9ce0ee4df31528552507447f1a2a28d0eec7820ee8e86484929e2788df23a3847e452529f0ee8e862be87824a7847e4a9c00a4ee52130ee8f46444a37a4a9867209a9212a1152a72bea9ba4a7cc5656f50cb5568f5a55d4ce329ca1510eec3ba4328ce265552130878f672b4a3fd338c78211f94bd0eee96243283ba3b1a86e6878ad20e18c062c789fa3d98ce2515929e9119851338ce5a0bf8eb20ca8aba338a14222e4f6790d8f6619c956e1c292113d9cf6691194510eed0ca0ee92a6515c65a19c95554a9d29e91192a6614826a2b482fe0c9821ea1197de653a37a1c48fdaa9d52a7911a9ba4a9529f3d9a9ba56f43bb432a436515864e19b867254c956e1c286f64a795be2b4a89ea638cbe291825e2a08f6a2498dd21fc95c656aa212a3083ba3f685461e8545790d90ca3d9a44661492a74a994470978ad2469831d3d9d56e0bb870a1bd87e289d8fda40f90e6374a98e56f433f3d9833d4f2cc0633e89622a38a922448a1a3ac536f24aa6694b9c3aa386877219152e3006a319478d05647886dd4b5ca3244b52a7a5a9451498d26263e8c165d6529fa5a93b9498cc0e302973d48dc7669d252131dc9e393d6c65a3d651e329a8b05455cdee386979e28ca27e44bcac62c1512728ca769406ccfe40650fb91990dd439c9ca97950cb2be8c55411cd1a2604f4f28889ad3d0cdfe1c485991f8c70a903429b28c865a9d3400b0a6820a1f88c56002a9f6295824a) (ReplayFast.packedGroup 6 0x1d395ce55b955654b8e468e48dd21bea736443461304582aa068833a29e958d0cec1a20aa864e04583362b2820a28c8612027894a2c0905a404a2b20ce87dd184c20a28c8aca559959618490762bf952a9b9811a43fa32a1588b025d1892e564461355991b246b8a322b2899a097a42a2bfa6e687ea74229290fe43d8dd28ca903e2c08926252892e11b959220c8196438804240280ee37ba63a9d441a30aa864e1998676068880e18489f25f896ea2b18c9215d905663687be6a8870221097e9184c11618497ad203c1a2a6e82aa19381160cd880e2a0c09e27c8d22636857638d480fa6e867619981165ed8613a6e811657b43b7167880d068c2aa19981a20ed86125f88a7b193aa9d184c6661938ac63249056879aa9e184a94e5e549d32b1a381184c70264343b70ed811662a43b704598ae045864e2b18c92416a2b20978ad660797a239286fa8a141a30aa8676199864e0458336082aa8a415905a87990128ac81a20278d22252833a0ed88ae1efa4f25e643b72b285769b9970d0cec25e3e9952d068c20aaa2905a8ac901219d866619381161848aca0978ad633b8ca69b9a42a49f92865c0a57a5e8831e37481726b481a221b42ab0aa833aa6e95be0cea9ba9e082aa0458aca0ed89f249043b7a6e95950cec1160ed82aa0ce95be097a1f637495c248490e5218c25e0c7433b0aa83b604583362b2820a28c833a027894a2c0905a404a2b221887dd22bc6825c548630978fa687d433b5659566392820a28c8aca097a1f63748afe329a6e61be90ee43a90fe8b489d28ca95a62188b0222888a62529592424846d0aac1160aaa9ba0ce98aa22b994927ce4361cb88eb1a09a763b587c522bca4209a8ac63248de6415905e879a37a0ae821e8ff88aea6e8a4209a8ae65f7933237fa75e3bb99561c0a71a653990e869869a5d448af167872e904433b0aa83b604583360ce809e3488c9a32d9e667819e1e1ec8ed61eea74a77585c212e9d610ceca420828de6087831e05d816a09aaa8a417a37a0ae8acaa6e8116329833a033aa8a417903e41690125ed91569238a1a2fd92ee6249032225a9fe62e87f2249a1890ceca423ac42ab0ed82aa22b994a0ce81160978ad6a2da1f62a089b237498ae95e831e0c9a6220b897e2615934237f871e30b86fa62180ee373817e25d858207e48af0ed82aa0ce8a4209a8ac63248de6417821e4528ad687da4c2374aaee5e5433b0ce8116ab098ad0ceca420458ac63248de6416821e8acaac20cea1f662a433b374981e39286fa39e42ab290826a0ed81160cd8aca082aa8a3799056416905e087a1e6404a2b28de82ba01389f238b8612027831e348894a326816a32da30e23a88e27818dda29e88ae229869a0ce80960628f263fc88020aa8bfe37f96f138bea8a416a2b24048a42379821e417826a0cd8ad687da4c23748cee027894a8c34cef414978d27cca42082826aaa2905e8de82ba0338de6087905a8ac83b6045833627c86121a0809e3488c9a32d9a4d27cca42082826aaa2905e8de82ba0338de6087903e416a2b24048aca87d90ba4328dd238b8ca69b98bf66b4a4e621bc92e60843b70ed886e56f81160ed8cee21b89f228a8aca490c20a0458336565955a0278dfe348894a2c0905e40f8e3a30395361a6857663649f327c95bd439d56e5558e4a3d6cdfe1be90cd27cca2a3d6486f33b83b628a89fe27e89f6439886e652826a2b18c923799056417821e879a37a8ff831e0ae8a9205d817203382fe09a8ae65f7933237fa75e3bb99561c0a74a9a486e616a851e14480caa32486f4398cee0ed8a5e28a89fe27e89f227b81160cd8aca082aa8a379905a08790120c7816a490809e348894a3268cb62389e0679188a61a6886e25796fe5d8524304591575eda75e26b98d5439ccee0ed90e6652914b2b18c92415a1e6614a63e5f750e733b83b62978a2a04583362b2820aaa28de6415905a087a1e6404a2b2184809e0c78d222528c9a05a8cb62389e4629e88a6257a4c65fb871e6194cef0ed811633b90e68a29595439ccee045921233b83b628a81163d6c3362b2820a565809e2528b0288f905933bc3b628a811633ba28a62a8eb3167820a379821e203c80e8ff4cef0ed811633baac262a4de72b1aa7d33bc3b60458336082aa8a416a2b218486820278d2293b461341498250edca2aa6e825e2b58a4a439861233b83260b895c255b955639286fa37f82761c790ce0ed8fb133bca2a292825e43986122b5a9ba27e826a3d683260b88ab645293464d098565f88e4a1be8dfe1c78fb21628dce33b996296d8dd260b4dcf32d995a327980533bcad609783262ad8dce1608eca1f48eb29428cee37985f5452c26a2928ad628a89fa2b18c92415905e879a4c61c0914a0aa929e455a51298f97ea9ff97e5455d85a5c2869a69d514b5f2871e60e4f5b28a8a4a4398612a6e811662b8ac63249056879981e98f97ad184cad6097a9ba04583362b2820a184a5a237f8afe027831e)) (q (ReplayFast.packedGroup 6 0xa428b3616540a70b682d2029806e05459772e08bd62168d3e308591b2e283621ff8fee3e1588375384927655747620974523ece5a2bc88f9202c80a12359070c28e5a85aa34d638cc8612358db2bd82f257458d7633a2faa5058cf28c8b0d23fc2be8bd88fd632ca4219c8e3162fcab60bd90e562ec0ae109812d629deaa7b483ea79d589b7519d4a1049d5d621c2f20d45883620988612e84be72958876209c62134a8bd620c4d613684c2715574762097466fd84dea2f57471329745620debe70384c67bb587b61e84020fe9e0161eddd21029dbd61dc54a505586f2b78ac299e586b1e080fd240ce1a3b048ff24088fe277a5d9619c1aaa628a8e2a589162878349166d0568bda9424178df609b8716166583b1c1a40d60be63e8c192d5564d59217b581b3b387c5603e3d2a5d57f78f28a6e5fd58072b18b0955ad56a2c256f70bfa9ed3acceb266c45b31d396f50c3c30e16c42af28c82ad5fec1caa7e40f729680f55fdca3a9a257ef199a4c15f2c36e67957af1faa8995eacac68a8506795e90655e8caca9ed579f98c8ebd5e0d56a2c357770bba2f68798e4e68c576f1c68cce3a556eb09d96e95dae9561b855d75758b095c7e5ce5c757571d9a6913a5e1e68bd8e923a58a7e68a57471339bfd5c7d0562c257173918e7d514c6fe514570b8ca912d5c0ca36195a74d5bfc69aaa356f73b2a7151b7ca3609a872a382a70a6708a6a1b756eb38286dd5b7ca3644b56d7407a1fd478c4ba7c54843670826a28c8df621091e1591c54a1e955f727f864957bce4238a55eb1bfa0fd238cca623841b719c81b5575c93e53055d3267a70156ac4ae7ea55a72b18e7d243c66e24355939bf85e5561cc0a353557f2b1a26116cc5b2a87557b0deaab555ad05a8ac955b2b182a9430d0c2a9d554f09a99f5552ce4a54dcac644ba18e39f55333ce8ff50aace4a32782a954bca4a22254ff31088893ecd4fe82741b728c8c0a3ec894e4179292925413706d813553de09e82d84d67b654d330887fe3fb908950ec7f257d529f08ea4294a0c68254b527b09789bd490e79a14c52132bb883e2de889e8b651af38687463af4c3330c8891455c5b2086514b6e79f0e0f69f7143bc56290247e31a887e1439ca0a0a0a3a5432ce4e3c9423709e82360b350bb12a9d9542cc92e793509375a83d2761507f3d09e0941ac0ce11c481f022881d40ccee678a500b1bc94511e8cf061e84fb32538b0d3d0cf427784f934138f913e9c82aa3190560afa6413dcc00a5d54f5b9a68fdd3c9cdf69294c5708d8c553bbcf720d74eb31c697a938dc3e6a444e2f1e1878e7704dcf05da07d33be33a7834c971289db52bfc4fe3b04a83091a9dd217c1ae41f47fb2a48eb503fc11603f87fa62a41d7295897a95140ff03f81d604587fa5638cbe25c988e25998a620a8a3a25e98b230289262b38a46325a41a09497225eb866221747fb03f86432be8009168c76685b43b72ed8bb28cb42e73b79e09075c1d604585a204582a203f83b60b98cbe25c8641171c7fa94c43b704581d60ed85c632d8a7b1be89f33279e1d171c00a62c45a300298a90edc0fe25e811603f8cbe62a82a217142e7171981d075cafa075420b1039d69068c71e27440ff0ed81d608281a216893464d08246a77a3c60b99a565d580fe039a2ea07698561be8c2e954aa1e1ef82ee39297e2162870237f82761988fb1168c3b61a781a10edc116075820a62b41d706882460ed81d606882fe8ff8a9241a82e5160c7021939a750b9c31e1a7a3c6315a2e9075c3b6068aae60ed81a2075a9f61a7a9de8f1a3860c780fe03981da05c87be1c0874e2b18a320b98b02415905a8bda2b295898769b999550b9cac60b989424cd98525d4a8ca6558c2e1bea5528b486625f742e763c82e664841d72b18dd2aa9869ea77a3c616085fa8e1831e03f80e607781da32d836e0e381728ba8c2e1ef87d22d0827a0c98ed612382d22a38eae27d81d633ca7ce9978c9e6534583160aaa628c869ea77a3c61ef87d217e85ee8e1831e03f80e607787023b2836e0e3a95e05c80422ee85a236ca7723308d0227c8b0241582be8bd8e9664899564db997d27cc9f263c892e64149f3250893664f43b706889f2a6e82fe0458246a77a3fe3158a920c7906a29e83b662a817205d8ac64b6972a5eda3e693e8dfe19882ce4498a5a25098910edc2460ed4a7b091831e05c81760bfa3fe2a4906a315a9de2b18a32374883662a92da5ca97b68f9a4fa0b38a5a624894289e8f4927cc1a204589f2091a9de2b18a3260998aa5caa6e643f90f68ca903e2c0894a250846e62490b22968bf611fa4925ed49f3aa98dd20928ef6a7da41a49fa67e4928e4a1938f59027cac628c83360278c9a2528b025ee9059203d0fe1f7e32a4b5433b2ac83290aac6fa39f41a3068833aa6e95be0cea9ba0aa864e04583362a0833aa6e81a20459595184c11a310a79215fa17d0cec1a20ce95c204582aa068833a563864e2b1861256f990e) (ReplayFast.packedGroup 6 0x2989c251e809e5378e1250d93c21998a4245e91722be8de62b193ea1cd830a621a7de8e3834e287829237683260c78a8ea0f94ae052804201f806a143851e6418ca63b58bfa4b79d39376c30a0d39886095938a928832a055a83d375c9c251e8ece5388e463b494da5378e1250d86662908dfe0298e3a3c990c61caa2f64faa5e20c29a1e530409f08794de38494364f0866602989c251e917a45c82fe02793ea1cd98869f7a38e0d3a3fe0c7814252b8a1e0a48a8e2af8ad2a0f8042535807e01a850e641851e3b58bfa13a87bd2fed4de384943637f89c251e869a1ee94166cb90726268d9a244a651027c0a6270947a08794de38494364f0866609b8a4245b91768ff831e2af8ad205a94d652b8c92027a75e416905e3768dd6538901240fa37a3b2a48e0ae94da2fe8c0a013894a326a729384cf0e270947a029872e1a0859e0a1863e38490df09195913c3c0a6270947a1cb859e1b686828d9917a4f0970a17b85ea08797ca5058f0e4fa850e90e4f0f537867629080a6270947a379a4765358f0e8948ed243794e292d94d95c2d4de4f080a6270947a1cb86828d9859e1b6970a3b494da54e84e2505a4d61538676303a0155c2d3c2029859e270947a1a094d61cb8dd21b6a36653792d6417903e5c294e214483455c2d4de29080a637d8e3219da1a5516d70a43f40a7537945a4fa94ae0298009516c9c251e80a6535917a45c82f22b4a81a0c982561d29389029d45a02994da2b194de3efc80e0aa4ddf1a787c5029cdde538945a0298fbe4f055d70c9a81a440c2564e24fbf270947a3ef93ea1d48eca9be8a228d54fbf270947a3b282ee274871e3ef40a737794e2270947a3b2917a45c869e02991024fa40a71d4827e94083568d689fa029510337794e2270947a537945a3b2982e3ef4ddf44094da5168dde50da49a443a2b25569459440d45a377943692691123ed903e38287222be89c251e95d6193869a1a794164f094de579a49209b910218593ea0fd83de0fa874a15b9eb26d7988601ca49d575c9c251e856e5168dde50d95d661b5877820949625094ad575c74a1ef51030bb87262744e8328b89424148e7f863a85d377cac6270947a516a6de8674c0728ca595169c5a637749c31bf8e7e4f08c064fa910253889c25358ac69b7945a8b0a1ea374883650d4e7f30193ea44094e227094d62b1871a9b7945a1b794361d586fe7834c07301864e44094e227094d62b1a15a4f08a362c190568bd906e3f8905e40f905a8ac8e461bf8e7e1ea8c8e15189c244094e257594da39187825378ede37daa4a3a08e89301d10253889c25358ac685693c228d8b06415a2f6a5d94360a5876e0bc835a537a9425169102270878254eaa4e5378ede13d9876301a01d87ad1025388e4687fa2c9856d102941a3a21d8a236516510387d93ea27087820bca62e87a945a3d3c76a3d3a159270c9c287d93e9409c6fe1e74c07196943619ba1a5270cc062709495301cc062b4a3ae2baa75a53682f21e091023b6945a8ee876a3968a0a28898860568ec1270d4de8eb943630194da1968dfe28e8c0a52b894632689c1301c2f22b4a3ae45e91724098c0688d945a8ff82560ca87624e24c0798294962b48ec6301a2be2c894ae53089fe249882a229a539409e3ae50d902640ba2b2445a9765388ec68af94ae27ea5f24149459440d4ae5e8a20e440623750d94de19686f68fe94e1883cfe28839435887c27ea6f61eb50d94d687aa20f60ea1ff19694dd690cac628d8f5a69061eb3f7a32a4b594dd875e63e39286f6879a33d85ac77a9415947295a545575d5d650d871687a55d7575945a1c3a169575d4d62b18782875871a4faa43a651817e53095d6333893e23f905587dc11653761eb50da55e4478fe251461d73a18d223b8875678e616b5358ac6391a6de1bd93ea85aa33d873ca32960a94186dc75a94161a754e941585ae2f685a8e91678c76e6784fc33f0a499867c7424fa619709b86660ac618b195a2c985fcdf619ca2cd85ee0fe7bd84aa7f7616b333876e67894c181fe6ea3b04fbf3ef943561be5f64fa4e971c68e9692e4e2f24ba85e61b905533bccee8ce8e2e77d5ed31cc848d77fe20e26fa346292a62177ed3c250580d25255df323188521ff50832009082377495334a88f22544c9775a8c9678a46bf74c9e0e1ac86be7655d9b78784a276a5d8712d9d9574cc6b21ae9d99030c0c60f280c22895bf71359dd56fce92a0d75b9f008801204a5b3723c94a96b4c02200481216aee87ea2984de12c9bf1201c80608a487f21f8c51165cdc21654f970628f2a3e55aa32e3835d0b6c6060b65a43195983968fc6569dd5a332ea8c4d68aced29d85a1f1d2a7a167dc72a98a59e725e8ed22c943030c08349678c2960708355619c966619566ba7da74259a59cf092a84d54cde3aa1e9df1201d53220159c3080822166cc3da0ff9f4d665db9a215a0d5663c036006817965fc8b2248589b28ca87561ed87a62642db3e28fa2))))) (q (q (ReplayFast.packedGroup 6 0x3b18585047d9ca3b18ece00480f665180b226040f765180f600440f3004994603c80f70789a5503cc0f2091a40200499ca3b38ec616186a2820822210c803603d837a2d38b6a4b192f24928cae3028c9e821a0ae1819f7903dc0126728ece3b18586295a9be09e8a1e091a6821f8a08285a80f26518afa2608d1aa74804247c800a4b340f300499ca3b38ec602ca9f663440b3820858500dcc52115845a0b2401302c99ca3b38ec62958ad22bc82460048322a8482f200d80f603c86a282087e29a0846630b855246140f7091a9de154854a5e1811658840370918afa00da9de03d854e62c968200298e503dc5f258340370918a5600d86a2820a9be1f884664578df9004c24602c99ca3b38ec6295994600480f69a082820b381de5fea1aa00d80f324189b64f5401329599ca6518ad23b18ece02c8012091a402a7280f2074a9de07781760b38236a5e811e154887a3a783c521ec0b26728ec6152923a378411f6728ec609180f2a7781763b380b22bea3023c385f203f854e63940f329599ca6518ad23b18ece02c8012091a402a7280f21a8a082a6f87e2088846609e887a0109a2204749b715481165e1490715594f204593f117cd7360029721004c172004a08203ccdf200dd4061539481004c14205c82fa00e803600c80120918af226085f28618e9e24190e603caa2517cc246287a46e03ce9be6e740b36728ec62958ad265180b203c82461a8a9de820a9be1f8aa1a287898230e8906a758142861411f2db810b16f959103cc0b26728ec626d8b56047810a03c83ce2b482a290082461a8832211996f695d8b4a2db8b663c88dea32b85f21099ace7d2a07274da062802a01a0808e2618185952d5c11e04280f2295a8b6092a5761a8846526dc22202c42674f8800a51c4223091a69502cc2460c780b20918a560b399ca2bc82223a882660db807e38c8df9099caf202c8246a898ad267282223a8a142900a9ca29582ce3ab828291b82363b1994609985160c989b62ac89222d58b5e2608176a5e4b5f29582ce0a0a7ee68e8082a914b5793585f61238b6216f42672bc80b2091aa262b499ca0888ea2850a40229582ce09f8eae0a082363b199462d782663148be625581c614d4267651a40202c8a5608d82460b3828267282223ab8ece2b4a9ca09f8af2a898ea28508b5e0b2864e0998ec62d58982071a7ee68e80823784b5f07481760f1c3c614d4b572b48afa25591a632d8b562d78de73798f092d5cb563ce96252d5d0720f28b5616f8e113ced7368fd9719384d0720f28b3e2d58dea17d4b5f7ae8e1281849072bc8e9e85089062ae422302c8a56091a46e99d82369008ad2a7299ca3b199460c98ab63b08222a08808201f81762d788964114b5f9358bde17d95da312422302c82462b483262ad82fa29582ce0a0a4026728ec62bc96f62d7822237485f60dba4fa38ccb4a0e342239008a5609182ce0a08ad20c996f60b282a276e9d267749dde6bd8202176804e0889d463ce840e3dd9aa1043cffe3c780d902cce320878ad20c982fa38c821e0c780b2043a96a05e4f0f0bc91f247b8c2d3a9c28243c4de7002926102cce32087831e65199ca295806a07797fa04a828202c80ae2bc99da3798a2538cc2467494e1312a9f9921ec87aa7d8815379ceaa3a9853d378d9ca2bc8e1237e8eae3794b5f8928b5e37e49b729599caa2d89b63ab8de659a49b72b489b63788a56a2d978a68882466518f6a2958af299d82ce3b092e2384c27a0a08dfaa91837214b4dfb2b4828231ea575379c3720dd853531ec27a439490731e890622e4ddf0738349376cdda9e2a03a7e24ddb7ab9eee1279e95375c2861a7a3968f19a5627eaa85355ca1662f4d5300585bd339e106389a0f12fec4060fb9e7919fcce69a1459719fa21616549c30afa2f691489de3a247df2b495d50d3ca368f0429302989c251e8732270947a02780a61f1869a50587ca151864e53782924f08a4215b94da30387de4fa830a0d4834e9ef9a1e13a89fe53894c2a0f8d562c7893e53547df53789c251e809e1f1869a50587ca15b94da303868250d85460a493c202794de02989c251e8c9e92390c6435a2f642ba39235494e2198ccc20ba4293270947a0278dde270947a1cc80a5027c0a6027829227394d50a4c6621f794de28c8e1250d89c251e80a6027a9724fa827637f82925058c0e5368eca538872a8e4911240f8fb61a782466118e310a4d4de28c809e2b1829241598762c046635378a32270947a029809ea5c93ea384943637f8662505aabea7298765388abe85347df5378a32384943637f8e3a43182938bd89c251e80a6027a9724fa8e1250d82928e494e10a4c0a6270947aaaf809f5378e1250d8dfe4f08a42199809e38e8dd643687de535409f2fd94de270947a0a494d63b494da3038c0a50594961a689c251e8ece5388ed2536809e5378e1250d93c2199826e2fe94c2978911a4444bfb2948832a698f622558a8e37ea17224485068294293) (ReplayFast.packedGroup 2 0x85a811602ca9f65a8403703d80126728ece3b1803602ca9f500dd94604789566728afa00280f603c80123b18a562b4a402091803685a964219682360f3a9be1f8822210c843e1a88a1e2888cb63298d1a7b59f5e74ea0ae82ca9d22e3805e6fca9d67438ab62bf423703d80126728ece)) (ReplayFast.packedGroup 1 0x2cc65a8b240136728ec63b3801203d80b2a7d8291017c37a0dd86ed00dc03603d80f200499ca3b38ec6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,16265550367),(4,66962073),(13,34284581497),(23,17205419656858),(39,67479696),(41,55669904),(44,4476815288858679),(48,2273100658525699920039),(49,26757124263),(63,25807876639),(66,4366956332743993490),(67,11439871954783236),(69,31752735),(76,13766483845257),(77,7296518382493316),(84,3500503850672786564),(86,4512023977606591631),(87,4511425704497862283),(91,3523669570886154),(99,6838846670840452),(100,1921962380578309609604),(101,14321486209675),(102,7929694120066585),(104,3416945931858969),(109,2032983180077932249625),(110,6836922119429764),(117,32405533329),(130,17614225297929),(131,8601641915870372),(134,12252775786643),(136,44380808),(137,8987437623766676),(140,6836921314907270),(144,8742968261692),(152,7507624615810182),(153,6766276477501504),(164,108688),(166,4263983551901215),(170,51032406075),(171,15421669438041),(175,211791),(178,24736245896),(182,7009610039469810697),(183,17060085274),(185,17484862287928),(186,17626474054331),(192,21380015758),(193,6838846670838916),(195,12875144177811),(196,6838640511356036),(199,75916),(204,3500750621911618697),(206,57775756),(207,1173121463805031446),(208,16591650659985),(209,34288006839),(210,21381065870),(211,8743236697113),(212,25543128206),(213,25543126158),(214,13078081645710),(215,20079519484420),(216,39487557129),(223,31720020005),(224,31455794829),(225,34288812689),(227,30645766788),(229,21516454481445),(230,32274502889),(231,20217226874374),(232,10351222039006726),(233,20217230544390),(236,32400839310),(237,16317309628629),(238,8988600884613774),(239,2290928691128840724),(242,15829951401606),(267,114353),(276,15347163402375),(280,3321100183190708871),(283,8459658733853248),(285,9681784869),(287,29039080084),(288,20492646372874),(291,31455794826),(329,17626477186711),(342,20287294825000),(352,16587335958073),(355,21035958691349),(356,10774260350215723),(357,1108914338275098898450),(358,12428826978315801),(360,34426707131),(361,1108916347364581606434),(364,34291180225),(365,4151347050742367386),(367,16655125669522),(369,72387552950988692995958288946182),(370,50615578143),(375,32941109914),(384,1903479815300374883343),(387,13237654554444343),(388,8494029228561041),(395,4006810751191576243),(397,13081444705446),(398,8177644760814215),(400,30230747679),(408,17626462254703),(415,8495610722096329),(431,25545963059),(435,2309849960702910756523),(438,25550480554),(439,8740407098905),(464,50687647),(486,4331345270793338921),(488,896326703490644590106),(496,17553723327163),(503,7929840842391194),(509,5984763092229461065),(510,17626476165822),(511,11406618723912196),(512,22278551144964),(513,3523669155652612),(514,4295673070036801190),(515,99938913),(516,31865278661),(517,28506688132),(518,30654171780),(519,32935873173),(520,30657317508),(521,8323796319769),(523,6838365632406157),(525,32798240409),(527,16592452820682),(528,4476743347355161),(530,32805062804),(535,32400837777),(536,109196),(537,15489718126728),(538,8495814055645838),(539,1903479955075793977402),(543,16524004139688),(545,16524002021513),(548,15970888681608),(551,8847113526539938),(554,34288812727),(555,16522789875376),(557,32808217236),(558,31461054090),(564,4258306848361576504),(565,27702154890),(567,31858448010),(568,11687544482993164),(569,34275423914),(570,8952249627274897),(573,11760047558270534),(574,4601426640566318746),(575,14539887831195150),(576,17557083487415),(579,13237654560997929),(580,16383207118022),(581,14321487285390),(582,16383207117966),(583,16383207115918),(584,16383071587470),(596,6056750865802366991),(618,30254925972),(619,17556542947515),(620,15147331848340),(622,16796599290004),(623,16797136160916),(624,7444423398232464973),(627,59078297),(628,6674118882329),(629,3465321331036290591),(630,26267917777943),(632,8743629372953),(634,7588219999861902358),(636,61923900),(644,62245035),(655,8670639898832007),(670,61923899),(672,44380817),(673,8531211577296034),(678,31865277060),(704,24202299093072),(705,47270115416),(706,47270115408),(707,47270113360),(709,34288812731),(710,30256771280),(711,34418833624),(712,34418833616),(713,34418831568),(714,17692776320168),(718,7011619336587609122),(756,8177645701632135),(762,2051487103507484191878),(763,151305),(764,121457),(766,5851883828957705),(767,4265433113072184),(768,26128990634555),(769,17077420606),(778,12674635349135400),(779,13353362459780),(780,8495335842613384),(782,22723506829),(788,32273436840),(789,49099411),(798,1182643179314186465122948),(804,47270115353),(805,67196068),(812,63036067),(813,123117),(815,59091664),(824,19664927485471),(825,9023997977327673),(826,31865277069),(827,25549692993),(828,16520375747153),(833,4476745898278425),(834,22989052548),(836,166693),(852,16655125669509),(853,2032642351959262435972),(883,74373),(885,25953922713),(886,16241463478332),(887,6238580965450381),(889,4330504082803708512),(906,51034757697),(907,2201175560589974042),(909,20218437193225),(911,131137),(922,4511425704497851021),(925,51033200700),(927,26195162865741),(928,13039342139),(930,26267917806702),(931,17557079818423),(932,26267917802558),(933,4475983137628191),(937,4439367835569164935),(940,8949636802314815),(941,17626477227198),(942,17626477223102),(943,17626476174526),(944,17557085609150),(955,27020186634756),(956,203559),(957,28630921873),(958,207637),(959,572496579138410235064342),(960,2713671753022998),(961,11300861594058266),(965,203529),(966,207625),(968,32273436867),(969,2292129433137478712),(970,207631),(973,201493),(975,20217230544935),(976,34405909049),(977,26267917517343),(978,25854782762537),(979,17553581766303),(980,5174429134292276250),(981,12426138184068104),(982,43109365848),(985,59078292),(988,7892860485521439),(991,1034912775658805414404),(992,3699312250589700),(994,199463),(996,188199),(997,20557596464134),(999,32274502821),(1000,199475),(1001,3876957477182025),(1003,211767),(1004,17623909749816),(1005,215863),(1006,22073471694875),(1007,8330248763451),(1008,2291808919853232183),(1009,211771),(1010,213819),(1011,34150121537),(1016,222017),(1017,1040343316454307327128086),(1019,201541),(1020,203589),(1022,207685),(1024,7516303143849202714),(1025,215881),(1026,22005416229947),(1027,2292093693768267320),(1028,213837),(1029,13237654147853849),(1030,34291180215),(1031,6836920374336134),(1032,17624450814056),(1033,42966744120),(1035,217935),(1036,17487018164284),(1038,7444104811786046486),(1039,215929),(1040,290681581417453893118873634),(1041,8988539689996432),(1042,208745),(1043,208751),(1044,99654203),(1048,189281),(1049,14663329325702),(1050,8175442375035913),(1052,8174891275718697),(1053,6767926818665001),(1054,7085755747341444),(1055,34408063041),(1056,2165852240133261828),(1060,17614509204009),(1062,26484222605),(1064,4476743355233823),(1068,17620128800333),(1069,37558921),(1070,22845618213),(1071,4439367835568381575),(1072,1043991537519855418902),(1074,2292093078379984440),(1075,2202022051672520760),(1076,1466518283259347250729497),(1079,16658615854233),(1080,6838365632402564),(1083,14316372037767),(1084,4439367835568378503),(1086,25915982639152),(1088,6838846670842509),(1089,29661761),(1090,16177579509908),(1097,2183901960056381496),(1099,92324440),(1106,2143575159334322085929),(1107,61921345),(1109,6592073953781907),(1125,16792699097748),(1131,17626474054327),(1136,24202298039885),(1138,17615853013034),(1143,1681505132091699915806),(1144,9021514938612273),(1153,25953136823),(1156,298910405483810527054027113626),(1165,66942642),(1168,2356399798393568840847),(1176,8458015777018444),(1182,32806906564),(1184,32805061303),(1188,14822876119068697),(1191,93843),(1193,5357936427679256),(1195,8811240487490714),(1196,59091601),(1205,92336737),(1207,16315018463380),(1209,17548210688662),(1211,3064108772310022101001),(1217,14183106921041),(1227,9023511720973965),(1243,22967089928777),(1266,17626474857167),(1294,11694768223461453),(1297,59091656),(1300,42979328574),(1301,34288793271),(1302,99926616),(1316,16520375771217),(1329,7895474917122637),(1332,529875341137587553456132),(1339,109210),(1341,17623909746744),(1343,4349084185837275305),(1352,6415121025106489),(1353,17487962426038),(1355,8177439543233732),(1356,17617734161467),(1357,8398297149500),(1358,49114793),(1359,50691241),(1361,17616926754872),(1362,7434745706555),(1363,9859947973849620),(1366,51032408635),(1367,17614213505579),(1370,7778344149051),(1372,8494098757800584),(1374,48318100),(1375,26130477269564),(1377,6633563740605292617),(1380,16658615854228),(1382,15489718362759),(1385,26129804083772),(1386,9019316715675661),(1396,17209723291290),(1399,16799417840788),(1401,30120423513),(1402,34421659713),(1403,51068574273),(1405,8670293209736358),(1407,31327619716),(1410,7859334123912744),(1414,34157218490),(1418,37821063),(1423,16312470165133),(1425,21998972989481),(1434,28639315097),(1441,2346201817042747686455),(1442,32400839825),(1454,47403014715),(1461,2032642351477284998276),(1462,2292093904229543992),(1463,92324377),(1465,17693176595135),(1466,4476807367376410),(1469,12531010440324),(1471,16798338863764),(1472,3417358926102041),(1473,4403583263815313554),(1476,21998972465193),(1477,26130475169852),(1479,4475093413555743),(1481,4042486463483641896),(1489,31721605260),(1490,64345812),(1493,34290130107),(1498,17205014639759),(1499,14539888233579039),(1501,55465244191),(1502,7048441742037636),(1504,7778343100475),(1506,60141781),(1511,4620674416381623438),(1512,26128587981371),(1514,8740409720346),(1515,2217507271441062613544),(1518,7516092999688821260),(1531,3887010409665821159958),(1532,22990364813),(1533,70020816418556270830014064233373536838),(1534,13766481484425),(1536,32273978024),(1537,92324432),(1539,50633409079),(1542,17553716247736),(1550,21998972203063),(1561,30253334161),(1562,19493323295),(1566,15967660886057),(1568,22860036145),(1569,49888910),(1574,2183901135422660664),(1577,2143143165754999853604),(1582,7048372756222596),(1584,29976777892),(1586,13237654830219801),(1587,47276409424),(1589,4476743352091195),(1590,33612203679),(1592,33737496202),(1594,50675353),(1595,14183085425233),(1597,15420035998287),(1601,8988945424400015),(1603,25953923217),(1606,1894190812847936004),(1617,59089049),(1628,30784706186),(1629,6489025786398395913),(1631,16386830994574),(1633,16522780926048),(1634,8953350880052878),(1635,42803341),(1637,9020686553354812),(1641,8351983786350221),(1642,8494780439924777),(1643,17205014651546),(1644,9019316173556233),(1645,32927468173),(1646,4476744286105113),(1647,6836920775150724),(1648,18973426985476),(1649,2033040460780343672345),(1650,67224217),(1651,55932569),(1656,54357663),(1657,16591649604241),(1661,2291809883942841887),(1664,29046966420),(1665,31319214733),(1666,8313700577473049),(1668,16588422853265),(1669,14320680120977),(1671,27833745050),(1672,55937177),(1673,17624583205033),(1674,16591650660033),(1676,16042560686760),(1679,9857680237408788),(1680,6674528890393),(1682,15691840557700),(1683,8316176096614425),(1684,2199422119911302156368),(1685,78476),(1686,4583483298533962906),(1687,29583836825),(1688,8458914519942801),(1689,16522926196369),(1690,30253352593),(1691,32808217284),(1693,16587347816593),(1694,34284602040),(1697,34418286756),(1700,8811377389573274),(1701,600867924395233461967372),(1706,3608800586126086153),(1708,4476745909581886),(1710,16240656586788),(1711,25953919129),(1713,34276210354),(1715,63014509),(1716,11565311006345),(1741,7257891174389775),(1749,6486037373407781),(1759,4185825808144715817),(1767,13766481745545),(1769,17557080081079),(1788,2003119425784651268),(1789,16241434845221),(1818,8597104271353904),(1856,8315216172996622),(1868,13079533614643),(1889,22845618189),(1894,31720003621),(1916,5840507096467247620),(1918,7472853366677513),(1919,8601302889474189),(1972,16106311734922),(2025,23666968716),(2027,8316592448919611),(2047,17623369205864),(2074,8493819694731312),(2079,4602484093718705294),(2119,13838831399569),(2124,2292093078379196447),(2127,8952115276639382),(2128,8811378329066123),(2129,19670830431770),(2130,49888918),(2132,19662508932634),(2133,25854794034713),(2135,16868545252552),(2136,6597218146120390159),(2137,2183160402529759764),(2138,66928281),(2139,17626474052795),(2141,16383207117454),(2142,17623906076732),(2143,2292129427896170521),(2144,4042275287327608890),(2146,4476807771352601),(2148,7118946850904203),(2149,9859951067148820),(2150,11760322838567497),(2152,2125489689979423114394),(2154,41757838),(2155,25550480532),(2156,41755271),(2157,25146769049),(2158,217929),(2159,17551438220433),(2160,4511425704485265035),(2161,34410422441),(2162,32944531635),(2163,4476743355236923),(2164,2217759650044795243656),(2165,2039044390767062559),(2166,109215),(2167,55675557),(2168,16524813650120),(2169,211743),(2171,53310635),(2172,51728549),(2174,32805065364),(2176,14937676148390),(2177,32274499755),(2178,31858448013),(2180,52529829),(2182,33604335282),(2183,29035413145),(2184,8354875116201114),(2185,4331810036355540122),(2186,65919716),(2187,8354394079863962),(2188,17205419664531),(2190,32275028708),(2193,6489412817049899047),(2195,17626477194911),(2198,28641167508),(2199,49102489),(2201,6697691338010143),(2202,8985096327357593),(2204,164639),(2210,29175936695),(2212,8400046965308),(2213,17626477220583),(2214,14868144796308),(2218,4476539746942012),(2219,19662509981206),(2220,213885),(2221,24274380306492),(2222,15973171958408),(2223,67224280),(2224,4476399750772767),(2225,17624591612105),(2227,2292129221737740344),(2229,49114783),(2231,26267917774367),(2232,55915673),(2233,57750681),(2236,26267917779511),(2237,211839),(2238,196449),(2239,24266715723320),(2240,59061396),(2242,7929841245044377),(2244,26128994566715),(2245,25550483114),(2246,8988677133927586),(2247,25146769041),(2248,17626474853023),(2249,19662509981209),(2250,220001),(2251,16797136956100),(2252,66940575),(2255,7426232457638476860),(2256,8989020060222626),(2259,17556546614943),(2260,8989294401258658),(2261,34276195990),(2263,30654171797),(2264,49102486),(2265,13081847623334),(2266,4601426637876966541),(2270,215833),(2271,181017),(2273,26220769937),(2274,25953123990),(2275,33202468511),(2278,67231852),(2279,14663336674463),(2280,93855),(2282,32397163673),(2283,59076255),(2284,6777679272678298168),(2285,13237654829437496),(2286,34274623126),(2287,17624591612049),(2288,8743236710462),(2289,50672264),(2292,196473),(2293,34426683966),(2294,4620675243831819426),(2295,19364385929),(2296,128660),(2300,26328300025904),(2302,4476739051877944),(2303,57767572),(2304,59076249),(2305,34426681015),(2308,29712021170),(2309,14661984791700),(2311,17555863728311),(2315,17553716247735),(2317,66942647),(2318,25146769038),(2319,8743226719769),(2321,4474699529753),(2323,32946903764),(2324,11759150178277958),(2325,16593392079502),(2326,28321164849200),(2327,34409579057),(2328,1700275777848295575077),(2330,196465),(2332,8600679573180578),(2333,9857679023157780),(2334,32797451427),(2336,5912387943879447048),(2337,13248581618389529),(2338,5984586550283639308),(2339,25854790888985),(2340,13237652943826473),(2342,51304494647),(2343,5921439236297348),(2347,19318913398840),(2348,24265498044424),(2350,28321164851248),(2351,16797136145044),(2354,34288796343),(2356,34274623129),(2358,49102478),(2359,49102481),(2360,5984586550283639364),(2365,34423030417),(2369,49888921),(2371,10351428197436934),(2372,8743629372950),(2374,32126883466),(2375,32805046932),(2376,8386961865790094),(2378,1951427610150745147714569),(2381,9023439091300913),(2383,23932512403),(2385,59093200),(2389,56966798),(2390,47270109209),(2392,51304526398),(2393,51321306745),(2394,6836922120737924),(2395,7366887130079885),(2396,17556546616475),(2399,32946899093),(2401,16589365548174),(2403,14321480442504),(2404,22989052553),(2405,8743639363646),(2406,19257708261896),(2409,26267917808190),(2410,32944015572),(2411,7047339814490758),(2412,13081841052814),(2413,2292129434739424793),(2414,26267917808238),(2415,51304526446),(2417,16592989691590),(2418,34426713271),(2419,55465242143),(2420,4511425704482642564),(2423,16930540704406),(2424,26267917541967),(2426,51304524910),(2427,22994559117),(2428,17626476148383),(2432,48053902),(2433,59089097),(2434,63292105),(2435,34284602015),(2436,59061388),(2438,19364911748),(2439,16589365548230),(2440,30654171789),(2447,38401764895),(2449,181071),(2450,16040140556436),(2451,28505885316),(2453,7612491477888145),(2454,12667106699409),(2455,8317829131065424),(2457,8316172467755113),(2459,33200091796),(2460,28506688141),(2461,33191962760),(2465,16383207118025),(2468,17556546616507),(2473,6903320874266694668),(2475,62969916),(2476,31862131332),(2477,34410429609),(2478,437583886957012145032891756057),(2479,17211460253338),(2481,2217651774209269243020),(2485,4367909821669803170),(2486,13238067549745208),(2487,8740416812575),(2491,17624583206584),(2494,17626476176062),(2499,28963814796825),(2500,17622441763019),(2504,9023791846235824),(2505,32274470565),(2507,16383071587487),(2508,3500820990655270020),(2510,1173570163732780195902),(2511,29712021175),(2512,55939717),(2514,34275423922),(2517,50675345),(2518,34418833609),(2519,8743639346719),(2523,49888913),(2527,17615852960293),(2528,15421656855129),(2529,47276933720),(2530,31719973413),(2531,17622434922126),(2532,16588423123601),(2534,8988945424144015),(2535,34426684080),(2537,26128587978811),(2538,34418823825),(2539,25543126161),(2540,14595412521561),(2542,17626474059454),(2544,185097),(2545,12706511497464836),(2546,529875341137308364835844),(2548,57753236),(2549,49888915),(2550,1118157804304783669304),(2553,8740415765559),(2554,14321487258247),(2555,15969947823752),(2556,25550470798),(2561,26128994564155),(2563,6836920374337156),(2564,2365785303046307806370),(2565,4277481785309874312),(2566,57753228),(2567,12114126246023),(2568,15147331820165),(2569,17555863724191),(2570,8177439543233672),(2571,31863707274),(2572,2198916836179791387780),(2574,4349083704390656648),(2575,29712021162),(2576,57767564),(2577,9859946764315668),(2578,53558387716),(2579,55932564),(2580,32805857988),(2581,8600133714397829),(2582,24204447887437),(2584,56984223),(2586,47276409436),(2587,67224277),(2588,17624583208081),(2592,11704359483916),(2593,9023158443348540),(2594,34404386956),(2595,472228294004988576159264798),(2596,31853726349),(2597,16243344099390),(2599,59091652),(2600,7297072978272909),(2602,7048439730082438),(2603,34405959820),(2604,63036099),(2605,56732355),(2606,8390129538359918),(2609,47270109257),(2610,7469138483677260),(2611,11758256689549838),(2612,25945781393),(2613,62248101),(2614,34418833561),(2615,185127),(2616,5318195439232651304),(2617,1034912775658805415430),(2618,8809174870084250),(2619,20217629527567),(2620,7258857692535430),(2621,20218434833926),(2622,20218434833935),(2623,6489131755068493864),(2624,6489096157701104168),(2625,25140472974),(2627,114368),(2628,20218434833929),(2629,6768202503454263),(2630,55677125),(2631,17071109663),(2635,9293627406422532),(2637,3717731402918428687),(2638,15829951401609),(2640,26267917517371),(2641,30645766793),(2642,61164169),(2643,19662107328025),(2644,21043878585874),(2646,30645766797),(2647,31316855437),(2649,12804818029197),(2650,59085457),(2651,51191949),(2653,51304497719),(2654,6556063871077508),(2655,896254645896069791254),(2656,5922471102452356),(2657,62215845),(2659,64078549),(2661,30256767175),(2663,59091573),(2667,1173551972242431447611),(2670,109243),(2676,31998184587),(2678,6556962062936210),(2680,14868013200017),(2685,55939225),(2687,3898583485611839620),(2688,7083486392946823),(2693,6977933679333511),(2694,28368253588),(2696,31602348200),(2700,16934844335766),(2701,8315629300930608),(2707,25147043494),(2718,4185826977995100295),(2720,13288005784209),(2722,47270107673),(2726,466143323772083784485844300310),(2727,25952349841),(2729,64072345),(2730,55915125),(2732,4330502427355947597),(2735,34276210329),(2741,4331844943831703694)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31774,get4 s31774 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31774 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dfa869094c25290552073b4a4f547bccce79a51a791ea47145ec48e14e49c333389c145dcc0a3c948f720a893a33388f696e516f0f5a01542ec21e553509b09b8dfe923a52a966508f1dea76d177cec64f2424b2b5824aaa98a4e0bc85de8a6508309489b91f0cad21f041ab06aa1a9412c71697386569164ff71d18dd53fae60a17c4fe706983493e8c6f68fe4f9709b8fe53ccc1c2936450714185026214f2f37d8e463268aca6a5816aa064f1f1a092053c4ca7227a452799585268744d5f75f840a74f4c63318a0127d583d27b34c633189eb60f89e7d318c3d60fe9f410a7c02e00f829ea8c4c2b7d684027cd4c272fe9b31306c24655e4beb74f840275f4b3b256a685181e37e68f443b2e88d5e32b43a30258856037a7c230a40e342e80e232391190d9cbaa98842db04f88f23e58481038c43a0d982da12784b23238f3a7849dc277d8bc687c90c60f384421079afe7869d7a2f5809a2ce9e162169976421908e3e28f1a0e8860677985ce74a82a601380e12cec07e078a64e05e909a2b581460c9443b0d982da12784b242e8c8e4469e12770843a87c462728986262fa4b3734a8bda23c818a335904e3cb481f020a5d1043c0960158b96214810e77c47db3fa8fa245b43630fd8361164c06a076a6190d9c2da12784b242e8c8e4469dc20d983ce10f84421079afe7869d7a0d8cbd621580562e5991a0d88ca2a38436732390ba4468f3a01f82da12c849e770a95e66d9e1a0d99d2a1649df61709de60809df60188b9678a87ba1f68802a128ff51f6c8562139afe78581da3698585164de2638987da21188566bf81da16447db0188b9620090823fe8c9e2cd908e30645937898e2604a813202baaa675e83f25dc436712c849e77099b6789a95e78685d61739df6779836621188566bf81da09181310d9ce2612c849e7708b960d98c9e30a8c1a0fc8bce75e84fa78843673708b961f68c620d990863e88b3a1648bce783850278842db42e8c8e75082da7648f3a76584ca762843a47b42db32390ba75092422079d9e0b6884642e9d420f39d961329d8a10f841e6bc9d6e015809a49b48030188801207d0ba7508bc62079af24319179207cc2676490ba750a1f20f382da211881e76c85e21749d227659d8e01382a61328202762841e75b809a3c44c2742e9d4287c843a45e481f42e9d4287c881e75b841e45e481f2e490ba750a1f20f382da211809a2079d2201382a60388f1e4129d961329d8a1109da6389a245207cb9242e9d4287c83ce0b688461739d9676384ca1819d8a1109da63898bd6309a50d0b6d0ba75091766bc917a49a83ce107843a75b9d924b89d9e469881e1749d22763804e0a9820267082da3cc52e345e90ba750926a1109da61079d6e45d9af2026843a76483ce015885649bdd9639b9db217885d27489d8e0a982023c4c0e20b68f1149ad0ba7508c8e490cf3a47bd9b6469ddb239b9d9545dd17645edd8a1329d9545dd0ba7508072323843e3ce81da6e781790b0c0aa0b0812145cc3de2f580a2a39516f080a9513cecf3a6f59bca12c9be5446dd4275884b275350e7020881a87e8821436dd9a42ec4d642e435b2f58359431c07269250af42b9d421349d9542bc4ae1299d4d309e8de3094fff097a51d3ddde522159e3d3dadda612b9e193d8de629999e513cecf3a76a84ae7874f3b1379d8538cde6e7968e26782427b09e8e323c284c63c3c49a7654f0b6f584966f24e3309e8e327624e9f2d88cb938cdbce12b9dc109ece323a7827a12598813a7ce327629d4212e9d9538ccf0e384807e2ee817a76582fa38c85e20c98f0a32e4e333c3807e05e8e12a5b998e38c9d8e1738e9d38cd9d2675814e0be8bbaa24858a32e8b5231ba1a22ae8ad60c68e313c3c07e05e8e122ee8f0e0c68f6212599de6768f393d8cbba67b99f23cee22a8504f0f01f817a0be8e122ee8cba3a783263c2cad65d24e9f947829138cc5ee1bf86fa1a69825384ce1238c9daa1259e1d38cc4ca1279d95384dd8a77584b27704dfb65581165ac93564d494be37ce1b24194de386c901d06cc1b295a4c7f3b6a2bd307c26e5fb495729489569c4a685276d10e3d78e4e276a2ad023c08ea154be7069a6012d7e56a289415f1c6815d29dc71a5dd86f692e42d70928a4e0b54a6328c8936298a8ce0af902e41591162c08a669694a6328c8df629d8a629ce4b5709f88792bfc65a60e49b72bda3a284f490703b81065b548bb9ee979d1e5c79689ca32521ec1a686a47e309fa1aa13fa5051f7cdd255f445b11697be1bf97e632d8ca678746ef31f88b917cd9ca0048ed9116c45a1e0981211b97e5116d8122be845a592800a5f944670bb89d1116d43e1d2926a49b8457373818d0f1c2f21cd87dd0eec30a396876a1b9435b0e7a8de30743237fa88566d3428319b8c1637d989909edd8a77084a275142371de81c23b08aae2ad89222878359057ce461bfa3f2969411f0ea83ba33f924103de4b22c140f387b8c76057848d) (ReplayFast.packedGroup 6 0x2789e239e8e8a15ba8261d082f22bd86ae2679a5a3928abe2b5a7824e193724458722497511737da73a40bc92e4cf4fd77f29f9612e9e993a2c09e3b4a8628af412302786ae26781222ba8ad23a2a60e40b4e8b029812327881224839216312c93e28c97811e6d21628c8ac62c0905e40f87e6a23a3b237491fa4b49209048c09e39e8fd61d4953e2d28b5a312809e3f5a8b28d58e8a1e087e6007802e44581229fb898a524879a6b3a1191e6d2621e697ad445e7560274fd702787421ab803e2db85be2d98b4a3b58caa3f598861f284ea6b39fad3f5c74a0274e8ba18809d39ed8ea02740a74c19209027ce8a39e80a6445809e2788b662d692f23f591be483a33234793963b991ed46fda668eb91393f5c00a4d19a664594e8b39e80a60278e8a4999a664514e8b3a2809e0298e7a4bc92563f5a2b246f9a665e893454bcd186699938d495c70640251bb24f918539ed1163a280a639e809d45eca5aa78a11d39ec6f639287e64b5a2924168dd28ac92d25569379029c9e23a2809e4458e7a45e91ba1ab87e639286f68a48dd24b480a546eda1249591ba8cc80fe4d8920946eca3246e8dfa4709056879a3268e8921d495ca321c3a59546ed1ba476892e635517b39e9116027917a3bf91ce4d192564e5a332002920d495cdf690fa3a2483517b495809d39ed1160278e8a39e917a495e60a684917d45ecefe49991ce29087e62bf8fda40f860e37492d24dc4effa5a8efd39ed1160278e8a2788a3245e92562c3905a8ac8e4a1bd8ac639e8dd2496525724b92554b4ca4aa14517b4b4936245e52d31968dfe28c87e6007803e1fa803a00b89762bf8fda3f7903e8ca8e3a4708bf654ba8c945ec6ae0294eff1f9801e1fa802e29492f225b8efd445c09e4d89381435d20e3a0c00a4d1493ba16a6464db409f3a08aea1ab899e2b4809e24e902f0bc9a5924ecafa45e893a485939a002934924ec09e3a289e224e932a4e79202445902e866934d24ec09e27890d647e921e24ea9ae47f50d72d9917a2d6809e3478f2243580fe2788c0a7958cce46650d72be800a4c0409f3a2809e4b4930643552d32b498da06992d1027d35a4c1877a85289fe027a2bd4b4e1aa62189fe3a8a2bd45ece8a3a0917a4d492d24d6c01244c919220991394b4cec64b453534c191922b48b6e1ab8b6639998da4c7c116482517b0e1897a2ba86ae2678ad26968cbe0bc90d74e080fe4824e833a28e824c7932a1bd8e4a1f9a292374884a4c54e834358e8245e525b1f9884a497524f0a5835545ec9e2435917a3a2411f1dc8e1a159811d48ac49a6fa51b37f7a03e127a0fd298c17e298517b24d8e4a1bd8ac6a31905a8ac8e7a37487e64cf884b0978849435d34645f9392002920e21e90cb27fa8b64dc4eff048888d3a2d15e3bf8e8a4ba917a4d9922a4be89e24328ec64bd9a662f98c0e4b2924e28e893a3d290d686ea48203491b23fd92d945ed2fa3a292ea4d486ae2d98b6e4964e8b4be89e24d6936a4d4917a3a2536b24b92cd45ecac24b34e8b4be92fe37d8e4e28c86ae2d9803a9ce8b021c090568bd81a63a28cc233392f615c91794d6cefe278935a4d9d1f203f92f94d6d35a4b292da4d8ca4aa2d535b48a92fa24da8c6417903e3d2a3324934eff4578efe2a091b1432e86e4b64eff4578efe4bd90ca4ba897a32f92d9432d2f64b387e69e48e824b24eff4be935a4d8924e3bf91f2172a48d3bfd2fa4d8924e199826e37f86ae00f8b6e16f935a3488a4245789e22b793663c892ca20a90ca3bf9aae6a286b26a650cb1c0877a43292fd4d9cd224be89e269992ea24f8ac6626536345792fa8e893514d7c9aa1789a6d4d6d15e4be87e61fa8bf630292ca046889629292d94d4c0fe47c5307291a8b54bcc7e61fa8a5225b94fd4b4e3228af529b7839d3277a437f0df9ab949ec3ca150525b3998ad263652031c38e4e3338e9146fd1865e8916545ace5a446caea2b482fe57449e34d687e6a27927a4da911a46f89e24b4935e45a92021c688424d9516b27892d249e936a44691be4d78a3644b90568bda9764968ac64d9a1ce4a6a43a069916949ed2f244691be27892d24d986724d78a361f98ac644b905a41ba2b23f893064a6983a8c4925a3748e8e4d68a9249e530739690de2b593594bcd36627892d204592014b8c2fe1df49b7295827e26d511b1f99a224d650df2bd830a57449e3278a9ba4d64ff72b39a5d278c9e2480a1da4d649e300f8b6e27885be42091be496929a1c782ee3fd89d24d750db1a6838d420c7e62db869e68890dd3fdc7e6a279359278cff646f89e24d786824a693661d0920209aa5124daa41e4d88fbf2b18fbd413ca4e4204ff7278935e4a6904e3fd9369413cac61d0a6de48049e3900929a4d991be1d09202413a42e278504f4d98746278c9e24da4cdf4369119336c9266859305041c10607f4b333368b323374f9b4138f992cdcc5e2cd526f2e18856200526b021838d371cdc65498de9490c26e199a846)) (q (ReplayFast.packedGroup 6 0xd80f64aa80a74c192a100dc0f621a80a600d90ca8e242970c283528e3990500dc86a03d80a606080364738a424ba829649988ae4dc87e62b589be4378dd2396860e60393950a5c0f621a80a60a5875a90e864a22bc25e4dc464b22ba8b627e859e1b6850e19248af0078b6e2d28dea167953a0e385f521ac0a606089e221a89fe22b911aa2d8e5a4de8ad24e18f2e4cf48af22b886a27fa2bea2d8ed24b648af029886a27f830a22b8ad22c6897aa5b832922bd16a1e0886a27f8c7d21ae3620294037029a25e02980f6060809e4aa803626d428340a911223d40f702980f663a809e0a0a75645447d78cb85e226c42838e289fea2d87369fca4de8b5828200b801e0498afa06089e22d68b4a1f5855e15b84f6313923247b898a46e838e45247d7007802e0498b5a2d287be1a683ca31392320e390710a0c2820c2a8d21f58dd21f992d20a447d74d891c61d08182278925e37f86662b1902e449428302793624a840f7029818228c809e27887e61fa82824a187d646a867221a80f60338ac62c1905e22b8dd24a88a4a22589ba2fd929122bc18228c809e2b18b06417903e18398ca4918df68cc92c103dcac619c8a321f980f6087a25a4a8486b46a928e24da8c6417a37a40f905628c8ade1f987f649182968cca14a86a92c21c08a611fde59a923909a21599f91f5c09e02982821e6c7e668892a10afc27e9eb428306089e20af87d60a092fe37d8e462b18a32a2d8a4a4b289369ce87021e642831f582be06089e2a2d8a4a1d8a76e46691622b18c0624d82821c5913e54e91451f5c7629db82911e6e76e457457b1a2aa4d0afce5a4378ad62be89e21f987ea4cf892e8ee89fe288a5f28d38eea3308d7635b8fa62229315029c9e2029920e0af857a21a809e47a87f64878e5a00f801e00b803a1e691de0608a322b18b02417903e1f585b247c47d71f9860e37487d521ac93644e9a1247e47f702791ea06080a60af857a00f801e00b803a1e691de1fd87328ea47f747c87164838a329f9479b15e809e47a88361f98b6e2d29a2237a457b06080a602791ea278803e007802e00e920e467857a47791161e68e8a8ff479b2b18a322c090568bd859e90da412959921d15ecac628c91162c0905e40f87e6855920a37488490afc57a4858b662d28caa0af9e6515ec7e646f809e47a89e2029920e485893e060919e15e8ed6007803e00e802e0d191de37f86661e6457b27880a6483921624f8b66060809e47a801e00f803a2d6802e3308d1e3ab91fe15e879a199a74a16791dd1f5d04e48245c71daa76d15ec92e2b089c62778b02991a4510afcc9a47f42b30f28531068c09e45441873649e4d060d19202792be4d381a20ac93923368ac2897921a060932a45e92722c29056973939e1d9917a49c9a12847a25e48681861a9a385061d2fa1c48eea78e41830ac939228b89e220a81a24648cda4d3809e4af8ade15e8e5a060945616c92724be89ae09d980637b90568798ce240e418302792be27891924d381a20ac857a1d98e5a4e48a2e20a88462b08cda22991222b787e61f5939a25fa85a24e9056416905e3308cca33182be40483463b0a8ce1fd927237b8186060827627a899226585c66ad457b4e48a2e4e7857a4e68cce24e457b15c939e28b882a21188a62b791c2415905e41ba1e60af8fe2a33936e05f8cc215e927209d8e0a3c4a14515ed39e0078b5a2d2886a48f8c4e0e3987a19386924be871a59142b30688ff64e041a34d3857a4e489e224b8ac24758a36464809e4af91c2416905e404a37a06892fa93791d627888a602792be486826a04891d60879a3e0ac927219a953a48f41a32788a36470905e8de905a404892e2b088a6464809e4afa4de486856a1cc87be193a47608781230c7816a238409f048809e068921a9d59191068cc4a04888ae4e4809e0bb8ac638b91d69b789d24e7871e0684e2f1f99a224e04c4b278812222b93924e6893e2b1956922bc12215ed3064e041a39329271048c09e1ab908222b81223b4a4f6a5b8ed22d28efe93d8b5a00b857a1f4831e1a685d631386820f281a115ecad23b48b220078b6600e8b4a15e8d96123838e0df41a3007802e049907244f4123495812222b90820bb8c4a38b8ac642891da068927538bc6ae00f8b6e16f809e2d9803a3b28e2e1c0848e54c4e2f8f5809d312c12222b809e2788c4a686a4ca28c82ee3928e2e2b190a24d54c4b31290564b54c4b3b297764b5905a8ac90524d548af42081220bb809e38c8c4a4e391d2274871e116918615a88ad312c9e23128e32495ce82048523b32a9ace799522f1a691ef47b8c0a305923947bd322303922d38cc09e04893062be90820028e323b3938637da43e4714e334c18b6e2d28dea2b4a75a3c88e32796869a498508302790821cf8dd5420c6ae00f8b6e16f908139ec69e8e141231f98e7a04891bf6889209445c92e47f4e8b0979209048c12239e919e290809e278913a47f8aca481920e5ae91c139ec122) (ReplayFast.packedGroup 6 0x14990aa43d8c9e0aa95861989851149d8f220a995237f994e3028a3a40f900627aa4928eda4826b0975219380ce8a58576149428365399520ef95be2958ae63918df6a5a994663c89262598c0a0a0993d0efd9522e498aa0a492060a486769ea98f20ef9752305902119dc3be5d48b9262a8ece3b49956654994e3918a4219d8c0e3c9a1321ca98523c797dd0efc2922e498aa15d869a0ef87ce2e498aa782995209a86665f787461cb995694498510efc26a2e498aa6548ece655a5126148a420a48ad2aa0a3fe5f7821e19983bd02ccb925a880b2655908e0a4415b1da8e5a0bc8af62b4a14a03d9886282815902cc2be5f78e4602c99512e4d9521e080fe0a442bf1e08b9261482be0a496a203f99512e4ce022e49949380e3ae5a886fe1d5871a7834b934cc933a2b18b925a8871a9b798521bfa2c20908dd220d95bd2e4c2be61485a78c782910afc76e1c385a656f82be0a445a71bd8e4e85f9951090ce4685f8ac628d824244ba3c2415905a3808e068bda2b23a497162e48c5e1694f533d48f627ba84de7024f6313584da7284f537309f1a134a0e91b3c1621b347d788487d50a0c282333882a5fd4eb70f79f51347cd1e15f833207e4eaf3f58eb61288ead3adceb67b946a71a9a659148c52211c4f3f1a6a8913c8c3ea3c84f2f0268bd69f24f23156a8ed3bfcefe80f95aa71b43a301583a1347c7ee34741672a38a960594f138099c5a12b9f913c1c8560124eff48a9fde1319c493adcfd61259eb53abdfca124a0293a6ce9a3ab84a212e9d893abdd461259d413a6dd4e76584927704e8b4728e8a557a03d3a2e77e1259ec53a0c7ea1fb891200d4ddb3768e823a284961329ea13a2debe12c9e8d3a0cdda9e284d6a8d4e7f112a95d39ec5aa88c4e531fa87ee00d896a9874e3330d8b7938bc14a7b44e170198b9e6fc4dfb37e9eca7ec84928034dfb37e9f8612e9e9137ec4a21259ea90b6cc660b64d1f1fa8d1e00d49b315689b12a1cd0200d8a8537bdc6a37b9cae1269fd937bc4c61259c45357d0927784d1f25a89150c1c0e278141bb06e8305345c0e276a4a070bb8f5298f463f2828a0618f4ce37949e3e2139e45336cb3e96a4ccb3458e165d54cc73318d5e75d4cc73319e020f59d5d331c3de0fc9d4931fc5e6a76832600996f52c1d41e252940d1afd29a1af8b061ad9d8d312cad22c84c2b3b68b21306e5ea91a8d4d2fbc54a50846532e6952219a86525584bdf0bb870a3c1879d2e6cb9a54a95225504b9b2e696e219997352e6c65654896f92cdcec235e8eb5012c3f60128f812c2ce52395a31aa044b071af9de52bbc3720dd85312b7c94a39fa7a5278c9e26cc4a630ed8a6236b4a9b3b3a8d9298cbaa2e9a32d278c9e27d94a2f2eea815278c40e79e49df259a58d275d6ee5d9872a58549c717f86a926ecc760e649b72668a0227b8a9a204807622649b32f68f3d268c0762a6499f2f7899d22cc85622c499f268899e2e8a6d5265cbb288e499327b92ad229c8c6229498b2f6a8fa25fcf9233540d72fb80d5254c95225f898a132849e70d498b70f8496729497f25484ce12684c67f44953254897e70a84b2715497f13784b67e249537189f9e12ba03124ec8e262d490b2669a9123dcaee280890a2ae48e337e996d235d03e8dea4851b4c8469ac46cf1b486cd22ec0a222e48a722988523fc903625448bb04e8b3522cc05664648af290a195229cb9677c443b31a843921ac69e306467f22c867d200cb9a20047f701c98b91e8da6a00d416305888d51e6c11aa0e464b03a90ed191c71a275460f0bb8ac61bd87a10f0c3c219143fb2b588210b7c08233aa82a9ac429f0a782de7ad83ea7c342df0f783d2814429f7dc9f421009e7d08dc29e08d98a60f883f27ae429f0a78c2a0fe840a7d1429f79d9e721049e8108dc3d20f7916d068c92e5324183a2e818234b8d3679441837758d26774412379a9cea23c9e4d03de3ba288a34d029cd1a08d409f1de8d1a07088ba08d8e9a81f4037029809ea6e818200d80f628c81a202789e22db8b4a37a8f1e2b1933e471925a229892e470a166416821e404812103dc0f600d8e8206041a339e801e00e817a69540f702789ce2db81822d2930637a809e4468e5a2ba80360cd8b5a3c78e220a78a5203d9206a2c8f226b39e5248b8f6103dc0360608afa0029165029c0a600d811606040a7060803603f915d027c09e060803603d81a218382de49192c20298ed24aa8c061c0856e1a087bd029c60e02780f60298ed50b7d2c21fb8b662db899e9d792aa2ba8e660b782e22b48ab9183c09e4a8809e278818203d81a23b38eca4aa92b624fa8b6292928e3c88c0a25f9e4103dc0f6068c03606080fe06840f706880f6027860e4aa89e2192928e25d90b24a5464b060809e18392aa00d89e2192879a46a464b4a5826a24d882a28c8ade1f991c23e990564178cc240fa37a68687f627a924637d91ae4b0460f03d9206068430b294a2bd03dcb662d2923900dc09e))) (q (q (ReplayFast.packedGroup 6 0x3178936227455b1568e3502ac0aa43c48bb22e9d0941ee412a1042eb13b84e60ba90790a5cb6e1fb83920a54c27076806a5de44ab7eca09612a9ec92fecbfa3099f512fed0fa0f68bfa7b250fb6c683d66de50b342c90fa82483d67ba51277bc84aa7f55123448a0ca2169b85448c84e2149b8d434d0d283a511b6c69b9212a9b4543ed0fa42c509b426a0dd445d1167ba9b1a1069ec9445d116101840a6e35117824840e6de50fb0fc83de7b250bf175831d278d0be27850ef7459bba1369cf1437c4da72550d37ba84aa7f350bf42f83de0fd9b19432dcf212a9cfd42fdeea6e383da7d950b37d99e7a1029f5142ae0de7b984da72750a30f688fd426dfca12a9ee5424c856262508b32980b11f5ca461f54b5f896a15e26f4af72bd8b5d421e56a86a4fef01ca981071c1c63fb90bd420e16e41ed8e23ae506b08485bd414cc5e23f4fef02d81c53e4c4c283a42c302b806a07782c1308dd4e2f5c4c278742971fa829525fc84620648732158871227cbda25fa9111ffc37622798e10e7c4da72c418b0258189000cbd630890864228f8a3fb839e00087fd21dc87688448830fea22d21cc0562e28627a4ba7c2a4042c30b0812a21c888218941a306894b52a6ce363e48a9940ecd26a3f416f2ee90c504ec13a05b50372eb84420e380860c7494f253894aaac433b2a3833905bc84e2328b8a05b494f52d894e523502f2eda62140ae0d66e69f6e0d8a0f1408cbaa0d9a35e0cb50076b4a3dd3fdd99683c4ff337399bd3f9d8f664289466504fd725194b13edc6569114faf51380d25004f733dc977d3e9d96200299a13e5c00a52c47cf0bb87cd3e0d58e00295a13d8d2a64f34f5b1c393dd3d2caca5c54b8f2e393b13c9cca65aa48c323090013a7c00a5d34e93002999d399d5c2545800a57c4e332d08381387cc863994e1b0389e5d381c0e27874e0312f9d4d129dc767b284a67ec461778786167534dd771d9eca136a095334c3e67a24ccb2d18e9d0f0ce1e0f04c7b3278ca65714c173278ca662c4c0f5d19fa60eda2052e4c72a5ba4b8f50180d251b4b0b1ee9e292b9c54a80f4abf2f6839e3e48cd10a0ccce0a0490f75d83da752466f155866e43e890d183c70a1834a9b2f68cd52a1ce82a0c46531e08651229c0562294a3b34ca1611d1c5169e6427f1fa827d0d2c7460d249973588995256c08257f467f256867d27aca4242649db2858c79262cb8e45c49871c989d9245c1164e8489b41e889923fc8f2262466316aa53d09fcb4a2db8661017c05e09f8c3e38c48af1fa87ee0a5482b2c2a3d91f3c70a0cf475f034866a6be475319a97111cdc99a0eda2251a4c91600d467700da80d198ca861fba72e00d46171369bd5040c1ea86481020cca56a0c0415b1958159162ce1a396875e2cd43579179de106ec77a029a7d600d81b9029c77a02981c2288835515dde1615d9afe2149e1115dde1274a880278944578d3876a288a5b10f1dd7277483f66bd43bf8ad912d0e4cd1a00da3190d3c65692b9a3d0d2c69289a42bfab589850adcaae2ac86e10aac69a68942431c386f6090429724880350a0c93e23f427f11ca8ea11a41b337f8666aa6415b1c58a361e781b286240b30a0985209f82965a880b263a95bd02cc0b2655828261482965a887425f78722382815a0d399490a5c28261480b2655815aa4799490a0c2964cf93360a096a20a48736115428365480b2655815a65282829d797de1cb8dd50a0c0b2056994a655828256f429762a8b925a8829689795bd0a5c15a6528b925a8a2d65f780b26558716382834d0a0cf1e1b797dd06cca663d640b302c96a22e498aa06c9852056994a6548ac60a095be324905e8de903e4158fae28c873a396933e4cda74a0bfa43616285ae1b997de37f88ae855a48e0878dd24348cca12297525bf8b790a0c0b25a88b9262a81b2aaf985106cd952056994a2b180b25a88b9262a92d6415905a879a2b298f97de93282aa65340b302c985206c827f15d98a906cc1b2373829106cd33e4cd87520bc835206ca35502cc76a0a598aa1bf80b1056c2b609f8ece62a82825a8815a19842b709f82825a8933e4cd99560af98aa3b499526538df60bc8ad28c287420f195be5f79852290866609ba49a1c899ba4448bf6303a37a3ed9752185869aa0683260e4821e44082b61ed90690afd95265582825a882be5f7a976444903e1e0827e1968eda98298f228e8f4a5d4834a56f8a56887434b0a096a22b482f20af8f965f7427f0ef994e09f95be0d298aa6548a4219c86766558e460af97de0c2871645d98f119dc34a62a82825a88526198d85215dc6f602c45278ee8a2297c434b0a096a21d285269e3427f0a096a2a368a9609f834a149c1a60a443bf0a096a20a4a3be25e8a962c989fe3f942832e498aa0a083be56f9a56091a3c601a817a0bea3010a0cb9262a83be56f8a566798b9262a83be56f8a562b9994e65482826558a9a3b38a922af8b269ea9ba6249896663c97de64f8276) (ReplayFast.packedGroup 6 0x783769cc402f08391a6354838d007c01e09f802e00f915e00b81b2045913900bce52007c03e06c80362d98b5a2d28caa007802e311803a4b292ce4bd89463028c9a846812684d403b007802e00f81b200e80361f99a22a2d8ad64c189fe06a90d603f919e47e81b648541272598ee900bc03a2e48035007c03a1f99a2200e930600f803a3baa8b600e87e60078b5a2d2802e29281262538c46263a12284491626e8403f00f803a4c19266435403f06c803a1f99a220a58a32212a9ba374803e46a429706c8a3200ea8b627f82961f9884a374803e417903e855834623589faa6e92462f492250d1c03aa2d8a4a06c8a321f9884aa6e8dd200f928d0a5d2d606cc7e600e884a37493064e4a8b628a803ea6e92bd00fc6fa298403b00e80b21e8a96e464803a2be800a49c920900ec03a4b6803e09f931e00d87ea217919100fc03a3ba8b4a2d98caa6b395e900ec03a00fa756435403f45f803b4a09ace00f8b662d2928232b8b7600e91ea3b5403b00d87ee2d987ea00e9286a2890ba7b487c900fcb662d2928232b801e00e803e3b5817a6b3928500fcb4a2db8b763a0928200e801e05e8b662d28cae2b1803600f8b7600b89264958952a5e8d1a0a59ac60d1850e22b9a560e385c25798b02417903e8de919245181b244c52574a08b662d28cae00e801e05e92554a1cb4a0079cd283f88ae131838e157a0754a0ce520a452771a085bd495d25622b52730bca611499c2f26878035435d0d64e451632159161498c51e254525f81da03e496c4d67b15257157838d3a0c3923a048af0df88ae5d151b3327845942ed25646c9faa12ca0753f6c5be17b481b097884a87e928294797062064d571d5a31521ae2fe44b41bb01e81b916dc25e2b58a4e688869e695886aa0887e60b48d5653b43c31d583c216d4f472b482f20ca9866069817200d9172421897a3f64bdf2b186f62f74d078c585128d948b73d18d064448dd28de90ba22d40f71da80f5352c546352923d495d1b212584ca80151cf85e91ce7ca84b27a951cf12884d68014d3f34fa0528188d2a8194d3f4738d3e34ca06d473d1ce815523f6948d3a351a12d352cd36352a12548ec4b273b523348c9bb21379cf548cc4d61349bbd47fd1fe13584d26f951ff6f084de75843ab15783a92c2c7ba2c290f343c84ba6fd50f375184ca75850af137a075308dbce6f584ba6f0453b19d85392c2cc222c250a719d81f5240e12a137a0e50edcaf21cd83b62ad890232b4fd72eba1e1353d0aea2090f122bc4ee13a88ad0efce460ef49c347f95f924cc9322708cce4298d4d19dc1ae19d4b932579a61253c94e5268fd65394a672998b9148bc00a5b14bd31cfa5dd03ec0fa2f44fe737f905e9c38fe548ad7fa14f4fa73e996d111bc46e5aa4f973e593ed487ced2a1b521b61f96660029855474de163529e190ffd1d20ff9aea1059d5d334d21e48699b233451df4779601487d21a6ca83d26cf521b6dd99b27b14f733dc961d483c46e5d651ff11b95c547cc3ea6bb43ff47484020ff9b0547ac03606b82972d28295093c24e0b2807201b85f90dec37a91e410b09482ca47a8026a76a9462d1810947ac2d2296812a0058072a7651cf349a05941dc4d2706503b7319c923899cd5339cce68274b0b2c29dc106cc26e06c40f703d91ce0ee4fe7417903e199a48e2fda6b9270c93227042c310d82c116cc56e16c4acf19a907524acfe624a47d72b387d53fbc1d298648731058871309cb8240e411f515811d10cc4323094f2f1098fed09fcb7609f469307781ca1a4817605c908531fe3fe31f4c6b0fd8f2d272ce629af452f7e988de5d143ab94883aa946852d1b0c0e278c419387b8e1e2ae410725d85720418191165c116622410725d810509cc6c227282721658a612bbcdd22984a071c78a050efcac60ef4a632b1945aa0147771dda50520ac0e279945b333f874e2bb8eca33f85b21d3a6fa20a8a92298490331a89010bac14a0ba47971c287953acd1ea0a446473ac864547bc25e0a44f273278f251b1ce4e1b146970a186960b451eb2918fb9477d51e00295cd41dc2a241d865e5f051db54180fe56851d70a99af5474daf6774840e7514fdb0789989099c266521464719196865f146471918fd9473c51e9fc4fdba4596313eecc1e3f68afd0cfcc9e15494520cf8a6a3ee51cba678291471e99e5444f5b1c68f59245c9164f351c33dd9b0946ed1ba57e51bf06b896645a51bb546800a571500f1c3900d1f3c26a1f351af6bd9dca2159dd1466e3d263251872b280b145ed0762e64f833e0950545de99e59851732b4a5562c6516b45a891d45bc0e26c2516b24689f62a38b19034d4a203493cd3d8cf624e842db02582d9459c94a51c5153502a456504514b4cb8e8944fd12244f4cf32cf8cf1298c9fa29841a306894e533ccb5232e492b33c9926656892a660513f8369b8a215a0c53f9d8ee3f943031269c9d0a2c28a0c050fb0bc92e11a4c7ea1fb869143cd0ae6f54937)) (q (ReplayFast.packedGroup 6 0x335889e42583ce0fb8ef27aa89c60e9478b34081be06b84ea023832e12f81c214588ee348878a6c69ef20f9889e3179eee3609ef50cbcad22589946055a59214b97460bf8d820cb895696b478b2588afa0858db6a258ed21e2826512fc08e13a850e25884be2028c2279e9e721329e863608c49308cc227ce84d67d28d827d34c2312e84c27da8d827db480b7d19e8212e9f6512fc96234084ea02381c214381ae0558afa2fd8db22378c4e11a90728ae8c2220284be2138e9e5844c4f0bfa5929844c232fd846a41ca2ba20284be213973d202cbf641c846a6aa9b0d12fc4be7cf9f3a40b907512fc4ba12f9f6240b9c2119fc4ba7c145d312e9b1d122c4ba7c044831208c221318e01120cc2277084d2751421731d81532e88cb900dc23a0958035023c96213a8d02055848a2378db2120850e14581ae06f880a2d4867e9718c4e112a2124d7974a2b48156638837623d808e054803608585ed122c48a2588d0213a848214583761748a8e904883e319c5ae1a345d334084ea25881be06b848a12085160dd8c662ab82b6174808e39e8035023c08e0a44c6725882fe2de44832ee901d04fcc6604f848102ec14202e8041451c9fa57d47531bf875144ec59e1a285e544cde166f784d27565103211812d438d0e243cd47e2529481438d8ae45998b1435c81a5d550ab7599d567369aea2299d59421c4ea1399885418e2222ed8cb92bdc21a0104263096899a0988c2e02f8af5394eaaa0a443bf28c83bd356cd5a394a0421259fe1394c4ca3944d5b82f9fc2127a021352cbba88e4b0f35690622c34d3f34f8d4a350923d419cede36d501f2eb8db13fccb8a2138bce53449c32e2885631a43370cd8ff254643370cd959e1bf8cb631e9e1d0cdc3362708afa46e4ff30bc94ee57849c31e089c13e4ccb6329914d3d1c1763d148a31a98e923b68f92228a86e66448a303f88a12dde2be31289fe2dd9271228e86e5af937631288a249c4f933b6874ba1b82911a9ce921a98e9253c918252d800a4fc803a1d292711cbc72e8c5474b1d28965202c80a14c4e933a499865b24e933a49959124d9d23e484961249a353e4da721289a2d3d9c03a1914ed70bf82f649d4eb701ea5d13a0dbce1329be539ace6a713849670b4e6b13184ae7e040d30349421394c4b27e34df31788bc2a5182c9378c63688085ce11f4d530779ad205e4d1b0c68e6932be0de7b984c280a43c343c9e1e75384c2770401f00783c132ac01e3784c930078df104dc01e04d4107007810516cc01e16c4c470078ff11ffc01e1ff4af70078af530bc01e421405f007805d040c01e04043330078331241c01e2414c1b007a569276c01e2764c1300796692e4c01e4074b7b007921120bc01e20b49670079101251c01e438415300781510c4c01e0c449330079065063c01e06348eb007a39d228c01e95b42330078231098c01e098481b007a3411f7c01e8d447230078c2d1a3c01e2de4043007804111bc68e11b996a1c896b287680b11c8c1966588ac616d95ce3249056879881a618846698f870225197e911bc7de1a3819611b995a1c8a7565a9472300793423918dce1c897e296d8dd202c88a241947231cf894511bc68e06588ea9d5878211b8c061c0894658e8722206965923acac61f781961b788429b7870223a8931251c68269d49335e5881ba6e80b11f7c68e16d95c61f780b2007870269d85b646d8df2543872a1a095551f7c5b606595c2958910e8ac80b20078dce16d91b6419a9ba009956e20686fa1f748a3009a9ba206468f3488cb60658ed63279e65065d2b202c801e1a98b922518ca29d58ad248192b2306999a5b0937e32d9186391868e65e8966951a0de27d86fa06598723d9a8428a28ff205a97fe566a2de228a6a51a3cca224c99f630497fe5dc868eaa74c1b1a98b929d592b22be922e3028946328a7564ac8afa37d800a3918c1a24c8cc246f96b52e4e756a5a92b22be991e02c800a5a346a74ac9206664a75648192b21a94b77074a1a91a9cafa02c800a5af45b71a782460b285b60769a5516dc6a669585b66af8b922dd8bd3a248e112e4c5fa4b7974a38b8dd92ddcb762d08e2e6434b772a0a9592dbc4de7b59e860fb9b252d9c4d62d99b820f59b392d9c4060f69f5d2d6cb5a1359ae21019c852d6dad66fb83ee6fe4b4b2d29f1a1289ff92d2c4d612c9e9d2c0cb021028eb52c0de7a0fc9ec91f9c7e642a4a2b8469f760fca0a91f9c7e613584de7014a172859eea3e4a02d285ca1612e84d68184a177c684ca7ae434b0d28ed5263c51607e48d713584de6fe48af15c8dd91fbc01e2858a0a02d831287080411fac41ea56439f0e79ef670584de7ca439f1fa839e83f47eb13584d273447e77c484d272e47a3021807a185d1fe185434778584de6f742973298c9e61641a306894c60a5893e52c429753194a909fdf9a70e84c67f341b70389e4506cd1e604592b906ad27207381e245c41270dd836e7e9403f49c81ba00ecad29f44037) (ReplayFast.packedGroup 6 0x3da9da66f884a2a249d5d260cace2c08b9a26087ba3b38cb606588d612a8d0a2b4808201e89aa8ff8b79260cc4e2e68b022b38b221f18b26065a2be0c28c4a2cb89f62608bda12a4b270ba8cb612a4b233138b9a2b387ae2d78c4631881e21fecb262c889fa1fe4c630c290463124b5f1a68b9a1eb8ace065830a2d78c6613b8c61319cace3138196312830a260869a8af89f62e687ae2d78ad2a74817a01e83262ac892213a8c633148afa3799ffd313cb2e1854c473af8eba27e8a922c748d72358dd5308de9270c84d27ec4c039e781952f6ce2e146851665f4b9b2b38b992c0cace2c08b9b32d83c12d6dc0e0f59c252c0cace2be86a632d8b5a2c0837e13b8c9e2d94b7b44283812d7d88649c803a01ea6192d6cace32d8afa1a9855e2b48b02a10837e0ca831e0be848e2d08b62600a57e3d48e263498b5d2c0cad22c08ece065864e2d686c6342814a0bf8316020848e26a91092dbe00283d84a27c84b67732a0f61349f212d7df2673384d283e4b5b2b38b4b32d8cdd2cec96600e4b032c08b2f2b38cb52c0c64e1f184e64734ae32d290d12b3d21e48182912a8ccca9134a9b70c9c521259c7529dc49671748a77219c8a6ed9c7a6b688a671f48d72359c861349ed5279c4b273449c770c84a26fe49c323d8bf900cd23243b401700c801605e49931289fe5261c06a01e82c9255e03e42b9c6d23dcb5a2d98b6d230d0aa75848bf6bc84a26ba48af3688d865d1481324ba4e11e9c7220c9479b1c587a63f48fde8bda32a9e1a2f1181ca3618196dd1e2de2a79984d675a473f05c81761b3c1a630b46c70c997f20ca46a334c8ff11a5c75634143ab1cf83a919acad62d7465301589c1188c5da37c40bb0dc80b911ec07e3fb43a70db807e40b817a33a8a4aa248cb61e6883a2838ad62ee8cba31c899a31b87222ae433f1bf833d071c812877a6725d141632ee8bae36a40c3030a86e030a4f60a440c323d80c207181623918e2a43d903e0e98df62be89ce3d891ca63243a73918e2a43aa2f6a5d86fe3a187822be93f651089ce54e8f6211e866a0e9447b1c68e468b389e63c043431bfa2cd058c162075cb4e0db83762da8cba33741632b480c2a10817605c897a95189ee0bf832607587823a18aea08e8c460d0847a05886ce264857219d864a397865233b81fa1aa80ae451447b2b480c20bfa84205c83260d0897a951847a26486eaa0b85ce22b447b2b480c2a1081720bf8326311897a07587823988572355864a1e2a8d638441c793788ed030ce86255847a25e8cbe030871a1c39661030c0c223d8afa188800a1a581c65404697a50910e8ac8e4e38a88f5188c47a25e8cbe5b088f611e897aa5a8cbea4698721bd8aca0bb8e4e2b8898678499ea78588be400447b03088f63d68622519869623d8f5a2b88e4e5dd89860bb90ea3f28aca1bd8a763008f4a1b185463748c8e11ea98e376a1de78499ea230469723d80c23d693f6188cafa0028df618895022b286f6471a2a9188c6723e881c72be800a45d8621030ce861e0994698281d635d89623638da623b80c2900877e1a88ced030e9f62958e861e0a402191877e091a3022aa82fa0309e367838e6e78c40c32ba8cda37180c2071853d188cdf6466a5610b4caaa43e82861a582ce0b4806a04a86223a9495749c8f4623b49132d3836e2da8cba37648f702ca60a51148ef0bc94ee0a4489f1a19df5219d9d2219849612c9a7d219da721279a9d207dfa6364837d174c5d26d8480b0328041200cd92312478b1aa846a37e46d76e084b26d044ab12a86d67a484d67ed46d712884b27b546531b58e1d06fc1be0e944bf1bf86fa512446b2e6865245e8ace56843f74fe832f06694f9023c962340808e45a429f6c49b626b99b726da835e2138d1220040df037a055095c25608e804106fdb7e2c081be2d983f61069e7506fcb666df9b160fc9b0d055c15606f889e6c441bf13084ca6c641576db9b2612e9b91037c4d67ad408f34089620dd815606f81ae145850e13a808e6518ad2037829e0cb846a1e284be0f38c62a8886aa123803616782fe0ad85f62e98b791e2cad268a44bf34081ae2b4829e25881c214581560dd84be30d8c3e1ff878a23d8912971a1ee31982b51e2cad22aca99624444bf2be940e4f5800a508446b2ba8b3a8b188662a88aae360881e5d1429f03789626518d0213a808e070850e06b81561778db29c8829e2378ed2313846a0e940df258994634084ea02381c214381ae05585de0378db29c888de3b48c4e11a90720e9d4064e993d6508942622d9415037c4be2b4808e13a81ae06f815634088ee348832e0e9878a12e84c20f482166e4a0f60268e362a680523e38c5a3c6848e03782fe2118852408a0cd1e2c3a612f821634081be06b84ea023832e23b880a1e29b6e227c4d66d6480b80d84d681b478b0f68052348a9122278f862cb8eed0e9cd0206f81ae13a808e0cb84be258994623b8d221e29b127b0809a2f69ec63b48d827af8c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x39a9c710acc2b2710430370e8a7672842b3719849672a429f339903a1349eda7cc8e267c7423723286a1051dfca0c0a02902ec89233a82de20e893102dcb2602d8f3e45280ba02d82360c683161ec81460dd814a1b181ca32d8d6214f80ae095423702e831a0c5807a08d81460dd86c632d8d8e07e823a19d414702d87b202e8f3e0518912259423702d8f3e45240bb02e8c7602d8f3e3328cba2ec82360ac80b602ea20a0bf8c7632e8bb2577869a2ed8ba22df8cb633c963e0dd8f3e90487ca3588d8e118962a0a7853e18683c90a7c14a0dda412118817a1438046224869a1a7829e77e9b010a7d072224869a11b835e3db8f7a3e28ffa15d84ba75c829ea449dd911bddfa6ba446305d81fa16a86750acc0b602ea20a1a68cb633c963e96481ca8ffa8729048d6214f82ab186a93908dc3263b585f502ec0b61a6a8923a640b732d823604299a60aa85b669d82363638d62360810a02e80b63ffa89218482b207285210acc1fa1fd85350aac2b208dc2369bba20902ecbb2332a57e2ec8cba31b8c762da8cb65d2899a8768ad60aa810a0518d82363807ea2483262a782fa0bda5d20cc8d1e02e84710aacbb232e8c7632d823732582aaa244147337823633c814508dccde2a880b5051c10a33798c202d81462ec8cba31c8c6e2424147042827a2ac8a960428cde2d28d8e3ab8d823b28ed202d8dd27e998c23238912332814611b8492250892e0c582f624ca7ea14e868220b846269d85e618b862a28f82365d0453b0429fa605d8cde02d899631f87b214e449333780b62d28eca3b48dd2323846e16d82fe399921a3e98aca29086fa6ac8df6160a7d9051c5b6124814666896ce2b28e4639c90ea8bda2de602872e5dd987d051c94224b81462ac8a9605d83160bd89329fa9912292890622644930b8995e65b96ae57289d21c982fe61740b702d82b3042827902dc10a7e984926308cde0fb81762d28eca3588d8e360891202d87b20ac823a14e40b73328cf205c85b61ef85fa0c68316418837a53b825617a862e18c81fa2248a5e02d463303b8a5e02a462f18c8e2102dc0b602f8a2618b8e210acc10a33787b232d8d6233c8cca17d8ed60c9a83e1a6868216f80260ac47a326a9e191b5cd9233746b72719c7511fdefa72d84d282f440b2358f52102841a6b591161379b2510ee09612d9c75101c6d66de43ef3b38195053de321379bd9042c56e15a810a1e8814e13b84ea068c926068a176253414f15b856a15786b6507814e1ed87ba03883ee20288863538406164843a15044072fe88be243840611f46b732786b5221c55e19e480b19e8cc51adc7ba15b856a157814e04287a21ad8cb60fbde0676088f60fb83d6a529d611e8c10a15a892632f82911adcb06506467b2ee865d042cb26042465f1fa838d0e5dda278584a2756424f09192dd042c65e0e586b6042855e1ee8622093838e2eb814e15a88f61e8867a1ee88851e8de1a1379be1042c39615787ba1978622093838e2d1814e1ed8de204287a28b9410b15787ba188824e0e38b4605387b6378856a091a3c617ba592a0f81091e8c3160bf82f63f6465f0e586b605387b61ee865d1a9cafa1a9465f157856a15b865e01f9a0623d8d0a038467b0fc867a75e465f0c787a2173838e18d8bae269880a31e865e46c49a72219e0500bc48e2d08b6200b48f72029e05221ddf61379bd10fbde0676083ee6c2480b76083f279447eb021807e0c7410b41a81091adc55e0e586b617899b60c746b71ee855e0e5814e15b87b61ad9e0678c9e1e760860a87c86fa21296f23c7970d1adcc9e329975919edd8203884de97b9bc518fdd5a79184d678544fb2828a02269880913dc9f627f80c910cdd4a78184d677d439733784320e5447f74f83ee6ba4433053855e15a856e1ee8cc61858c52342a74201ea6490e5c396157856e1e08432483978510cc56a1ee87b63378396185855e13a98863dc8d0a020804613b814e151843228c8c9e7589d827399e5e78f8b0e2e29bf110cd75e1858ca2342a592781898601e9a0a5504397053856e1ed87ba1e08afa1a984322608c9e7589d827819e32182839619e443315b8afa1a9814e15787ba10c847e9818c5111fcc9e28a4433337814e157856a15b87ba2c48cc622198022fe88f61b182fe0e042db74090ca13587e9053c56a15b87ba13884fa13d8b2618f84320b6837e261817a053aad60af81a20d2d09a0d284b21359e990d2dff61289f110b6c4f618f8b2613e84e215a856e1ed82da15784321ee8622093838e2cf863e2c984e215a856e0d2443318f8b2613d84fa138856a15b87b62de8f2e0b6ce0638686c2345916e3ce80e273986b60b6807e06d817a05382bd0d2c432a4e8a5a11f85ce0d24b7b2c984e233747eb48e9d0118fc7ba1ed8b263b384e23ce8aea1388ad2337856a58a8372157807e1fa87222cf83260f285ce3c7863e2d7d61a974443310c977a01c837d2cbc06e1c84b2715b8cb52c8c31e2c0cbba49a49ab) (ReplayFast.packedGroup 6 0x62c57258a998e1f885662d48e560f28b36286a5c6a3c8542052a592036c23299d400718b8d7a15c835a369994618c998e1a0962a1f88e863678566a5684a20a8856e3488382206834a2b88b362ab87de20fa8f20b6854203184be16088f22cc90964278f163ca869e446885a025818a00180d91a7c06a04a8a5a222a2e220846831d982fe27290d519bc9e2448940918cc62e15b8edd18bc4a2159a95a47384ee13884ea0d6857218b8da218a83db47382a2964810f18c810e7ca9bae84e9d1e7dfa11684a885223c83da454410f1359f0a7c59cfa0439b2918ce0fe839a0d6746810e6e6462f1288566a5691ce13884ea15c8d2218a861396485eb17a86121359bae7479f7e84d9092845462b0208d09184d02a83f45eb7c79f0a7a29b2a0d89f29164defe83084d684344a30d685721598d9235a8432a56859216884a1164c35a10c8566a56856e36485721f88592882877e1919efe264a0c1164c42e0bf8cba31b8c722428291128d98e005824633285be17d8c122a84433695835b15b856611a86aa0d68d92827856615b846a1aa8432a56835a2848d927ef84a27b644330d68d96364859215c856e159a09e28480b687ca94622484426b684ae6d0435b1648566348835a1388432235a1f2a5185b317a85b27d4a0922349b7a22ca08917adf5e82b9b82194a0a116cc4de6b69c1e720836271e4433159a95a10c45931598d9e3628d72368835a13a8592a5694f5164c8d687ca946229a0b6137a09d0d6c4aaa56843904fca3a3e6813d028cd2213b84ea138a09a7429f5202888fe0d68c5e8248d8a82545834498b6d15ddc2272a9052729414f0539e0d11fc47e15d84de1359c0115dd0de7b7453b01e8d0a3374537159a95a33744a715b856611a84a62ec8bb62ee904e09344a728484a636485662c8a889129c57215b8566a24842e11a824e2668a4e5e28ad632e8c6e005a2223ad82fea7640b702d84a512dc592150443b14d843a12d84de7ec443b70c84b210e45377ed9c8612ba095148c14a1399081034da7a9e787ae311852235f80d20788c61034da7a42f80d10a5c29646c871e3c9452369ea79e1eb87f90bad62a2b487a5034c05a69e89820ba9746148806a055869a30099ca0c280d10bac05a69e87ae31182ea13b837d148c05a5d18dda3008d090bac05a0ba8cdd134c07e436449313b91cd11ecfae4eb446f7aaa4627cd4463057826a09b93d9110c6fe2e3432f057832e3ed88ee2b48eb24fd432f057832e510914220993da10fcb3a49c432f057a3ae0cb93f61bd867210f88aa4fc8442374866e22793d5110e98e0a4443f1bd87824fe870e0308eda830432f1e0815e110843e030832e52f444305788aa10fe3268798fd21c2882640294f1057c43e4ec815e4f4912a245877a23a829110fc15e4f4874e10f93c63b387c26068c4a8af830a1a693ce4eb8ace21f93b61bea8860cd443f05793d21d3843e39682fe1b982920bf8ad61b1443f05793d24eb93ce0a485b23ef8335057c15e1be93ae09ee9ba0a4415f0578ca64ee415f09e90ea10f93ae8bda49a4ea815e4ec97761d093a110fc27a10f93be4f3880e3cc8f6110fc15e4ec827a43fa32a43aa2f64f3a5e20cd8ace4b593c509ece465698e7647293c5057c01e4f180c20cd843e4ea827a4e8855205793cd10fe9764478fe21c5801e4f180c251483350acc7c604287bd09ec01e8eb93c5007c27a0ac86fe007843e394a2c110fd3da1c58c064fd436b02a87210b8c6f64f7401f0da8c060a18ac64fd918a9b797aa091868a51982e244e801e20d436b3d6871a20d8dd21bf83be4fd42b3245827b09e82b24ea871630193cd0acc24a0a4427b1e08afa3a18ede09e82b20d7d4660b9c6f678a42b32b1827a301a1ce1c0a5064eb427b90e875a86d8e861e08afa3b7a31654e84ea1bf8ae64e9416f09a833d038c1460b982b2173816e0d7827a03842e732d85720b9401f2f0801d0d7c27a674899a6a39a9e1ae86fe609810a6b2427b01f836e138814a0e084ea2d090c613e416f2aa8aa666b4087266a1de02181472aa8a8a0ca40870ac80860db8a0227b816e09e886697b814a05181d207784fa225842aa57427b0ac808628089ee6818896222843e0918d5105bc2b228089ee2c0827a110816e225427b28089ee0d7889622281de97b82790d7c2b22c0836e28089eea52899e310842a223a72611e85350b9c99a0a442b32aa8a8a0c9423711a82e5051ca0227b888ea52888902dc6b612b8c21016ccb615b80b6120a9862c980b67e9805a178831d016ccb62c980b67e984922c083ce3ffa1de0ac84623bf805a3638d82358835e0da84c60519fce08d9fd50dac05a7e59f9a08d9fa10d7c05a12b849a051a03608da02d09fc27e12b849a80b42b32c980b67e984922c08d220f3823a17580861738dee2ee835e2a6836a370846e1f48d8e3608d6232e83020ac8c5a2e18bce410918e04990a5124c0b60c7446f3898efe3608301118cf1212684c67f1435f)) (q (ReplayFast.packedGroup 6 0x9668c1e05a8e6e4bb8a4a51b410f4568c11036d48651f8ac62b6942e47b8a3209e944a4b58a62415905a4178dd2404903e8de82922b5aaa626fa1fa0c7815e1fc946e05aa48e96689ea2168a6e236947100cc2924568c1200c40cb095866100cc8ee521803205793e25228df690f944a04f80ca51fa75e167942d032d3e2057948a0bf813e51f88421c0a41247b832502ac0aa081a3b902ace5a1daa3ba1fb988500cd48209e94725128d2200c85f251f8a321be8add00ccaca326944a3928d220578a4200c947e43ca85a41690128ac8e7237482922b58862097943a26f40332be88ee09940170c78326a088721001c006005856619e4007005800600c857297b4007695803213884e6005856600180aa036863617380c9036c5d6032c65e38c831d02ac59e8d9a412175a3fd001c56e15980062d080aa1aa846a26940ab00c84e6005857204a8381028e95a01f8b5d00cce0615b857212f8d5600c876623940170058d920288cdd005c18a02a80ca00582861a282d61a2824d005c18a0918015032c0aa35a80ca036800600c8b462ec85a208340db062824603285fa1798dca02a8bb206282860948de9032c18a0b1868a005c0aa35a812215c800600c8b462ec85a200540ab02891cd005c01604c40a306282a2048857215b85660dd84ee13984ea138814a02a820a0368d9e368852200c828602885920438baa02083fa032872208c80420c3816208685ba064416366a9609032ea020328be268c40db08280aa04884e213a857234880da18a85e9036c162048814a06f80aa048814a13884ea13b8376062800600c8b420e09756286aa16036420b048818a13b84e2364852200c857a88240ab048857213984e213b80a906fc56e3b78e8e16298e1062c18a1e281be15c812208284e688282fe9cf86c5082c56615c812206281be3628d960829e2a663962a40188be08d889226d82de0208a0e1c8888108dc57215b85662e386f23558479082c3961e89e2a2ed900622f8892216820a50241bf062856e15c9e2a0488566001803233f85223378d8a3658bb640188be2248441062c6d6048818a0208572342418b3648cde13a84e2159857235e8da63648d9e06280ce348889218f88c219b81be1358ce1062cd920488572159900606241bf1359ce6760898a794418b6ba9afe1359b09058c57215b814e058813f23b8afa04f4163048814e15b856633f88aa3b186aa11a852212a8d96200414f6518da6672413f057826603083f62384123062814e13b84ea05881be365813e15c856e048947506fc39e058cd92185414f1858d9238f413f0ce891904cc5be17d403315c88ee00c408f369839d00cc56e15c80062d0813e00c8bba023814e0c786461739079023c08e04ac12a8ffa5eea0f412b0bf85ce0c686c61b6408f19183821b04033023803215b856669586aa08d408f001808e2ed85722ec884a0a440ab96484b5023c032001857215b8d220238ba62ef8ede02a91cd023ccde00184e213a84ee023857215b856618a8bca3678da20f686a9023c572023853a17e408f0238da64738da60018bbe2e9857234880ab13a84e218440a36a99a461359ac9023c0062e9803215b8ede1248da900cc0062cf857215b856602a812a04c8032651962a40183ca11a880212a8d0a01e85fa2e981bd00cc13204a80320df84a602d403304c812a02a813e0018b7e15c856e1598d2213b84ea138808e00c8d923628bb2129829e028813b1bf9485028c4e282390b2028403323587e611f803204e81620b69c226ff83d615d42db13688ce6cd9ef1058cb667da9eee23c83d6275413b1e1813a137a9362d9413b1e1813a1358b662d688f2275413b6fb9c12182860104cc12a02a813e001856e159a1f22ee8bc22eb813235e81620b684ea13883060d6813a7238e6e721413b137a0a282b9d0e04ea0a90d6e08e71da09a82588ba7d44307159856e02a84050b6c40610e41630018bba2d38b3e15c856e1599946005a5ee01fa61a11a8a860b6413315980062ee812a02a856e05884ee651846a3ec412b02a856e15999461aa40ab15b856636980aa67286a902acda63688d96001857215b856602a8bc212c84e20e7a59267281bd02ac96225b8da63688d7e365813e0018b462cf857215b85663488e221288aea2cf82da1388306235a1f203885b201c812a04c8a5602a430718aa5ee2f242db10e962aa3c927904fc56e15984e613c84fe140877e0d684320b6813e36984a20c144b32f084aa128d9ca11a413f001856e15984b204f8bc212844b32eb84a310184a904fc56e159813e101d94611a413f1ab857215984aa10e813e87c89ce12890068249f528228362101413f7eda0b282b9d0e04fa0a9128c4b239b9fb90b6c56e139835a0b684330018d922ee84a6551435b15b85661aa80060d68bb615c9a220a4435b15b877e13989ce0b6cede20a418b207a889001c43212880061398535001c62e35e85720d68da66518632663818a20680062ad8b35) (ReplayFast.packedGroup 6 0x41c05a86c81c605481d607b8692a2a806e49c818e069877a0a2816604190861168ee232d854e25541ef054873e069988607b81ea0ac82c232d84f227042c322b8d9610242b3069873e07a87ea4218165075c73e0c741c72d581d63bd81a3590805a065986a5ff419703f97c1054c05a5b8815258181165be415348896f232493fd042e7c630940e3071a6222d0a9ba0e040d30018cb5026c05a3f340673b79e29016c05a026810a1cc8065016c56a01640a324a8349026c05a0348195019c09a1f240470118065016c09a028805a1e2406749780662f59ef5019c06694d40a30b080a2038867a3ce40e302890be0ac84e605440a397b83560d682b206883560d682b20cc82c210b80e201f836e0ba831a1cc80a10d6c07e0db87ae17585c21b682ea04243570b08bd10ccc0d21ce81090b0c09a157a1c50afc39243541a31cc810b01682be0b082be04281a213983829ad8b42a5687890afc09a1f4809a42e869a02681a2a598789068c332042856a0ad84ee13aa1ee00181a20af890272f433302681890b0c10a20a415302687d1019c4ca49640470c380660118e8a016833293d82c236e81521468d0235783565c942c30cc830e019a8ae3a28d660f582c20748cd20d683da8139ec67419f4e385a0790cce8ae3a2a20a0bf8066011805a9648d0a334807a0cc8bb257785f61b283565ca43332848e890c3c2163a241530f2a0e5019ce8a31d81523a2850e144a8ae36e83d60b080660c342c340b897618a4067a2b8e8a1448dba0f5850e3488c8e0f6a04e81a9ec681e82c26dd8b9e0199b562f383310b0ce8a144a8ae6a18d22323a04e81a9a827b1a07a2e780660b08bce6dd840e0ccc8563df4047a2b8e8a8828c760dd814a32383ce0cc850e14483ae32e8b7e2ec8bb62e8825617d85fa16a843601080460f88ff67469b9a83ca102189a03d0f8cdba0f6a04e6dda06a7b1885611d43db12e9f0a6ca9f1e7cb887273e43338828c760dd814a0f883da03a833232e825616a8bb217d43e331da5920f6ca2e32e43d7077a5910f2d1e2817413f04f921e0a4413f048874a3b1813d0ead3de3ee93d90e7c7de3b743970268ed9043c78e04340032e28001043c3e218289b101cc07204384262cf838d0dacc72346435b3638d6636181de0c3e0d680f9d1a83ca10221c9b990c1d82a21b981d0c0c1ce07684f50b6dd264759dbd032c17286c80ca32a42d77899e621329ddd0b4c0060f042cf367839d0adde2a0ada0061379c490adc4ae279429f6eba11684d86527df427f306a905062c18a2554267373818d094c6fa49f424f0dd891108dd52a583973a5cb86de5b84233111a945083dd821329d7106fc2b687b419309f8301026c10a06f809a1ef85d6064409b06f810a02699da677820e08c814a7b48c863228d1906fc232083810a06f82360a787bd08dc10a083823206f823601f809a05287b27b48b423168c82a569dda0f3824e34885161429cde75c825223f8d9a773425336c84720778d09093c20e06f82320529ed2320810a08d824ea5281821a996e5093c232083810a02687b276f81be08d9dd674991d68f18c79026c24e0838232042825201683c297b829e1ef898e083810a08c825201683c2052829e1ef9ed22d0a95a2d4a5ee16d83ee0938926074809a0b383aa142847221d8d9a19a82650b3c10a0838232094805a0f0829e05287be7b48b621b2a84e564429f1ec84d22d083828ff85c2904409b15383c205287be7b48b42320a95a060887610a829e7979e3e6c29a4e760a91201580990a7c4ca34b9e21099d5e60cd8e9211699923f998cd094c20e0c5831a093823205283760428256094a1ee237848e63883c20998b421758abaa5687be1458451094c10a1cc82521ef426768384ca67b4253175805a2c2424f042819208c820e042824e1ec84d217085d62d0a1ae0e0424f08da94a05287821ef9ed22d08c82a568182109824e1329e5276085163c89ce5093c14a1ef9ed22d0a95a109a94a08d8c8206087827869d7a1458f22738423758f8f3e1ef4233042805a384421b086823213184ae76242333c39dc1086cf0a6f3420f042805a082c20a7879dd61319be5082c20a1378e81082ddc21339bd506fc10a064c05a0f0404f0138c69059e1b20bc8c2e0a28b920598329034cece03440d75c78a6a299409b02680d5062c18a73484ca72c418b13384c683f41630018ee9053d2368da41337849e226bf9e1a77088727384123672994617c814e363812a04882462958ad22ba831e0c9aa1a99b82ca261836904ac36e0dd8dd9048c12265185f225e8fea29580122b48aea091a2e60b49a55048c1220048246273a4023d9412317c8fea65199ca35d814e2958ad22ba82468b99a560488aaa04a82ce0b0922904acad28b98ab669599ca6518d8e05389da1faa895048cad28b98c3a695410f109a939037ccae03784ca12e9f11036c0da51f942e51c948647b92d6416905e404903e8de82922b5810e057831e855a48e))) (q (q (ReplayFast.packedGroup 6 0x1c099e21d593f6a53946512ac94a52e449328da85a52e414705794ea1248146129d056956414710c815e19594421298702879876e057843219594424fd81463d0449353a94f22528491051e94e0519465129de3a1e19e29124c49219c94b90dfdfc67f288522139b467f3a94a3608dda076837d0c1d26236c405b01683050e7c05a0e74237016823504ec05a04e4123016812100cc05a00c40db01680d9128c05a419449301690e111fc05a476447b016864511dc05a3e0446f016972511ac05a43e44670168c15117c05a30a445b0169031114c05a24e444f0168e8d066c05a066444701689ad110c05a5cb443b016972110dc05a62b4433016948510bc05a50b44270169449102c05a51c440701693e10fdc05a52043ef01698c50f8c05a60843db01696750f2c05a5ec43bf01698250e4c05a565438701698d10dec05a3ba435b01697310d5c05a60c434f016978d0d2c05a607433301695650cac05a49f430f0168edd0c0c05a3b942ef016967d0bac05a5a042c301696790acc05a59442af01686a90a2c05a639427701698dd09cc05a60d4267113845e17e845e113a1ca17942531269b45092c05a1bf825107bcd820c341bb016857e04a81ba04a8c361ff805a30d839e42e41bb36f8db233d839d068c05aa4341672248011058c05a191877e35640ffa59a8920018e11027c05a3ba8efe062a726a2b409b3fd8d8e44f407b2548f9e7e9401301e8012026908e528409b01e801206882f203f809d004c0fe5a38ad600480fe54281a201e827205885de059809a5958a361bd8a62374954a323825e92f82d1004c0fe01e809a068801205981ba595969a28c86f65a38aeeaa941bb85a807903fc0fe07b81a2045993103fc1a204594a2016809a06e80fe61241bb016824a03f81a21c281ba059846656d424b01680fe4c9805a03f8ef664741bb01e80ab0e1813d01ec05a06e80aa01e816502ac1ba02a81a2045993902ac1ba068969e52980aa56e809a6138be669097d902ac1ba0929921026c1a2099809a099816609c81a21bf80aa39694a2171969a63f8ca609d912e54d905629fa1e6406a1525f54277099827206880aa0598a3656d99ce647427307b98fa3e481a1099c272016826607b81ba64d80f65a580fe64c427309981ee527426701681ba2c5807b640812256e993a066807a06842431c4a1d5041c55204142271c4816d07bc1a2063cd2206341e7183870a0bb86f63928bde15584668cfa1e63f182728ab41d709d87120cf41c724f92028bea55906ec05a0688e8606e8eda38f41bb3a181a20308099068c05a075805a07182f24b1832a0c989661c0805a068816606e98a2301989d06ec05a07981c64b182f20c981ba0ca41e701681d72b59891071c05a51b805a59c80fe62741a3016988e0689672048958a066989d068c05a51b805a00e92724b1a1b200a4197154879902ac09a02a811606540ab016811602a89ae286885e4f940670168065065c2fe027c09e02a418f1bf8c9e9ab41674c6949a05996923249915059c05a526989661a9929058c0aa5a64147016953a16140ab02a968e016807a02a969209781621c08ad626681465a7816659587060899635059c2fe23e41635a4816254286725b7906e3f89025058d1f63bd93e5051cc065a3825e1c38716059965658d8dd2465859e212a1f217d40ab016807a02a8ede051816264b818e1c3871661097d28c79499063d5b219c8a4295891124479916097903e3f88ad60c7a6da1e78fa23748e6e77fa182843416302a807a051a1da058416728c8ac60ef87865b6416364895ae4c4930a5b78242166983e16997cd051c24a645a5061c0824a301992102ac07a02a824a941877693482ae1c099165f3983e196886902ac07a02aa33205141530168eea78a41475f4955219c81525e4876a4948145054ca32494886a1c08147099943102ac0aa4c69916324949902ad2d641b8fe22bf80aa60f928a324944d02ac05a3d3407b51181465a3805a01e99220308eda2dd829101ee3325f3805a00e821e49c807a048a7b22b4930e2ce80aa1c0983e1bd834d051c05a04895ad04bc05a03f410709d8a36195a97d03ccd82361802102de02a6d68852809402f0168e5a3b78045009cd8e32d40238359b9a214a0e5006c7222bd400f0168106008800e054805a15286fe770816278a400f0418ad2a5a800e00681a1008c19658c401b32f8a461f5897a07981de303400fa5a800e511805a5ed400f00680262b480220c783260bf800ea568b462f08fd9003c022006800e2b48c7d008c01a0088ad22ba812e984a8420518ab6059802e02d80f2235402f1788b0200b843904bc152041801a059812ea24818e0e180c25938116605418f46c914d059c05a071846904bc12e07880d295184aa138830104bc54a33b8dfa142846d006c1c6a5a801a04b8dce1c8412fa5a81c60068ad2984832600ac172095401b016815200a801a49291a2494812e1d741070418b4e2dc957a95f8379) (ReplayFast.packedGroup 6 0x3682da75c9dca7499af6776a8f60158f863cd822d035da4e13280d5036c2fa0bf848e2d0865e00a844a1fa822204a87220bc80da7879a4e007864a04183361548031041cd9a41f847d036c2fe0be848e2d0865e007812a1fa87220eb82f619d84f66809089035ddf674a82a66bf402b0be87ea0bf848e2d0865e04a87220eb83ce31682f6946809200a847217585da0c7801e19d90e613d853e18e846a0048e8603591ae1329e523dd9baa6ce8d362af40d778780d60368abe34b8d2680b40db6e5a0d2215a0ed035db327d888567d9402b1a1aa79006c01a1458e11006c36e0678932877817619d82f607281d2019817200689fe2878a222518206084a54622383269048a9200a80d6147874611e84a224a830284240d714c8d5a0588cfe24a8296997402b14a850e3b08161006c01a1438e11006c36e067893205d8676072817200a801a16a85c20b28cee3848392147a96669382da0f380d500ac36e0678029035c4661328d227889d7a1569afd029c89244f8011019c17205d86ce0dd836e0198e99028c97600440670bc94ee0dd836e05d8dde07681e207381aa27f8a1e0d4a9fe001850232c891e028403f30d868d00cc6fa0cc401f029803223b801e03593d9007c03203580da2bc88ee44d80660bf8e5a0a48ad6242801e00f8a46239a74a32285ae5e282bd007c01e00c88ee4fb83260878605019c01e00c88ee4f79a4201993ed036c01e00c86560368e461c58e0a0d040db23b80da4fe401f057801e041803223b811604d827a4f7413702988ee00c81164f68dfe1968e4a1bd8e52433410700788ee0488f95036c032035c11600740a700c801e0298032007811623b827a4f78e4a0358a322be9e2a8a4954a0de8dd232382923ff82d1019c13e007803219c88ee019946291193f1019c0660a4403310288ee101801e0028afa03680320a494ee2ad844d03dc83200440a703d81068cc80a5041c0f6048815e19c8ad204f839611788a20c28b1e78280121a18c0a21f9e5903dc1164fba2d68cc945e0c382e5029c0a60a440d704582e1029c13e02993f2101a9ba01940a70078afa002811610240672918066048815e00786722b4813e2ba8c9e1bf9e1e1cd82f24f7900e4fe803e0cb4067048815e2b4813e00788260a48a4622d946a00f81d632786fe50a83b6787403f00f801e1de8772019870204884621d9833e2b48122057829229183a9019c122057813e4fc88261d99461017ca52004403b00e92722b48aea2668a46a1b8ea23aaa142098403f04f83f6048815e007877a1dc8766101842e109803e00485ca405403f048815e2b48a526718291007c05e53e803e1dc8066519801e048832e10c406701794fa90d803f510801e048815e10c865601794fa04f94f2462855201994661bc879600f93f5019c01e01794fa04f94f210c80f607593f5017c01e048815e04f94f2462843215480660179442195904a4fd843e3f08145017c01e8eb801e04f94f2019805e5338cce10c85524fd813a3a54067007918a10c87021c6843e4fd405f007813e53c8432048815e019a60201740674628292019823e0968135019c01e04f94f210c8122057803a017c16e4fd401f53a843204e8066510801e53e805e5199a42057a16a01794663928066510813a53a84324fda63e281860e3d7849e8ac95a5017c05e05799ce0a4405f10c94ea04e8066510801e53e8e5a0bf80a653c8a36195826e5c096de4fd905e41b876a0eea37a3f88cfe0ae87521eaa69211580ce5088546383850e272805d007c15a007406704e80a653c80d6519945601940d7035843253a96de415a1e68c9a3a24fd40d702994f253a8432057801e0a194fa1dd93f651594662f7860e19392e62fb40a7348817e029837a03540a710c855205f815e02994661bc87ce04193f5029cd2290d80a5041d4ea05f815e28d8d22029837a035a406041417f34880a653a94f210c837a05f93f6065946609081e5065c0a60de817e4fd94f210ca406075944105fc432934835d029d4fa53a843200794fa0c094ea53c84320a880d602994ce24f81c60a0a55a519817e415a43a5db93f5029c3020a880d653e843202981c21c681964fd41c30a8830202981c203594ea28d94f210c99e24fd826a43041c30c084320709e3a13f8f41070c4321e18459065c17e53a94f2070a40653e81960a0c93e0a084a5070c43253a8a3653c946604194fa071819707094cd041d46610ca24e39086f63279535035c43251080d604194661c186f2830410751080d612c815e10c865653a8a3653c819614994f9035c15e51094ea0358106051c76251941071c084321958a3621a40d71c0815e10c944253a94f204193f5029d4f253a84aa0578492415a2f6879814612b944212d870202993f6035a94e53e876651940a7029876253ea49a51944b7057843253a8a3612c80a606594f912cc4324fd871278e44af05794f253a8492415a1e610c84ae49393f678e871a1c294fa901946512bc15e)) (q (ReplayFast.packedGroup 6 0x340fb3e496a9038c28e45540df3488379035c11200740cb04b801d02dcafa11491de59b819a62240a70188805027c322213885a6d2409b7fc9fee2149b51006c892004809a027801a6d9409f213885a6d8409b224809a004408b2248012003809e02280a62149b6a12e9b21029c67e812409f2248012003809e029885a1228019029c5d2003409f21388566c0409b8149b6a214a04900fcbae00fa95d025c4ba755408f75784ba774408b7c384ba81440872139dc9020c51a886407b75684ba77340670f6872a0fb40532be847603091dd013d08e019833a069a76e21e8a1e013805201e8921013c1a60bc8066984833a001804e04981020c38046a61818901ec51a343850601e40539db81a60bc8066984830201484e632d82b5014c2f2019a6129b1804f0198035012ca5a004402b0bf86e9006e046215a051003c01e00a801a003402b012802a32d404b012861500ac04a003804e023804a013800e00a82ce029404f00a8052003404b00a800e012804e014cd9636280a5013ccb6012dafe013802a0149e1e03280827269f62012a0c9020c0827868f0675e4083728836270840570048972007405340d800d013c00e1388e06003841e2c8402b007800e001802a020808a0c7402b00a8816a5a815100ac00e00a81e2218402b32f8151006c562014400f00380560068cea266902e0208cb6093802a01382de3608c42a578045013c056003801a026902d00acbb60fe8a0e20e872241840232258011006c00e32d801e0038056013801225d8c32027a7920298b2a011400f007800e00a809688480a60069e29003c02a0039e2aa5a802220ca1be0c0402300a805604383c1003c02a01580220218db636c8c4200340870218dda00a851e07e4087008802a04a805601f8086027a1de87c8bc655c8a4a31081a236c80faa5a81720fe87221bb81ba2ae409f029a792a57402300a8012025a2120278021025c012015815603780962168366285402b015802a25d80b63768046038809d02dc02a25da2120279e2900ac0560359e2a02d99ee38483c200c802a0c0831a173814d035c10625c801203583c1041de2a02dc056366895a0f0801a25c8379025c156787813e02d401b015800e027801a6bf81d204a8e7e01f842a27c81722a084fa0cd9df67878056770849e0a9810676585ce0c5831a0538395006dafe787801202d84c2006813a037401b787809e0068fd6025401b0278fd6015800e027842a0049e1e0f3801a3a4810a831a0d224d9f61006c05607e89de006410f00681f9027cd22004805600383ce787809e3668d6e02d84c2127837e6bf810a831a0d27b88c5e39f842a8229f6204388fe82e8516744410b2149e15027c05602981d235d8131015c20a0159fa6057a2120578012015815a064809e042885604d415f051801e25d8cb5056c1463618cb5051c1fe00741370949add042dc9a1269fc5015ccb6085801e015810a25d8012011a212013410b07c851e36e4057085801e363805602940d788480cb6bf9e1a2159e11027db5a04da02d026c976007405707c83062ed8a1100dc31e00d806e049823a091805619da49d015c01e0c7805607d809a3638209026c09a02740370c780362548b027e940370c780ba00da81e00740bb07a801d026e6120bf82fa0c7852e1fa8b020e399722544057a2b8b02062400f014800e009837602e83c201580520038026042837602e83c277080f207791d278581ca024801203b80d624c809a0d640bb0779e1605da8920e3a1f27878bc2784884a23180b1009cbd23a6400f014800e3a6a892381400f014810a0dd802678783c287ca96602980ca0749dc26bf9e1a00c9e12738813235084161758d761468696588835a0e8a26600340270dd802602980ba40b410ba578e9a0f08d8226e40970258d4634aa035025e02a34ba0e1014c1e278581ce73881da6bf80060149a067538cb67878e0613b84e27889d7a3178d2a42840530769afe0739ce202581e278580a6786a1f232d885a3379d4e78784ee10380520429e2104fc0de130813b2149ee104dc85680940f3753840278640d703ba89278a81da07281de1529e163a6837624c8cb6026dce235883b278888f25d840937859e122139e19015d02e26880ee24c404f03c809900cc31e01583262b580321ab804e42281360b580921b285c233b82ca0358391024c10687785ee39f809104dde1e17682ca0359e061e48391041dd2e1329d29024d08a78f9b0a7949dee1f6926d013d08a775403301583260c787ea052817a2b5a1de2b48a8e946a96608880927709d2601382da00c86f255d404f7759dca2e59af639f842246b9dd2060804e75c4093088831e877809239f842206081060de8152132829d041e7925a280120068132036c4ca4704093035908a78780321e49e05015c7ea04a82fa0bf87221238b42197802a01580920c7895a192801d015c056024c31608240570be82fe1238b42197802a11287ea04a87220eb83ce024a51a) (ReplayFast.packedGroup 6 0x30f802d012c05e0008056082804a01f838a25f4057017a9862ee821a01f897e01884960154063767884e2149da6a529af1017de1601e84ca1259e46a619da1012c04a1328057024a94a003404b3389e3ea5288526c2402b2ee80ca8818d4a34e9e221259dad000c0023a683c231d8cba000807a0f0802a2e8802f2ed808e024884e025402b000803604c81360938e9a0f08cb68828c7607b8cba2ec8bb605980ee010825616a85f5000c02200da89200a80027879e46781879200b803a110a95e10e846e030894a05d402fa24a95e87c8ce1000c036000a95e87c84ca024400300d800200b403b2b4805e2c6402fa5784ca78640030088036a248bf635080c2009a1f214484ca7849e1675e88c6000402b1708036a24803a030802e175a3e200a8082a59402b77b9e1e76a802a1ae801100bc4ca00e9e1a7799e162e085d674a820287c9d2a78488c602940230f3802600b80220f3803ba57803500bc0220f08c7607b8399008c02e0f0802200b804a2fa83ce00e8025012c3ea0f49d5d00ec02e0ff80ae31d837600880f203383ce120854a15384ba14385120e0806a053814a0329d5a7369d6609f8312142804223c9d5200e8cf20aa403b1b881be396a58601983ca08e80e100bc0ce0f3802e00ea8922ee8026143823202e403b00b80ce0f385d6009851208280c2053803100bc022033802e00e84ca08383ea794403b00e804a10591f1012dd7e0f99b0500bdd7a0fa9e19008c0ce77480220f19d720f79d4600b803b2ee823100bc0ce0089dd275c83de75185da7779dc239b9dd5008c0ce01585c200e802e01580ce0f38062031807287c91ae008804a0ab40631ab9d2676e82020f385fe1638faa87c8efa772806208a405700b837277080ce0ff80ae015861a1879dba02d80aa1ac8012121848201a83120388041015c3cea4e8cf20f0403b76e9dc20f3801200986b21429dc500bc0ce0f385d60ff82c60ab83ce03385d60ff80ae01b82c644083727749dc2186861e76e80b602a86b21448012776803a0c486e2904807a0158d3200b80c9033c3ce61e80cea248035033c0ce7749dbe1069af60fc9d720f3820a009851205380c1033c0ce1329e061049e51030cd3e03040cf77d841278640c336c80c902dc6be1b6801102ade2e7548402771403b1b684e20f58481004c01200e811603d403b00480b6030803a02a80cd00ec03a03e40c300e80c203ec04e58b40c3030801103dc01200e97a6030801200e97a603380aa02d40c305780f500ec0fa617801202d80f6030816eaa2905a8ac803a57b901900ec03a03240fb004811603d801201380c205b80b6290965a44b905a8ac95ee11340c302d803a016c8aa032403b04180b5004c34a0d580b600e8106032819e05b92d6416813e0c7816a4048ac6329805a05680b600e835604180ca067816e2b192d6416901204f831e05a8ca60168cfa001801225083be04b807a3748ffd016c3e2016a48900ec0c205b835602d803a06040c303d83560d3866637f80b62b692d62b19056417924203083be40fa37a0878bfe2b589ea923a59a032804e0648c1e29c885a0ac89fa27499fe0c9870235da57100ec32a00e83bd030c0c22b583bd030c0f6290912e41780fa0ef40b7013815206580b605b810a032830e03080f639196de416a2b238a985d030c0f605b96de417903e4169012415a2f628d86720458df696f8e3a9b6818a5988cc22fd8dd20018ad636e89be36b815a1fc8c8e596812a59740b7065815203280f60a8804e03080b5065c356065819f2be804e060c1820ac419705480ca0c381930019e2a778813e0c78132132849679988de76d415334883963488c9e8e641070418152064811661741934418151041c1523488105062c25e59841530d5804e0ac8152060c00a0d241533488afa0de813e05483262a4a5c9054cab6972413f09783bd01dc07604940570178055004c13e004410b042966d03dc15206083320459581004c0f6004891d060c04e540413b04e8255028c0a2059417f02880c905dcd0203241530489a5604c813605d80e6054824e30480424a783be033979905dc00e0928c1204083bd033c6fe013816e05d80ce05d816e5c0829a560417705d81b2304417b0358221033c0ce540417701396620459871047c11e032417300180c905bc04e486416303d891d015c0562c6415f0328226041c04e3e4965903ec10e307403b00e843d032c04e041828a03280f9007c1fa0074013004801d028c0a20074113044801d03bc0ee007415b25a801d055c97a0074153076801d053c1de007413f06b801d03ac0ea007413b067801d04dc176007413305c801d039c0e6007412f2b297b900fc36e00f408f0239e1901ec07a78540172b58015009c026086412b2b08811013c04e23b41272118815004c95e004411b3108011044c11a00440ef03b8011043ca4a004410b1658271041c0fa0328f9265940cf04180ce04041075b78a3609b86563d540fb03e82e9040c6fe))))) (q (ReplayFast.packedGroup 5 0x3800a005825e0e1400f190800b002800e0049e65000c00e000808e02c40172b48326003804a000ca7a00040130288001003cbf2000400b0378001001c18e000c17200080c6040814e1bf8031000c006000800e1be808d001c0160008172877801a008800605f807200380da46b40070008012005801a877804e05c81460078006a57802a00280ba02c402305c80cd006e1de05ca98602980cd005c1720048046000824e0c38af20068cf201b8066051801e022813633a89b62ed82de1b4810e32e839e02f836a005401b05c83c1004c002003817202d8ad23128cbe00e805600781361be8126012832600483c20198089004c5ce027808201fa8d600f800700b8019000c02600080b60138cbe312807a0328051000c172000814e030400300d8026013801205c86fa02380220308006000813242d804208d843a110846e250806a058404305c824e044805e01d806100dc17200c402705c824e695813204d803601680d603980420098091016c1720938c126958cea016804602a806e022405b088867900dc1720349a5604d813205c824e00d80d603980420f080ae02440370919a56048817299d830e08883c202b8095004c05a048817200d8012011403705c817a188803602b8099016c172034805a004c30e004811e02140d301180cf78a9de212584ca76da986799405b013805a01480b60138cbe032c2c202c819a0e1405709380360c7a61205180562cb40c705c80c3082821aa618481002c00a0bb40bb2508005029c06e0198019017c05e099400b10d800a09d408705c8036009c02602180a60f0403f00f80c902dc156032405301480c902bc6ae03f80c9011c04603240ab07b80c9029c6aea5940a33488465004c01251580c9027d76a004409b20d8011025c44600440933158011023e9ba00440871aba209020ce62004407f397801101ecec6032407336680c901bcd8e032406b33e80c9019cd82032404b0bf8011006c00e006849601240630219dd1017c0ea095405703a8145012c166027809900cc0027704007001803206d818632d40070128056032800600c404b0129131015cd2201283469c99e45012c03213b9e4a0349e4618f9a067908d2605c40330009dcd00bc51e030402b04680c9000c02e000824e012802a0828e120528112007813a00c402b000802e012805ea61802a086811a044801e02881420e9404b3a683c231d8cb632e811a2ed8112022402f000805e0128e9a0f08c7632d8cba) (ReplayFast.packedGroup 1 0x6002804e00082c20978015000c002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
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
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  intro h8 h16 h22 h42 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31774 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 34 5 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1002,(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨(R Z1755 u42 42),(R (zp true [26,41,62] [] 0 0 (by decide)) u42 42),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2639,(zp false [5,17,30] [] 0 0 (by decide)),Z2639,Z2639⟩⟩,⟨⟨Z179,(zb 61 5 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z179⟩,⟨(R u87 Z1183 87),(zp true [11,14,28] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z2021,Z2021⟩,⟨(R u87 Z2823 87),(zp false [6,20,53] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1361,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1361,Z1361⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1572,(zp true [19,28,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R Z2457 u16 16),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,(zp false [17,33,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 4 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1028,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u124 124),Z1028,Z1028⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2673,(zp false [5,20,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1200 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z2060,Z2060⟩,⟨Z2853,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(zp true [26,28] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R (zp true [14,26,41] [] 0 0 (by decide)) u42 42),Z1410,Z1410⟩,⟨bk43.2.2.1.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3105,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(zp true [19,35,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3432,(zp false [18,23,39] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 5 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R Z1068 u23 23),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1881,(zp true [28,47,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,27,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z315,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),Z315,Z315⟩,⟨Z1247,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1247,Z1247⟩,⟨(R Z2098 u102 102),(zp true [38,47,55] [] 0 0 (by decide)),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2877,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,31] [32] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1440 90),(zp true [14,31,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(zp false [17,18,51] [] 0 0 (by decide)),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [41,59] [32] 0 1 (by decide)) u42 42) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,(zp true [19,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3498,(zp false [20,23,24] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1108 22),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u42 42),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1949,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1949,Z1949⟩,⟨Z2787,(zp false [5,51,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [11,41] [16] 1 0 (by decide)) u42 42),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1335 90),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z599,(zp true [28,62] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1489,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z1489,Z1489⟩,⟨bk45.2.2.1.1.1,(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3263,(zp false [17,23,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u87 Z980 87),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1673 u94 94),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3585,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1007,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨(R Z1778 u102 102),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2647,(zp false [5,17,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z184,(zb 62 2 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z184⟩,⟨(R u87 Z1187 87),(R (zp true [11,14,41] [] 0 0 (by decide)) u42 42),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z2043,Z2043⟩,⟨Z2830,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,55] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1384,(zp true [14,19,35] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [35,41] [32] 0 0 (by decide)) u42 42),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1578,(zp true [19,28,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2475,(zp false [3,17,23] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3351,(zp false [17,39,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1032,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u102 102),Z1032,Z1032⟩,⟨Z1850,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u42 42) u102 102),Z1850,Z1850⟩,⟨(R Z2679 u124 124),(zp false [5,23,27] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u22 Z1216 22),(zp true [11,26,35] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2072 u8 8),(R (R (R (zp true [37,41,59] [] 0 0 (by decide)) u42 42) u102 102) u124 124),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2862 u64 64),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [26,35] [16] 1 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1418,(zp true [14,28,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R (R (zp true [19,37,41] [] 0 0 (by decide)) u42 42) u102 102),Z1608,Z1608⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3437,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,(zb 51 5 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R u22 Z1096 22),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1886,(R (zp true [31,35,41] [] 0 0 (by decide)) u42 42),Z1886,Z1886⟩,⟨(R u62 Z2742 62),(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1276 u26 26),(zp true [11,31,38] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u42 42) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2881,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1445,(zp true [14,35,47] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk109.2.1.1.1.1,(zp false [27,54] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3235 u64 64),(zp false [17,20,27] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z936,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z936,Z936⟩,⟨Z1636,(zp true [26,28,35] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3506,(zp false [20,23,33] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,(m.conC 8 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z161⟩,⟨(R u22 Z1112 22),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1962,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z1962,Z1962⟩,⟨(R Z2809 u23 23),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z383,(zp true [11,55] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R u90 Z1342 90),(R (zp true [11,38,41] [] 0 0 (by decide)) u42 42),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2946,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),(zp true [31,38] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1507,(zp true [14,47,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3310,(zp false [17,27,51] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨Z990,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.2.1.2.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3614,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1017,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u124 124),Z1017,Z1017⟩,⟨(R Z1782 u102 102),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2651,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z188,(R (zp true [59] [16,32] 0 1 (by decide)) u124 124),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z188⟩,⟨(R u87 Z1191 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,(R (zp true [35,41,62] [] 0 0 (by decide)) u42 42),Z2048,Z2048⟩,⟨Z2840,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [19,26] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,(zp true [14,19,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.2.1.1.2.1.2,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3047 u124 124),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(zp true [35,55] [32] 0 1 (by decide)),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1585,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨(R Z2485 u80 80),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3375,(zp false [17,53,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 47 3 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1036,(R (zp true [7,28,55] [] 0 0 (by decide)) u8 8),Z1036,Z1036⟩,⟨Z1861,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1861,Z1861⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1233 87),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2083,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z2083,Z2083⟩,⟨Z2868,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z505 90),(zp true [26,47] [16] 1 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1422,(R (zp true [14,28,41] [] 0 0 (by decide)) u42 42),Z1422,Z1422⟩,⟨bk45.1.2.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1612 87),(R (zp true [19,38,41] [] 0 0 (by decide)) u42 42),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3463,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 5 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1100 22),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1890,(zp true [31,35,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u22 Z2750 22),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z333,(zp true [11,26] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R u90 Z1283 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2885,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z565,(R (zp true [28,41] [32] 0 1 (by decide)) u42 42),Z565,Z565⟩,⟨(R u90 Z1453 90),(R (R (zp true [14,37,41] [] 0 0 (by decide)) u42 42) u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3241,(zp false [17,20,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z960,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z960,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [26,28,55] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3553,(zp false [20,23,54] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,(m.conC 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z165⟩,⟨(R u87 Z1175 87),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u42 42),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,(zp true [31,47,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2815,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z395,(zp true [14,26] [32] 0 1 (by decide)),Z395,Z395⟩,⟨(R u90 Z1353 90),(R (zp true [11,41,55] [] 0 0 (by decide)) u42 42),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u90 Z2982 90),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z618,(zp true [31,47] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R Z1515 u94 94),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3314 u126 126),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z994,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3619,(zp false [20,30,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 4 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z1021,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2660,(zp false [5,20,27] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z192,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(zp false [51,53,57] [] 0 0 (by decide)),Z192⟩,⟨(R u87 Z1196 87),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2052,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z2052,Z2052⟩,⟨Z2846,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [19,41] [32] 0 1 (by decide)) u42 42),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1399,(zp true [14,26,31] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3075 u64 64),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (zp true [37,41] [16] 0 0 (by decide)) u42 42) u102 102),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),(zp true [19,31,55] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3412,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 48 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1040,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u102 102),Z1040,Z1040⟩,⟨Z1870,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z1870,Z1870⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z275 78),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u42 42),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1237 87),(zp true [11,28,38] [] 0 0 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2093,(R (zp true [38,41,47] [] 0 0 (by decide)) u42 42),Z2093,Z2093⟩,⟨Z2873,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1432,(zp true [14,31,35] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R (R u62 Z3179 62) u64 64),(zp false [17,18,23] [] 0 0 (by decide)),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [41,47] [32] 0 1 (by decide)) u42 42),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u87 Z1616 87),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u42 42) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3489,(zp false [18,39,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 9 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1104 22),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [11,31] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1292,(zp true [11,35,47] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2203,(zp false [3,23] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2889,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z588 u16 16),(zp true [28,55] [32] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨bk109.1.2.1.1.2,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3258,(zp false [17,23,30] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u87 Z969 87),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1658,(zp true [26,31,38] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3574,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,(m.conC 7 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z175⟩,⟨(R u87 Z1179 87),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u42 42) u102 102),Z2006,Z2006⟩,⟨Z2819,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z402,(zp true [14,31] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R u90 Z1357 90),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.1.1,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [31,55] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1521 22),(R (zp true [19,26,41] [] 0 0 (by decide)) u42 42),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3322,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z998,(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨Z1731,(zp true [26,38,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2626,(zp false [5,17,20] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3635,(zp false [20,39,51] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 35 2 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.2.1⟩,⟨Z1003,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨(R Z1756 u42 42),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2642,(zp false [5,17,39] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z180,(zb 62 0 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z180⟩,⟨(R u87 Z1184 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,(R (zp true [35,38,41] [] 0 0 (by decide)) u42 42),Z2025,Z2025⟩,⟨Z2827,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,41] [16] 1 0 (by decide)) u42 42),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1362,(zp true [14,19,26] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [35,38] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1573,(zp true [19,28,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,(zp false [17,33,51] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,(zb 44 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z35⟩,⟨Z1029,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1029,Z1029⟩,⟨Z1837,(zp true [28,35,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2675 u124 124),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1201,(zp true [11,19,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2061,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z2061,Z2061⟩,⟨Z2856,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [26,28] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,(zp true [14,26,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z750,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z750,Z750⟩,⟨Z1605,(R (zp true [19,35,41] [] 0 0 (by decide)) u42 42),Z1605,Z1605⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3433,(zp false [18,23,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 51 0 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1082 87),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1882,(zp true [28,55,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z318,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),Z318,Z318⟩,⟨(R Z1253 u86 86),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2099 u102 102),(R (zp true [41,47,55] [] 0 0 (by decide)) u42 42),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2878,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1441 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3211,(zp false [17,18,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z923 90),(R (zp true [41,62] [32] 0 1 (by decide)) u42 42),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1626,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1626,Z1626⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3500,(zp false [20,23,27] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1109 22),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1955,(zp true [31,38,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2790,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2790,Z2790⟩⟩,⟨⟨Z348,(R (zp true [11,41] [32] 0 1 (by decide)) u42 42),Z348,Z348⟩,⟨(R u90 Z1336 90),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk43.2.1.1.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z605,(zp true [31,35] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1490,(R (zp true [14,41,62] [] 0 0 (by decide)) u42 42),Z1490,Z1490⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3298,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3589,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 2 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1008,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u42 42),Z1008,Z1008⟩,⟨(R Z1779 u102 102),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2648,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨Z185,(zb 62 3 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z185⟩,⟨(R u87 Z1188 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(R (zp true [35,41,47] [] 0 0 (by decide)) u42 42),Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1385,(zp true [14,19,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [35,41] [32] 0 1 (by decide)) u42 42),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1579,(zp true [19,28,55] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨Z2482,(zp false [3,17,27] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3353,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1033,(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),Z1033,Z1033⟩,⟨Z1853,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨(R Z2680 u124 124),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,31] [16] 0 0 (by decide)) u8 8),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1219,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1219,Z1219⟩,⟨Z2080,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u42 42) u102 102),Z2080,Z2080⟩,⟨(R Z2865 u64 64),(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(zp true [14,28,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,54] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1609 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.1.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3439,(zp false [18,27,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 2 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1097 22),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u42 42),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1887,(zp true [31,35,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2746,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z330,(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),Z330,Z330⟩,⟨(R Z1278 u26 26),(R (zp true [11,31,41] [] 0 0 (by decide)) u42 42),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [41,55,62] [] 0 0 (by decide)) u42 42),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2882,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1447,(zp true [14,35,55] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3236 u64 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [47,62] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1646 u16 16),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3524,(zp false [20,23,39] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 59 3 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z162 u8 8)⟩,⟨(R u22 Z1113 22),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u42 42),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1964,(R (zp true [31,41,62] [] 0 0 (by decide)) u42 42),Z1964,Z1964⟩,⟨(R Z2810 u23 23),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z386,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z386,Z386⟩,⟨(R u90 Z1347 90),(zp true [11,38,55] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u62 Z2947 62),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z615,(R (zp true [31,41] [16] 1 0 (by decide)) u42 42),Z615,Z615⟩,⟨Z1510,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,5,17] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z991,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z991,Z991⟩,⟨Z1678,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1678,Z1678⟩,⟨bk49.2.1.1.2.2.2,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3615,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1018,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨Z1784,(R (zp true [28,31,41] [] 0 0 (by decide)) u42 42),Z1784,Z1784⟩,⟨Z2652,(zp false [5,18,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z189,(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),(zp false [39,53,54] [] 0 0 (by decide)),Z189⟩,⟨(R u87 Z1192 87),(zp true [11,19,28] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,(zp true [35,47,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2841,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),(zp true [19,28] [32] 0 1 (by decide)),(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1395,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(zp false [17,18] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1588,(zp true [19,31,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2486 u80 80),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3385,(zp false [17,53,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 4 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1037,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u124 124),Z1037,Z1037⟩,⟨Z1862,(R (zp true [28,38,41] [] 0 0 (by decide)) u42 42),Z1862,Z1862⟩,⟨bk49.2.2.1.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u102 102),Z244,Z244⟩,⟨(R u87 Z1234 87),(zp true [11,28,31] [] 0 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2084,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u124 124),Z2084,Z2084⟩,⟨Z2869,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z512,(zp true [26,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1423,(zp true [14,28,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.1.1.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3153 u126 126),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1613 87),(zp true [19,38,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3465,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [11,28] [16] 1 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1284 90),(zp true [11,31,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2886,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z579,(zp true [28,47] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1456,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1456,Z1456⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3242,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3555,(zp false [20,23,57] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z172,(m.conC 1 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z172⟩,⟨(R u87 Z1176 87),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1968,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z1968,Z1968⟩,⟨Z2816,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z398,(zp true [14,28] [16] 1 0 (by decide)),Z398,Z398⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u42 42) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u90 Z2992 90),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [31,47] [32] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1516 u94 94),(zp true [19,26,35] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,9,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3315 u124 124),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z995,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3620,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 39 2 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1023,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u42 42),Z1023,Z1023⟩,⟨bk107.1.1.2.2.1.2,(zp true [28,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2661,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2661,Z2661⟩⟩,⟨⟨Z193,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z193⟩,⟨(R u87 Z1197 87),(R (zp true [11,19,41] [] 0 0 (by decide)) u42 42),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,(zp true [35,55,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2847,(zp false [9,23,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z488 90),(zp true [19,47] [16] 1 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,(zp true [14,26,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3076,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨Z724,(R (R (zp true [37,41] [16] 1 0 (by decide)) u42 42) u102 102),Z724,Z724⟩,⟨Z1601,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3413,(zp false [18,23,27] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 48 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.1⟩,⟨Z1041,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),Z1041,Z1041⟩,⟨Z1875,(R (zp true [28,41,62] [] 0 0 (by decide)) u42 42),Z1875,Z1875⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z284 78),(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u42 42),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1244,(R (zp true [11,28,41] [] 0 0 (by decide)) u42 42),Z1244,Z1244⟩,⟨Z2094,(R (zp true [38,41,55] [] 0 0 (by decide)) u42 42),Z2094,Z2094⟩,⟨Z2874,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1433,(zp true [14,31,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R u62 Z3180 62) u64 64),(zp false [17,18,27] [] 0 0 (by decide)),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [41,55] [16] 1 0 (by decide)) u42 42),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1617,(R (zp true [19,41,62] [] 0 0 (by decide)) u42 42),Z1617,Z1617⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3493,(zp false [18,39,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 4 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1105 22),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(zp false [5,30,53] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1293,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨Z2204,(zp false [3,51] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2890,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z589,(zp true [28,55] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1468,(R (zp true [14,38,41] [] 0 0 (by decide)) u42 42),Z1468,Z1468⟩,⟨bk109.2.1.2.1.1,(zp false [33,39] [40] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3260,(zp false [17,23,39] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z970,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1660,(R (zp true [26,31,41] [] 0 0 (by decide)) u42 42),Z1660,Z1660⟩,⟨bk113.1.2.2.2.1,(zp false [5,6,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3575,(zp false [20,27,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z176,(zb 61 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z176⟩,⟨(R u87 Z1180 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z2017,Z2017⟩,⟨(R u87 Z2820 87),(zp false [6,17,53] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [14,35] [16] 1 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,47,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [31,55] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),(zp true [19,26,47] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3325,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z999,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u124 124),Z999,Z999⟩,⟨Z1743,(R (zp true [26,41,47] [] 0 0 (by decide)) u42 42),Z1743,Z1743⟩,⟨Z2628,(zp false [5,17,23] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3637,(zp false [20,39,53] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 3 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1004,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨Z1771,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨Z2645,(zp false [5,17,51] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z181,(m.conC 6 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z181⟩,⟨(R u87 Z1185 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2035,(zp true [35,38,47] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u87 Z2828 87),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,41] [32] 0 1 (by decide)) u42 42),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1365,(zp true [14,19,28] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [15,53] [40] 0 0 (by decide)) u16 16) u80 80),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [35,41] [16] 0 0 (by decide)) u42 42),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1575,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1575,Z1575⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 44 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1030,(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),Z1030,Z1030⟩,⟨Z1847,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1847,Z1847⟩,⟨(R Z2676 u124 124),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,28] [16] 0 0 (by decide)) u8 8),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u22 Z1212 22),(zp true [11,26,28] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u42 42) u102 102),Z2063,Z2063⟩,⟨Z2859,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z498 78),(zp true [26,31] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(zp true [14,26,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1606 87),(zp true [19,35,47] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3434,(zp false [18,23,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 51 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1083 87),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,27,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1254,(zp true [11,31,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2100,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u42 42) u124 124),Z2100,Z2100⟩,⟨Z2879,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,35] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1442 90),(zp true [14,35,38] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,51] [40] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3232 u64 64),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [47,55] [16] 1 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1627,(zp true [19,55,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3501,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,(zb 59 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z139⟩,⟨(R u22 Z1110 22),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1956,(R (zp true [31,41,47] [] 0 0 (by decide)) u42 42),Z1956,Z1956⟩,⟨Z2793,(zp false [5,53,54] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨Z380,(zp true [11,47] [16] 1 0 (by decide)),Z380,Z380⟩,⟨(R u90 Z1337 90),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z612 u80 80),(zp true [31,35] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(zp true [14,47,55] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3299,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3299,Z3299⟩⟩,⟨⟨Z986,(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2574,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2574,Z2574⟩,⟨Z3591,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 3 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1009,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨(R Z1780 u102 102),(zp true [28,31,35] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2649,(zp false [5,18,23] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z186,(zb 62 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z186⟩,⟨(R u87 Z1189 87),(zp true [11,14,55] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,(R (zp true [35,41,55] [] 0 0 (by decide)) u42 42),Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z455,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z455,Z455⟩,⟨Z1388,(R (zp true [14,19,41] [] 0 0 (by decide)) u42 42),Z1388,Z1388⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u80 80),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z715 78),(zp true [35,47] [16] 1 0 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1582,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨(R Z2483 u80 80),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3357,(zp false [17,51,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 47 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1034,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u42 42),Z1034,Z1034⟩,⟨Z1856,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1856,Z1856⟩,⟨Z2681,(zp false [5,23,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1226 u8 8) u23 23),(R (zp true [11,26,41] [] 0 0 (by decide)) u42 42),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2081,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z2081,Z2081⟩,⟨(R Z2866 u64 64),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,38] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1420,Z1420⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z776,(R (zp true [38,41] [32] 0 1 (by decide)) u42 42),Z776,Z776⟩,⟨Z1610,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1610,Z1610⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3460,(zp false [18,27,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 3 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u22 Z1098 22),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1888,(zp true [31,35,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u62 Z2748 62),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z331,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),Z331,Z331⟩,⟨(R Z1279 u26 26),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u42 42) u124 124),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2883,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1450 90),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3238,(zp false [17,20,39] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1647 u64 64),(R (zp true [26,28,41] [] 0 0 (by decide)) u42 42),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3525,(zp false [20,23,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 59 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z163 u8 8)⟩,⟨(R u22 Z1114 22),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u42 42),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1965,(zp true [31,47,55] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2811 u23 23),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z391,(zp true [11,62] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R u90 Z1348 90),(zp true [11,38,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.2.1.1.1.2.1,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u62 Z2957 62),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [31,41] [32] 0 1 (by decide)) u42 42),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1513 u94 94),(zp true [14,55,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,5,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z992,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3616,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z1019,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,31,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2653,(zp false [5,20,23] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z190,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z190⟩,⟨(R u87 Z1193 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z2050,Z2050⟩,⟨Z2843,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(zp true [19,31] [32] 0 1 (by decide)),(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1397,(zp true [14,19,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2242,(zp false [17,20] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1591,(R (zp true [19,31,41] [] 0 0 (by decide)) u42 42),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3388,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 10 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.2⟩,⟨Z1038,(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),Z1038,Z1038⟩,⟨Z1867,(R (zp true [28,41,47] [] 0 0 (by decide)) u42 42),Z1867,Z1867⟩,⟨bk113.2.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),Z247,Z247⟩,⟨(R u87 Z1235 87),(zp true [11,28,35] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2085,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),Z2085,Z2085⟩,⟨Z2870,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,55] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1430,(zp true [14,28,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u62 Z3165 62),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,62] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1614,(R (zp true [19,41,47] [] 0 0 (by decide)) u42 42),Z1614,Z1614⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3467,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 55 2 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1102 22),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u42 42) u102 102),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R (R Z2781 u102 102) u126 126),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z335,(zp true [11,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u90 Z1286 90),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,(zp false [3,17] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2887,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z586 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1464 u124 124),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3244,(zp false [17,23,27] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z967 87),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3560,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z173,(zb 61 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z173⟩,⟨(R u87 Z1177 87),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,(zp true [31,55,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u87 Z2817 87),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [14,28] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [11,41,62] [] 0 0 (by decide)) u42 42),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2225 43),(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1517 u94 94),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z996,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u42 42),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.2,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3632,(zp false [20,33,39] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1026,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1026,Z1026⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2666,(zp false [5,20,51] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1198 87),(zp true [11,19,47] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2055,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨Z2850,(zp false [9,27,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [19,55] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1408,Z1408⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3077 u64 64),(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [37,41] [32] 0 0 (by decide)) u42 42) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,(zp true [19,31,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u49 Z2505 49),(zp false [3,18,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 48 2 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.1⟩,⟨Z1042,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u42 42),Z1042,Z1042⟩,⟨Z1876,(zp true [28,47,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.2.1.1,(zp false [5,27,33] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u42 42),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1245,(zp true [11,28,47] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2095,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z2095,Z2095⟩,⟨Z2875,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2875,Z2875⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,31] [16] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1435 u26 26),(R (zp true [14,31,41] [] 0 0 (by decide)) u42 42),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.1.2.1,(zp false [23,53] [40] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u62 Z3181 62) u64 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [41,55] [32] 0 1 (by decide)) u42 42),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1618 87),(zp true [19,47,55] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2521 113),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(zp false [18,51,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1106 22),(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u102 102) u124 124),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1939 u102 102),(R (zp true [31,38,41] [] 0 0 (by decide)) u42 42),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [5,39,53] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1296,(zp true [11,35,62] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2205,(zp false [3,54] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2891,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1471,(R (zp true [14,41,47] [] 0 0 (by decide)) u42 42),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(zp false [51,53] [40] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(zp false [17,23,51] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z971,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u102 102),Z971,Z971⟩,⟨Z1669,(zp true [26,31,47] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3578,(zp false [20,27,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,(zb 61 3 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z177⟩,⟨(R u87 Z1181 87),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨Z2821,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u80 80),(zp true [14,35] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.1.2.2,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨Z2435,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2435,Z2435⟩,⟨Z3326,(zp false [17,30,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1000,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨Z1744,(R (zp true [26,41,55] [] 0 0 (by decide)) u42 42),Z1744,Z1744⟩,⟨Z2633,(zp false [5,17,27] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3639,(zp false [20,51,53] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1005,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u102 102),Z1005,Z1005⟩,⟨Z1772,(zp true [26,47,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2646,(zp false [5,17,53] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z182,(zb 62 1 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z182⟩,⟨(R u87 Z1186 87),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,(zp true [35,38,55] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u87 Z2829 87),(zp false [6,27,53] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1383,(zp true [14,19,31] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.1.1,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [35,41] [16] 1 0 (by decide)) u42 42),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1576,(R (zp true [19,28,41] [] 0 0 (by decide)) u42 42),Z1576,Z1576⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,(zp false [17,39,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 44 4 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨Z1031,(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),Z1031,Z1031⟩,⟨Z1849,(zp true [28,35,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2678 u124 124),(zp false [5,23,24] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,28] [16] 1 0 (by decide)) u8 8),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u22 Z1214 22),(zp true [11,26,31] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2066,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u42 42) u102 102),Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [26,31] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(zp true [14,26,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1607 87),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3436,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 4 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R Z1093 u86 86),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1885,Z1885⟩,⟨Z2734,(zp false [5,27,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z328,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u124 124),Z328,Z328⟩,⟨(R Z1275 u26 26),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2101 u102 102),(R (zp true [41,47,62] [] 0 0 (by decide)) u42 42),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2880,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1444,(R (zp true [14,35,41] [] 0 0 (by decide)) u42 42),Z1444,Z1444⟩,⟨bk109.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3234 u64 64),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(zp true [47,55] [32] 0 1 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1630,(zp true [26,28,31] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3505,(zp false [20,23,30] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,(zb 59 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z141⟩,⟨(R u22 Z1111 22),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1959,(R (zp true [31,41,55] [] 0 0 (by decide)) u42 42),Z1959,Z1959⟩,⟨Z2795,(zp false [5,53,57] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z382,(zp true [11,47] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u90 Z1341 90),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2942,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1506,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1506,Z1506⟩,⟨bk109.2.2.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3300,(zp false [17,27,39] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z989,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u124 124),Z989,Z989⟩,⟨(R Z1676 u80 80),(R (zp true [26,35,41] [] 0 0 (by decide)) u42 42),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3613,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 4 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.2⟩,⟨Z1016,(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),Z1016,Z1016⟩,⟨Z1781,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1781,Z1781⟩,⟨Z2650,(zp false [5,18,27] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z187,(zb 62 5 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z187⟩,⟨(R u87 Z1190 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z2047,Z2047⟩,⟨Z2834,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z459,(zp true [14,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1391,(zp true [14,19,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(zp true [35,47] [32] 0 1 (by decide)),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1584,(zp true [19,28,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2484 u80 80),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3359,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 2 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨Z1035,(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),Z1035,Z1035⟩,⟨Z1858,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1858,Z1858⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1232 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2082,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),Z2082,Z2082⟩,⟨Z2867,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [26,41] [32] 0 1 (by decide)) u42 42),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1421,(zp true [14,28,38] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R Z2294 u124 124),(zp false [20,23] [46] 0 1 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [38,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1611,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1611,Z1611⟩,⟨bk113.1.1.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3462,(zp false [18,27,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 54 4 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.1.2.1.2.1⟩,⟨(R u22 Z1099 22),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1889,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u87 Z332 87),(zp true [11,14] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1281 90),(zp true [11,31,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2884,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z559,(R (zp true [28,41] [16] 0 0 (by decide)) u42 42),Z559,Z559⟩,⟨(R u90 Z1451 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3239,(zp false [17,20,51] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3545,(zp false [20,23,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 59 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z164 u8 8)⟩,⟨(R u22 Z1115 22),(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u42 42) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1966,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1966,Z1966⟩,⟨(R Z2812 u23 23),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z392,(zp true [14,26] [16] 1 0 (by decide)),Z392,Z392⟩,⟨(R u90 Z1349 90),(R (zp true [11,41,47] [] 0 0 (by decide)) u42 42),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R Z2970 u26 26) u42 42),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [31,47] [16] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1514 u94 94),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z993,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [26,37,41] [] 0 0 (by decide)) u42 42) u102 102),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3618,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 3 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1020,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1020,Z1020⟩,⟨Z1807,(zp true [28,31,55] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2654,(zp false [5,20,24] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z191,(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(zp false [51,53,54] [] 0 0 (by decide)),Z191⟩,⟨(R u87 Z1195 87),(zp true [11,19,35] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(zp true [35,47,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2844,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),(zp true [19,35] [32] 0 1 (by decide)),(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1398,(zp true [14,26,28] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3074 u64 64),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1599,(zp true [19,31,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3390,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1039,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z1039,Z1039⟩,⟨Z1869,(R (zp true [28,41,55] [] 0 0 (by decide)) u42 42),Z1869,Z1869⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u42 42),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1236 87),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2092,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),Z2092,Z2092⟩,⟨Z2871,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,55] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1431,(zp true [14,28,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u62 Z3176 62),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [41,47] [16] 1 0 (by decide)) u42 42),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1615 87),(R (zp true [19,41,55] [] 0 0 (by decide)) u42 42),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3488,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 3 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u22 Z1103 22),(R (R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u42 42) u102 102),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),(zp true [11,31] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1287 90),(R (zp true [11,35,41] [] 0 0 (by decide)) u42 42),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,(zp false [3,18] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2888,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z587 u16 16),(zp true [28,55] [16] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1466,Z1466⟩,⟨bk109.1.2.1.2.1,(zp false [30,51] [40] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3246,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z968 87),(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1656,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1656,Z1656⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3572,(zp false [20,24,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z174,(zb 61 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z174⟩,⟨(R u87 Z1178 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1996,Z1996⟩,⟨Z2818,(zp false [6,17,20] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z401 u80 80),(zp true [14,31] [16] 1 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,47,55] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2999,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,55] [16] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1518,(zp true [19,26,38] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3317,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z997,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,38,41] [] 0 0 (by decide)) u42 42),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3633,(zp false [20,33,51] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 42 2 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.2.1.1.1⟩,⟨Z1027,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [28,35,41] [] 0 0 (by decide)) u42 42),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2667,(zp false [5,20,53] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1199 87),(zp true [11,19,55] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2057,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u42 42) u102 102),Z2057,Z2057⟩,⟨Z2852,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(zp true [14,26,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3078 u64 64),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [37,41] [32] 0 1 (by decide)) u42 42) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1603 87),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3418,(zp false [18,23,33] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 48 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1051 22),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1880,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1880,Z1880⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,27,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),Z300,Z300⟩,⟨Z1246,(zp true [11,28,55] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨(R Z2096 u102 102),(R (zp true [38,41,62] [] 0 0 (by decide)) u42 42),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,31] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1437 u26 26),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R u62 Z3182 62) u64 64),(zp false [17,18,39] [] 0 0 (by decide)),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z883,(R (R (zp true [41,59] [16] 1 0 (by decide)) u42 42) u124 124),Z883,Z883⟩,⟨Z1621,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1621,Z1621⟩,⟨Z2522,(zp false [3,27,51] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3496,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 3 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1107 22),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1944,(zp true [31,38,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(zp true [11,38] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1306,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u42 42) u102 102),Z1306,Z1306⟩,⟨Z2206,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2206,Z2206⟩,⟨Z2892,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(R (zp true [14,41,55] [] 0 0 (by decide)) u42 42),Z1477,Z1477⟩,⟨Z2329,(zp false [51,54] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3262,(zp false [17,23,53] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [26,31,55] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.1.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3581,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z178,(zb 61 4 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z178⟩,⟨(R u87 Z1182 87),(zp true [11,14,19] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z2020,Z2020⟩,⟨(R u87 Z2822 87),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1360,(zp true [11,55,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u80 80),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,62] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp true [19,26,62] [] 0 0 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R Z2456 u64 64),(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3327,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1001,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨Z1754,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u42 42) u124 124),Z1754,Z1754⟩,⟨Z2636,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2636,Z2636⟩,⟨Z3641,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
