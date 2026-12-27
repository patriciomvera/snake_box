import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s15059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062965521945559082) (lf 57349) (lf 57349)) (lf 15906218125) (lf 8389369885) (lf 13087522846)) (node (node (lf 13624254603) (lf 1044923084413141012) (lf 13624254603) (lf 13624254603)) (lf 106115691405471) (lf 1908841) (lf 1008893188150919198)) (node (node (lf 7748434236364146507923) (lf 8707628904894762926116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 114912724082829) (lf 16980599019) (lf 94568603549726)) (node (lf 1008894837821472912) (lf 134704470204565) (lf 3195205) (lf 1135030263614505056))) (node (node (node (lf 872488965) (lf 6272559594774731063308) (lf 872488965) (lf 872488965)) (lf 106114751733905) (lf 1843297) (lf 927851487487967304)) (node (node (lf 112711552868493) (lf 747687708834709540) (lf 112711552868493) (lf 112711552868493)) (lf 565315) (lf 68726792233005) (lf 12483493946)) (node (node (lf 12282224791) (lf 9003074050948594499626) (lf 12282224791) (lf 12282224791)) (lf 100949364644900102929465414) (lf 2072813) (lf 9298167906335885885470)) (node (lf 1026915284114751620) (lf 1777815) (lf 3490133) (lf 954875284074168396))) (node (node (node (lf 1006706695) (lf 1098966279404814348) (lf 1006706695) (lf 1006706695)) (lf 303125) (lf 1892515) (lf 774698303697944592)) (node (node (lf 113810124972175) (lf 801734202898137130) (lf 113810124972175) (lf 113810124972175)) (lf 5302198343) (lf 16443662515) (lf 774706000279355420)) (node (lf 10671579275) (lf 44535523156041) (lf 17114833089) (lf 17047027838)) (node (lf 128104447385737) (lf 729161) (lf 3482023) (lf 138552290541646))) (node (node (node (lf 92918464454791) (lf 8781442889593360089100) (lf 92918464454791) (lf 92918464454791)) (lf 16845856939) (lf 16443613413) (lf 12886081552)) (node (node (lf 97316511015053) (lf 1044932980823097394) (lf 97316511015053) (lf 97316511015053)) (lf 8560262142083443769480) (lf 138554908639444) (lf 12482723868)) (node (lf 105014032031887) (lf 123709085573265) (lf 3440925) (lf 123156845821996)) (node (lf 24741897609229) (lf 1810643) (lf 107214598701072) (lf 950356288330924052)))) (node (node (node (node (lf 1335429) (lf 720652915320127496) (lf 1335429) (lf 1335429)) (lf 4228259855) (lf 14832804045) (lf 116561320263764)) (node (node (lf 11476885643) (lf 6493992585651732906004) (lf 11476885643) (lf 11476885643)) (lf 140200686117023) (lf 128108541542600) (lf 123156577845344)) (node (node (lf 117108257235077) (lf 8707655926492527198244) (lf 117108257235077) (lf 117108257235077)) (lf 130306960662733) (lf 16846315707) (lf 12215107614)) (node (lf 319523) (lf 9002984002601856041108) (lf 3424585) (lf 1144052856032051324))) (node (node (node (lf 4630814725) (lf 9002677717688710758412) (lf 4630814725) (lf 4630814725)) (lf 105564995944592) (lf 1585320401457315920) (lf 13826023502)) (node (node (lf 918828891648401546) (lf 855774099891798052) (lf 918828891648401546) (lf 918828891648401546)) (lf 1613893) (lf 1135037413930598604) (lf 138551351246972)) (node (node (lf 88520954912905) (lf 9002866888664269963312) (lf 88520954912905) (lf 88520954912905)) (lf 100949364644899552838074382) (lf 2089087) (lf 11544100908)) (node (lf 819747502366670982) (lf 1827015) (lf 3318163) (lf 15033958496))) (node (node (node (lf 13355786375) (lf 7010501415318493364236) (lf 13355786375) (lf 13355786375)) (lf 1107989974220161190) (lf 1990851) (lf 6862963493724590800912)) (node (node (lf 927828394321764490) (lf 1044928582776586282) (lf 927828394321764490) (lf 927828394321764490)) (lf 13893165191) (lf 2007157) (lf 102265856147484)) (node (lf 837756402512576650) (lf 44535523123217) (lf 17047716032) (lf 8264979109117012951084)) (node (lf 1044931881915957384) (lf 15101272265) (lf 3219847) (lf 138552693194836))) (node (node (node (lf 92919001325701) (lf 8781713105571002810380) (lf 92919001325701) (lf 92919001325701)) (lf 16980074669) (lf 16443547813) (lf 116557896908816)) (node (node (lf 114909770817679) (lf 1062953976402378814) (lf 114909770817679) (lf 114909770817679)) (lf 13893214411) (lf 16577880247) (lf 954875276826345500)) (node (lf 8191210140627843072142) (lf 123709085524113) (lf 3359007) (lf 9372080991117006307372)) (node (lf 59926672416805) (lf 1728715) (lf 13087719576) (lf 122606956314666)))) (node (node (node (node (lf 1335431) (lf 765699906710355976) (lf 1335431) (lf 1335431)) (lf 4228210703) (lf 794719) (lf 138551552819324)) (node (node (lf 24740957921293) (lf 6567806583544469602324) (lf 24740957921293) (lf 24740957921293)) (lf 140200551833759) (lf 16846266603) (lf 837764098891923500)) (node (node (lf 116558434312324) (lf 9003074047650059616292) (lf 116558434312324) (lf 116558434312324)) (lf 130306960629901) (lf 1711436586065756252) (lf 9371783745845017919518)) (node (lf 1466531) (lf 729111) (lf 3359055) (lf 116560715481146))) (node (node (node (lf 13221568645) (lf 792721504743063564) (lf 13221568645) (lf 13221568645)) (lf 133603213631667) (lf 1892581) (lf 15033983072)) (node (node (lf 2080514063) (lf 1062939682751217700) (lf 2080514063) (lf 2080514063)) (lf 112713432342661) (lf 1135037413527748780) (lf 14228324436)) (node (node (lf 972865490711134356) (lf 9003083069142965534782) (lf 972865490711134356) (lf 972865490711134356)) (lf 131405532717255) (lf 14093884494345342271550) (lf 1135009371954053178)) (node (lf 97318121824421) (lf 2023575) (lf 3473761) (lf 113263120072776))) (node (node (node (lf 13356032135) (lf 6567806579146423091212) (lf 13356032135) (lf 13356032135)) (lf 11585104751532957843482) (lf 7047258181) (lf 94567664025616)) (node (node (lf 9346855575561) (lf 801737501433020464) (lf 9346855575561) (lf 9346855575561)) (lf 57729259970569) (lf 8389566549) (lf 1376284)) (node (lf 1279072873654468620) (lf 53331750395921) (lf 3178761) (lf 7527172396562072010796)) (node (lf 1053944578930204834) (lf 1007709) (lf 3441021) (lf 139654889193596))) (node (node (node (lf 110512261243017) (lf 792721504877281294) (lf 110512261243017) (lf 110512261243017)) (lf 16912957612) (lf 7047274535) (lf 139647641436176)) (node (node (lf 114910844559501) (lf 1098986071956291652) (lf 114910844559501) (lf 114910844559501)) (lf 8634004080183119200394) (lf 1144050111280365750) (lf 15033171996)) (node (lf 123705863954585) (lf 1745107) (lf 3522847) (lf 1573046)) (node (lf 130303739125925) (lf 6510321749) (lf 1597592) (lf 950352990869733412)))) (node (node (node (node (lf 1335443) (lf 1062937482117349384) (lf 1335443) (lf 1335443)) (lf 3288702993) (lf 1843423) (lf 123158390112352)) (node (node (lf 95117487743115) (lf 8707655917696434176020) (lf 95117487743115) (lf 95117487743115)) (lf 12953575601) (lf 16040943819) (lf 1144008873553674284)) (node (node (lf 10268893319) (lf 9002803834970951778346) (lf 10268893319) (lf 10268893319)) (lf 8707854109071898132620) (lf 16980599029) (lf 109961766567966)) (node (lf 774711505958748292) (lf 1777875) (lf 3244369) (lf 138550948364346))) (node (node (node (lf 11074183301) (lf 936836692819181580) (lf 11074183301) (lf 11074183301)) (lf 417829) (lf 1876131) (lf 774702708455473168)) (node (node (lf 87420906365067) (lf 792724804620124198) (lf 87420906365067) (lf 87420906365067)) (lf 7822338331541218279556) (lf 139654017663206) (lf 16912679036)) (node (lf 2080612379) (lf 8191291231262545068174) (lf 17114718399) (lf 13423149128)) (node (lf 128104984289447) (lf 5973385289) (lf 3211625) (lf 123158993305676))) (node (node (node (lf 1188989884648439812) (lf 9002776796880513089548) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 16845889723) (lf 15906709733) (lf 8264979093723850162192)) (node (node (lf 26939175837705) (lf 1044931881311469616) (lf 26939175837705) (lf 26939175837705)) (lf 8560262142083443769540) (lf 138554908754148) (lf 11543085084)) (node (lf 10551960965571011592206) (lf 123709085573325) (lf 3408145) (lf 112161729380396)) (node (lf 1417261) (lf 614427) (lf 3383707) (lf 950356287794053132))) (node (node (node (lf 7379454317793297612932) (lf 765699907515662356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8523341883) (lf 16040911047) (lf 1245212)) (node (node (lf 7674638256168252833928) (lf 1099009161700474990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100344237589254090412032012) (lf 8389615675) (lf 11275583518)) (node (lf 106113677861009) (lf 64327135043605) (lf 3391803) (lf 13825917006)) (node (lf 11879686309) (lf 8389369941) (lf 1335324) (lf 950356289807319082))))) (node (node (node (node (node (lf 1106053) (lf 1098994318964588586) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 15101305045) (lf 123156577935456)) (node (node (lf 10403045515) (lf 1062937482922655764) (lf 10403045515) (lf 10403045515)) (lf 140200686117051) (lf 1621353597059760200) (lf 10604445726)) (node (node (lf 1220629) (lf 9002776810074652622884) (lf 1220629) (lf 1220629)) (lf 112713566560397) (lf 16980598971) (lf 9297933719155262193694)) (node (lf 1008911880453079184) (lf 9003002018649834406084) (lf 3227973) (lf 1144037462869262432))) (node (node (node (lf 1409359877) (lf 6493920523659648335884) (lf 1409359877) (lf 1409359877)) (lf 864788446778294416) (lf 12986944728738600517712) (lf 13423370312)) (node (node (lf 774698310208405636) (lf 765702107344224292) (lf 774698310208405636) (lf 774698310208405636)) (lf 1614019) (lf 13429788191944845590604) (lf 1135009370880311354)) (node (node (lf 12282159239) (lf 9003083058147849257002) (lf 12282159239) (lf 12282159239)) (lf 100948774286038799349235726) (lf 2072797) (lf 138549069316126)) (node (lf 1324114368157466630) (lf 1728711) (lf 3539285) (lf 13691781196))) (node (node (node (lf 2617319431) (lf 6272631652368769122316) (lf 2617319431) (lf 2617319431)) (lf 958501) (lf 1990891) (lf 9663905808)) (node (node (lf 113810124955787) (lf 855777398426681386) (lf 113810124955787) (lf 113810124955787)) (lf 13893181639) (lf 16577880243) (lf 1008893184392282140)) (node (lf 12550660251) (lf 53331750412365) (lf 17114603713) (lf 918834391085056044)) (node (lf 128104984289417) (lf 15101272277) (lf 3252619) (lf 139651802185806))) (node (node (node (lf 92919001325703) (lf 9002803818478277361676) (lf 92919001325703) (lf 92919001325703)) (lf 9224227823600260169882) (lf 15906676933) (lf 109960827043856)) (node (node (lf 114908697059469) (lf 1062947379332612146) (lf 114908697059469) (lf 114908697059469)) (lf 8560262142083443753096) (lf 2023543) (lf 112163071557660)) (node (lf 8191075032088930599054) (lf 123709085556937) (lf 3473693) (lf 9371954890327439704108)) (node (lf 59926403964965) (lf 1810635) (lf 13087408144) (lf 116009483894820)))) (node (node (node (node (lf 1597573) (lf 720654014831771656) (lf 1597573) (lf 1597573)) (lf 7449600049) (lf 16980353237) (lf 123158390030432)) (node (node (lf 13624500363) (lf 6567779561946705330196) (lf 13624500363) (lf 13624500363)) (lf 105015911309471) (lf 128108541542568) (lf 1376408)) (node (node (lf 83572884127876) (lf 9002803831672416895012) (lf 83572884127876) (lf 83572884127876)) (lf 121510062301325) (lf 16846250171) (lf 8264979101420431556638)) (node (lf 1351843) (lf 9003002017000365523092) (lf 3391821) (lf 12886425658))) (node (node (node (lf 9463472261) (lf 738678309214519308) (lf 9463472261) (lf 9463472261)) (lf 864788446778294416) (lf 15101305041) (lf 14228414548)) (node (node (lf 918828891447050372) (lf 882795697656070180) (lf 918828891447050372) (lf 918828891447050372)) (lf 46734412161093) (lf 1135037413930598572) (lf 13423018056)) (node (node (lf 119307817394313) (lf 9003074054247129382960) (lf 119307817394313) (lf 119307817394313)) (lf 114912858300559) (lf 14093884496544902529118) (lf 123157517500512)) (node (lf 1035927981128999074) (lf 2023647) (lf 3375457) (lf 16913006716))) (node (node (node (lf 11208351879) (lf 8707601870102859120652) (lf 11208351879) (lf 11208351879)) (lf 1107989974220161174) (lf 1990819) (lf 7379472327789397770256)) (node (node (lf 927828394321764486) (lf 1062942981286101034) (lf 927828394321764486) (lf 927828394321764486)) (lf 8486430125394151096454) (lf 8389566549) (lf 109962437656604)) (node (lf 1279038238836817932) (lf 53331750412305) (lf 139654889996480) (lf 102266124582956)) (node (lf 1044931881915941000) (lf 15101272217) (lf 3375485) (lf 139652204838996))) (node (node (node (lf 92919001391241) (lf 738678309348737038) (lf 92919001391241) (lf 92919001391241)) (lf 16980123821) (lf 15369543845) (lf 123154966773776)) (node (node (lf 114910844559503) (lf 1098982773421408318) (lf 114910844559503) (lf 114910844559503)) (lf 15772262603) (lf 17114783975) (lf 13690830876)) (node (lf 8191210140077751713934) (lf 1008921229322190992) (lf 3408159) (lf 1008908583326974010)) (node (lf 59926672416781) (lf 1663131) (lf 13087801496) (lf 122607358967856)))) (node (node (node (node (lf 1597575) (lf 792721504474628104) (lf 1597575) (lf 1597575)) (lf 7449600043) (lf 778319) (lf 13087752250)) (node (node (lf 42333143965709) (lf 8707628896098669903892) (lf 42333143965709) (lf 42333143965709)) (lf 1144019871287689374) (lf 15906726091) (lf 918828892184739884)) (node (node (lf 1237015) (lf 6567833617236861780010) (lf 1237015) (lf 1237015)) (lf 8707854109071898132676) (lf 1711436586065690716) (lf 954868684722700318)) (node (lf 1351717) (lf 581655) (lf 3440975) (lf 9298113878533520130106))) (node (node (node (lf 10000375941) (lf 801728703997820940) (lf 10000375941) (lf 10000375941)) (lf 133602945163411) (lf 1925349) (lf 16913031292)) (node (node (lf 43432789811215) (lf 1071946882005975076) (lf 43432789811215) (lf 43432789811215)) (lf 117111478853765) (lf 1957999) (lf 15033630816)) (node (lf 972861642219094152) (lf 113813078204559) (lf 115457101795695841518534718) (lf 1573032)) (node (lf 92919941079177) (lf 9076798002143725928598) (lf 3490145) (lf 138551887888456))) (node (node (node (lf 7305658333200028598407) (lf 7010528436916257636364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819325107) (lf 7315693637) (lf 9371720687753653223440)) (node (node (lf 26939175854093) (lf 855780696961564720) (lf 26939175854093) (lf 26939175854093)) (lf 99135164195684672269221896) (lf 139104664576213) (lf 138549740404764)) (node (lf 10478164980977407000588) (lf 53331750363153) (lf 3293449) (lf 8265042159511796252716)) (node (lf 1053936882281627786) (lf 761883) (lf 3506557) (lf 950352988990685192))) (node (node (node (lf 6198790635083801870468) (lf 1071944681774759950) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16913006764) (lf 16040927463) (lf 9372080975723843518480)) (node (node (lf 6493974569610265067656) (lf 1062977066146562152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1679437) (lf 958569) (lf 1144037459110920220)) (node (lf 106113677910161) (lf 1728707) (lf 3326245) (lf 138551351492732)) (node (lf 11611234445) (lf 6510321741) (lf 138551552573564) (lf 950367284521107492)))) (node (node (node (node (lf 1597587) (lf 1098966279136378888) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 1827023) (lf 1573027)) (node (node (lf 112709673787531) (lf 9002803822876323872788) (lf 112709673787531) (lf 112709673787531)) (lf 1581233) (lf 16040943787) (lf 12886392984)) (node (node (lf 12282175639) (lf 8707664936990316838954) (lf 12282175639) (lf 12282175639)) (lf 8707854107422429315212) (lf 16980549869) (lf 112160789856286)) (node (lf 1026915284316102818) (lf 1827033) (lf 3375445) (lf 139650460008506))) (node (node (node (lf 13221666949) (lf 1044923083876270092) (lf 13221666949) (lf 13221666949)) (lf 417813) (lf 1925351) (lf 1008889889079164944)) (node (node (lf 113809185431691) (lf 1062940782262845478) (lf 113809185431691) (lf 113809185431691)) (lf 8412634141899923931268) (lf 131407344877774) (lf 17046896766)) (node (lf 3959660571) (lf 8781650092566125297806) (lf 140204578824383) (lf 13825802318)) (node (lf 128104447402121) (lf 729173) (lf 3309929) (lf 138552156323916))) (node (node (node (lf 1188989885118226438) (lf 6567833600744187363340) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 12550824107) (lf 16443580645) (lf 102264245534736)) (node (node (lf 10035389073414974177288) (lf 1062946279820984368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 7969930299079227113608) (lf 138554908754132) (lf 1144008871808172060)) (node (lf 10551960982613777399830) (lf 114912858316945) (lf 3457297) (lf 9371864818334892130348)) (node (lf 26941055131685) (lf 1007643) (lf 3408255) (lf 1062965519932293132))) (node (node (node (lf 9597722763) (lf 792721505279934484) (lf 9597722763) (lf 9597722763)) (lf 69823216705567) (lf 16040911015) (lf 138548666662940)) (node (node (lf 10403094675) (lf 6494019616045590200356) (lf 10403094675) (lf 10403094675)) (lf 100344827939109294114947084) (lf 8523833403) (lf 6862963501421172195358)) (node (lf 123705863905425) (lf 102762974726248130400632900) (lf 3506491) (lf 14228570196)) (node (lf 11611185293) (lf 6241820701) (lf 1597468) (lf 950357389318963242))))) (node (node (node (node (node (lf 1138821) (lf 950367285326413872) (lf 1138821) (lf 1138821)) (lf 4228259883) (lf 15101305037) (lf 109964250497096)) (node (node (lf 11476787339) (lf 1098966279941685268) (lf 11476787339) (lf 11476787339)) (lf 106115691372703) (lf 128108608430249) (lf 112161461567564)) (node (node (lf 5704491029) (lf 6567833613938326896676) (lf 5704491029) (lf 5704491029)) (lf 130305886871693) (lf 17114816755) (lf 9371720695450234617886)) (node (lf 1008911880453030032) (lf 8117540287063797563540) (lf 3293509) (lf 16912924796))) (node (node (node (lf 2483101701) (lf 6567707499954620760076) (lf 2483101701) (lf 2483101701)) (lf 105564995944616) (lf 1585320401457348696) (lf 927853686511222860)) (node (node (lf 918813498284261508) (lf 792723705108496420) (lf 918813498284261508) (lf 918813498284261508)) (lf 1630403) (lf 139104127639757) (lf 1144016570135068730)) (node (node (lf 84122774184073) (lf 8707664940288851722288) (lf 84122774184073) (lf 84122774184073)) (lf 100949364644900102929465358) (lf 16980549869) (lf 139648580960286)) (node (lf 100616656707719) (lf 2023635) (lf 3424599) (lf 13825998926))) (node (node (node (lf 9597689991) (lf 6493992581253686394892) (lf 9597689991) (lf 9597689991)) (lf 958485) (lf 1925315) (lf 864777999537651728)) (node (node (lf 711647915559436422) (lf 882798996190953514) (lf 711647915559436422) (lf 711647915559436422)) (lf 13490512007) (lf 16846315699) (lf 10603446300)) (node (lf 12550627475) (lf 44535523155985) (lf 16980385985) (lf 1008906383632629804)) (node (lf 792726454291169416) (lf 14564368585) (lf 3449251) (lf 123159530176596))) (node (node (node (lf 110511187370119) (lf 8707664920497642422284) (lf 110511187370119) (lf 110511187370119)) (lf 12953542829) (lf 15906676901) (lf 112159850332176)) (node (node (lf 88520417992841) (lf 1098976176351641650) (lf 88520417992841) (lf 88520417992841)) (lf 1663051) (lf 1040503) (lf 1572892)) (node (lf 8191210140627843104918) (lf 114912724066449) (lf 3490077) (lf 138550008840236)) (node (lf 59926403964941) (lf 2056413) (lf 1144021517400522768) (lf 122606553661476)))) (node (node (node (node (lf 1138823) (lf 738678308946083848) (lf 1138823) (lf 1138823)) (lf 4228210727) (lf 16980353229) (lf 1491107)) (node (node (lf 7453250302387237781643) (lf 9002749779680795328532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 140200551866551) (lf 7315742763) (lf 138549740634236)) (node (node (lf 116558434312338) (lf 8707664933691781955620) (lf 116558434312338) (lf 116558434312338)) (lf 130306155323533) (lf 2072701) (lf 102265185058846)) (node (lf 1368227) (lf 729159) (lf 3457357) (lf 8265060181606887161914))) (node (node (node (lf 10000343173) (lf 747685508469276684) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 15101304993) (lf 14228676692)) (node (node (lf 918828891648401540) (lf 936838893184614436) (lf 918828891648401540) (lf 918828891648401540)) (lf 97926681079912863791333380) (lf 1135037413930401964) (lf 13691453516)) (node (node (lf 720660063086346376) (lf 9003083061446384140336) (lf 720660063086346376) (lf 720660063086346376)) (lf 131405666967751) (lf 14093884496544902398014) (lf 1491112)) (node (lf 1035920284480454790) (lf 2023623) (lf 3408225) (lf 17047224446))) (node (node (node (lf 13355835527) (lf 9002749775282748817420) (lf 13355835527) (lf 13355835527)) (lf 1107989974220062870) (lf 8929278100447367282850) (lf 7527046280379342618640)) (node (node (lf 927828394254614662) (lf 1071950180540858410) (lf 927828394254614662) (lf 927828394254614662)) (lf 57729796874309) (lf 1024117) (lf 112161460944924)) (node (lf 10478164980977407000588) (lf 53331750395977) (lf 17047486656) (lf 9371783753541599313964)) (node (lf 3959791659) (lf 14564270233) (lf 3391869) (lf 138553498501216))) (node (node (node (lf 110511187435657) (lf 747685508603494414) (lf 110511187435657) (lf 110511187435657)) (lf 12886425772) (lf 9003074085041038983332) (lf 9298167898639304491024)) (node (node (lf 97316510998665) (lf 1044942876427747396) (lf 97316510998665) (lf 97316510998665)) (lf 13758980235) (lf 17114783927) (lf 13825064988)) (node (lf 88521357598865) (lf 1008921229187940496) (lf 3473695) (lf 12483739706)) (node (lf 59926403915789) (lf 2056347) (lf 112163273506892) (lf 107762877620292)))) (node (node (node (node (lf 1204363) (lf 936836692550746120) (lf 1204363) (lf 1204363)) (lf 4228177935) (lf 1040479) (lf 112163273834572)) (node (node (lf 42334217707533) (lf 9002776801278559600660) (lf 42334217707533) (lf 42334217707533)) (lf 12953575601) (lf 15906726059) (lf 1008900884732313644)) (node (node (lf 10268893331) (lf 7010555475006696325162) (lf 10268893331) (lf 10268893331)) (lf 8117504253868195217548) (lf 1711436585663037532) (lf 12886196254)) (node (lf 10773348923200854310916) (lf 974871) (lf 3457359) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 855771899526365196) (lf 11074117765) (lf 11074117765)) (lf 1089971177395601554) (lf 1990885) (lf 17047249022)) (node (node (lf 5301739535) (lf 1098968479770247204) (lf 5301739535) (lf 5301739535)) (lf 125908377247941) (lf 8523735119) (lf 1135030261601239136)) (node (lf 972865490711134344) (lf 131405532684431) (lf 17114816759) (lf 138551351378044)) (node (lf 128104447402149) (lf 1777753) (lf 3514795) (lf 113263388508236))) (node (node (node (lf 1122313) (lf 8707628891700623392780) (lf 1122313) (lf 1122313)) (lf 12819325099) (lf 7315693605) (lf 12214992912)) (node (node (lf 26939175854089) (lf 882802294725836848) (lf 26939175854089) (lf 26939175854089)) (lf 110514274869385) (lf 139104664461525) (lf 139649252048924)) (node (lf 1279072873654419468) (lf 12396644407632502292552) (lf 3326217) (lf 109962706092076)) (node (lf 8633913990596238000266) (lf 1007699) (lf 3539325) (lf 87970326142988))) (node (node (node (lf 7379382255801213173892) (lf 1098966279539032078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1564735) (lf 15638257863) (lf 94568200896540)) (node (node (lf 7674566190327676371080) (lf 1099005863165591656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 59928820162629) (lf 2056315) (lf 16912449564)) (node (lf 123705863954577) (lf 1990867) (lf 3162407) (lf 13423263816)) (node (lf 15906218155) (lf 8389402717) (lf 11275624476) (lf 1098994318561935396)))) (node (node (node (node (lf 7158066364012550996100) (lf 720654015100207116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97318390276241) (lf 2089183) (lf 1597632)) (node (node (lf 95117487743109) (lf 8707664924895688933396) (lf 95117487743109) (lf 95117487743109)) (lf 1581217) (lf 15772246187) (lf 1491096)) (node (node (lf 10671546515) (lf 9002812842170206535722) (lf 10671546515) (lf 10671546515)) (lf 8707854109071898083468) (lf 2072821) (lf 113260301500446)) (node (lf 8412490009117514285188) (lf 1777863) (lf 3391829) (lf 9372080998813587701818))) (node (node (node (lf 13221798021) (lf 1062937482385784844) (lf 13221798021) (lf 13221798021)) (lf 958515) (lf 1990887) (lf 10201726992)) (node (node (lf 87420906365063) (lf 1098969579281874982) (lf 87420906365063) (lf 87420906365063)) (lf 8412670170696942895236) (lf 139654017663182) (lf 1144052854018785404)) (node (lf 3959676955) (lf 8781650092016033906830) (lf 9408965512754617893054) (lf 1135030262674980960)) (node (lf 97318121808009) (lf 6510288969) (lf 3342697) (lf 139651667968076))) (node (node (node (lf 1188989885118226436) (lf 7010555458514021908492) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12550824091) (lf 15638241477) (lf 9297996761853464100880)) (node (node (lf 10035389090457605750796) (lf 1098975076840013872) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8560226109437932765320) (lf 134706416615636) (lf 102266795671580)) (node (lf 10551960982613777399822) (lf 123709085573321) (lf 3375389) (lf 113261241024556)) (node (lf 26941055131661) (lf 104576584825608356753915930) (lf 3473791) (lf 950349691261059092))) (node (node (node (lf 10403029131) (lf 801728704534691860) (lf 10403029131) (lf 10403029131)) (lf 8523341855) (lf 16577781927) (lf 774706007527227422)) (node (node (lf 12013707411) (lf 6567806592340562624548) (lf 12013707411) (lf 12013707411)) (lf 100344827939107644646129676) (lf 17114833147) (lf 7527046288075924013086)) (node (lf 123708011454617) (lf 102762974726248130400632852) (lf 3350935) (lf 1135023666544738388)) (node (lf 15906218149) (lf 8389369933) (lf 92369916772382) (lf 950367284923760682))))) (node (node (node (node (node (lf 1204357) (lf 1098994319367241776) (lf 1204357) (lf 1204357)) (lf 7449485355) (lf 16980386013) (lf 112163273752652)) (node (node (lf 13624270987) (lf 6272631656766815633428) (lf 13624270987) (lf 13624270987)) (lf 140200686117047) (lf 128108474212521) (lf 116559508078676)) (node (node (lf 117108257235091) (lf 7010555471708161441828) (lf 117108257235091) (lf 117108257235091)) (lf 114912724033677) (lf 17114816699) (lf 837769596852715550)) (node (lf 303139) (lf 9003002018649834406036) (lf 3342661) (lf 17047142526))) (node (node (node (lf 4630585349) (lf 8707529812508821061644) (lf 4630585349) (lf 4630585349)) (lf 97318323159184) (lf 1585320401457348688) (lf 13691805772)) (node (node (lf 7527046280383705464964) (lf 801730904363253796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1663171) (lf 139104127590605) (lf 1573016)) (node (node (lf 88520954929289) (lf 9002812845468741419056) (lf 88520954929289) (lf 88520954929289)) (lf 100949364644900102929432590) (lf 16980549853) (lf 9372080983420424912926)) (node (lf 127005875314855) (lf 1728663) (lf 3359067) (lf 14228652116))) (node (node (node (lf 11208302727) (lf 6567779557548658819084) (lf 11208302727) (lf 11208302727)) (lf 855784546461073558) (lf 1925283) (lf 86871082516496)) (node (node (lf 927820697673220230) (lf 936842191719497770) (lf 927820697673220230) (lf 927820697673220230)) (lf 15503843527) (lf 9224480056519836713138) (lf 12215189532)) (node (lf 12550627467) (lf 53331750412361) (lf 17047716064) (lf 12215222316)) (node (lf 1044931881915957412) (lf 14564368537) (lf 3187075) (lf 9298167936022699835476))) (node (node (node (lf 84122371432581) (lf 8781587004781436207116) (lf 84122371432581) (lf 84122371432581)) (lf 16980123835) (lf 16443547845) (lf 113259361976336)) (node (node (lf 114908697059465) (lf 1044939577892864062) (lf 114908697059465) (lf 114908697059465)) (lf 5302231115) (lf 17114783987) (lf 13422362652)) (node (lf 8191210140627843104910) (lf 123709085556881) (lf 3522845) (lf 139649520484396)) (node (lf 26941055082509) (lf 1810587) (lf 13087473692) (lf 116009886548010)))) (node (node (node (node (lf 1204359) (lf 747685508200841224) (lf 1204359) (lf 1204359)) (lf 2886000655) (lf 1135030266232471756) (lf 1597622)) (node (node (lf 1155085) (lf 6494019607249497178132) (lf 1155085) (lf 1155085)) (lf 140200551866527) (lf 16040960235) (lf 100067102097452)) (node (node (lf 116558232961156) (lf 9002812838871671652388) (lf 116558232961156) (lf 116558232961156)) (lf 130305886822541) (lf 1711436586065756268) (lf 9297996769550045495326)) (node (lf 1400995) (lf 974937) (lf 3490125) (lf 112162668904506))) (node (node (node (lf 11074084997) (lf 765699906978791436) (lf 11074084997) (lf 11074084997)) (lf 102816619585683) (lf 8302034753247350751392) (lf 1135023667417153620)) (node (node (lf 1171471) (lf 1044925284241702948) (lf 1171471) (lf 1171471)) (lf 117111747322053) (lf 9298226494919463764140) (lf 13825671246)) (node (node (lf 7969714099905612644488) (lf 8707746012778725933118) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 131405666967695) (lf 14093884496544365527102) (lf 1008908582387449914)) (node (lf 1035927981061849222) (lf 1630359) (lf 3440993) (lf 112163608428616))) (node (node (node (lf 11208417415) (lf 6494019602851450667020) (lf 11208417415) (lf 11208417415)) (lf 11585104751532957909018) (lf 7315726437) (lf 8264916043329066860560)) (node (node (lf 1187857) (lf 1098971778305130538) (lf 1187857) (lf 1187857)) (lf 44535120437257) (lf 958549) (lf 123156577386524)) (node (lf 1279072873654468628) (lf 44535388905489) (lf 16913268928) (lf 12886310956)) (node (lf 837764100167843978) (lf 761931) (lf 3416479) (lf 139653010145376))) (node (node (node (lf 110512261177481) (lf 765699907113009166) (lf 110512261177481) (lf 110512261177481)) (lf 16913006778) (lf 7449944167) (lf 138548129792016)) (node (node (lf 114908697043081) (lf 1062957274937262148) (lf 114908697043081) (lf 114908697043081)) (lf 13893197963) (lf 16577781943) (lf 14227767324)) (node (lf 106113677910169) (lf 696403) (lf 3490079) (lf 109964049170504)) (node (lf 11611234469) (lf 9224371956932425629850) (lf 116561320018004) (lf 129756533358700)))) (node (node (node (node (lf 1597579) (lf 1044923083607834632) (lf 1597579) (lf 1597579)) (lf 7449403407) (lf 778271) (lf 116561320345684)) (node (node (lf 42334217805837) (lf 6567833605142233874452) (lf 42334217805837) (lf 42334217805837)) (lf 1581247) (lf 16846282987) (lf 11543969836)) (node (node (lf 10671562903) (lf 8707655929791062081578) (lf 10671562903) (lf 10671562903)) (lf 8707800064226900869260) (lf 2072827) (lf 1135012669817847838)) (node (lf 95119098552453) (lf 103367511432038938879508502) (lf 3539279) (lf 9298167921729048674362))) (node (node (node (lf 13221601413) (lf 882793497290637324) (lf 13221601413) (lf 13221601413)) (lf 1089973376418857106) (lf 1876163) (lf 92369178460176)) (node (node (lf 5301854223) (lf 765703206855852070) (lf 5301854223) (lf 5301854223)) (lf 117111747289221) (lf 1144045712696983758) (lf 1144037460855996512)) (node (lf 972865490711117960) (lf 8781650092566125297862) (lf 17114816703) (lf 918844286421270600)) (node (lf 97318121824393) (lf 6510288981) (lf 3178857) (lf 116561923440716))) (node (node (node (lf 9740205138888510980100) (lf 8781415867995595816972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819325083) (lf 6778560549) (lf 1135007171320184848)) (node (node (lf 44531361898505) (lf 936845490254381104) (lf 44531361898505) (lf 44531361898505)) (lf 114912455614601) (lf 1135041812513980628) (lf 837764092583575580)) (node (lf 1302559) (lf 114912858317001) (lf 3375377) (lf 8265060173910305767468)) (node (lf 1053944578863022218) (lf 1007691) (lf 3359103) (lf 950352989259120652))) (node (node (node (lf 7379454313395251101828) (lf 738678309751390228) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228341791) (lf 15638257831) (lf 116558433779740)) (node (node (lf 7674638256168252850316) (lf 1099008062188847212) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 59928551661581) (lf 8523849851) (lf 17046683676)) (node (lf 123708011454623) (lf 1728659) (lf 3359035) (lf 13691699276)) (node (lf 130303739125901) (lf 6510321693) (lf 13087801372) (lf 950352991003951142)))) (node (node (node (node (lf 1089541) (lf 6051198665889813790732) (lf 1089541) (lf 1089541)) (lf 106114751766673) (lf 1826975) (lf 918844288233209928)) (node (node (lf 112709673787525) (lf 9002812830075578630164) (lf 112709673787525) (lf 112709673787525)) (lf 12953460897) (lf 1941613) (lf 1008908581313708090)) (node (node (lf 12282159251) (lf 9002866885365735079978) (lf 12282159251) (lf 12282159251)) (lf 1695823) (lf 16980484317) (lf 116558836432926)) (node (lf 1026913085091496068) (lf 2023641) (lf 3424597) (lf 13423345736))) (node (node (node (lf 7231862348606289805445) (lf 1071944681640542220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7852154901) (lf 1892547) (lf 1134990678645768208)) (node (node (lf 113809185431687) (lf 792727003643379754) (lf 113809185431687) (lf 113809185431687)) (lf 8412670172895966150788) (lf 139654017630414) (lf 92369580179484)) (node (lf 10671579283) (lf 1712209) (lf 17114833121) (lf 16912810108)) (node (lf 128104984289445) (lf 794713) (lf 3309933) (lf 116562057658446))) (node (node (node (lf 84122371432583) (lf 8707655913298387664908) (lf 84122371432583) (lf 84122371432583)) (lf 12550758555) (lf 15638241445) (lf 918839886764146704)) (node (node (lf 79724190736521) (lf 855781796473192498) (lf 79724190736521) (lf 79724190736521)) (lf 8560262138234951729288) (lf 1135041812513980628) (lf 1490972)) (node (lf 10551960982613777367054) (lf 114912858284177) (lf 3391773) (lf 116559775957036)) (node (lf 59926672416811) (lf 1827037) (lf 3506559) (lf 950352989795991572))) (node (node (node (lf 11476770955) (lf 855771900063236116) (lf 11476770955) (lf 11476770955)) (lf 106115691405495) (lf 15503777959) (lf 837756402310529054)) (node (node (lf 12013756563) (lf 7010528450110397169700) (lf 12013756563) (lf 12013756563)) (lf 130306155323595) (lf 16980599027) (lf 8264916051025648255006)) (node (lf 123708011454609) (lf 134705007206549) (lf 3547567) (lf 15033876576)) (node (lf 130303739076749) (lf 6241755165) (lf 107214598815774) (lf 1044951123436044330))))))
set_option maxRecDepth 524288 in
private def p15059 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17042ad41a38b8a068a2c3c5cf0b150e5e2ec83968aef17642bb457d8afa16f22a9c57d0b0d0f762d48552872f169c1ee41a38b4a0e5a0c4c1890345258e22d896282b7105c0ad44238822108a4fac015046d0e0e1e28409070514c620a8530935b10644d6498b883e262a4c6c41f1319171e0c685c688ff063c23f495b8322256a285c47b0a15075e0c781d68343062c0d0419f8316067a15ec2a30579131e1ba84c6927f063c49f410186ee04020cdc18b033506760c5819c8333062c0cc41af831a06ba0e7c18f039d10be20c842e835b06340d641ab831a06aa0d4c18d03510e2e1b8838a870b0dc41c2438986e20e22178c2a705e10ae615182b885770a8c15d433988360ce2165c2a5059507460c781d083ab063c0ea41d3831e074a19dc41b06750cde20d8336867b106c19e453d883a14f211bc191046d08d60c88234926706444994169883e05a20b1c41f02c5059620f816482cf107c0b349dd879227d2145c28b13b926060c6898093ff0454097416b883e05aa4fec2e9063127ee14883de93f3106c16183b293ef04c409a8107139102e620f80b8900f0de4403459f89a2167a4fac419080a0d8c21749f3880226c24f8c4d113e1163e2e985b50b1d167e1b784010b3d16862d085d28b3f1444082859e88eb0b7416d845b08ea122a4f8c4010ac127be08b893c884b1044212499589f226524f6c40506b20c4a4d3c1710ba1265e210854a8a03062c4cb44ff8a0213fc226458986b60c4a2bfc5c50b11159e2bf8566928b0fdc27d813b04f60e3e4d38391071e25124f5c09310710b8e09f82e293d30efc27d827b134d276627d841513b1027e04f801c8baf139427d85d693cf024c0a849d587fe275218bc51b062d1586082856093cb04140a7423f847e053a3d8c18f0f610e1e1b8840b070d15662af85588b4316d42d045918bb2164214cc18f0531278e1ed83d1029d27861b783bb020a133c1fd837c87070dc41c1498986e226224a2c4151289175e1df841107ee10942d585d90bae27624efc4f713b5277620f8121028605aa4edc4cd1329276613c852c93af0ebc1d6824a93ab024c0a649d385d20fba124c10507f6133c2b04247848e0ec412449d18aca16d42e949cf89f213342884945928a056a4e6c11b078e04c24d4c36f09960df22e8c41f0ba10f7e1f383df1351272e03689529393019c02f801c933b13944ce499588220efc1fa89948af3173c2bc4387878e0e1a4e3c5dd0b2b17042ca49c5812620f24e1c3bf07ee109249ec41f051e24f24cbc45f0335263e09c84f704f6053c4c78996937f107c4df49c1883e0a144e0804502d1270620f82851356262c09f801c87570eac1d889bf850224f24bec37112f915c62bf8570935b10141b3842e8ad326b42b449bd8066042c00a80aa93771074283828f0a7926e61b88409070d26de1b8838687070abc1c149b586b60ba418a445988b212aa4d9c371070516ce2da85b2936304ec0a7456186de15824d7c4f90a21269e20a89a6935b17642d54997882a265a4d5c41f050a26a60908164934f10942d585d9132f15a42eb8996933316d42b2814e8173050405c81628b3b26642ce49a58b56268e2ec85d68ba30a2c090893c8b9b173c2e6459f8ba2167c1be49a18b5a24ea4cfc4bf1275167e2e2859e933b105427b89910a5a266e2e689998b9e176a4cbc15b072a14b22b0c37d0b3e17142b0814e932b144421284bf897e17322b7c5b50add157e2e7855e9327046c276824a932313dc288498f8bb215724c6c117127912c620c84b0931705040b24195805206524c4c409055e0e1223fc07f0f6111f623f847d0765261e221844701fe08da2e1c033015502b607080a2815302a400280ac893711ec24d85c3035d261624a81d092ff06444bf498388ce13624c0c4770372171a4bfc0fd12b525f6201838686070fbc0408303015516162d485848a3f147c2564305860a0c441f742c5858a00724bdc3c5076525e601d8381021d25de24784aa92eb051c0a2801c92e711942554935831624d215fc2a3057d25c602883b292df062c01a81fb0331171e02581ac8aeb171c2ba496d831600f4235819e92d70a94026833508f20b2a4b4c49109260fba4b3c123049925960c581a1000a001c12d8237088607524b1c51d09b125860c5846903350a6624a81d2844b0a64112495f854600f423582ba92bb0a8c01e846b0579170e00681d2863b0e841264317863a0f8c18b45838b86160a4adc4c1046d1ed60c5803d08d606723d8c49b03a512c620183c3085d12b6256843309611ebe2ec85688ccb11cc24440cb88ba1222064c0c9001a032a1a7c7af069e19941a086668f5f198c3d783450f610d3e1a783490f6925660e481c508be12224abc41906e20f0c1d9495588320d6417483388a17126c25d44998a16142422642e38282007216ec2e3073a0b7224bc499092e0fba4a9c3cd026925462d6894f8b9e16724a6c14d1297167c2e285609293157c25fc5cf0b59075e24d81d6897b12fc21d84bc928f105c09e84fb02ba251629689438ade16d42ef49418276093a09bc49d07dd04b609b83a1025924fe12f808903a9129e22d8488894b1294253844c927b050c0b2493b88220edc1f884249273059409f810a85f30fcc1a882f8810301f404083ee926f111c219893580720682499c0fd0469) (q (ReplayFast.packedGroup 6 0xb7e1cf8a2c80bb01b456482de80b70b8416d845d057d000602d800100b92a6608d8a2687930f241ae842e9463128438049e787fe279a4e0c3bf1381119e1fb8a30857b119c15e4a8d822e2a62262c02f1519065604281ce830f061c0ca44c38986110c21e84bb098a14f255fc11715a514561e18514954f046c553457b8776167a127c24f0af615e42b785db157d2b4e0b789be92f70dc44bd4ad1866212ea4f8c04905aa0b2a2cfc9f107b6167a567c143083e140c20683ee959b050c0b14acb82da045c09a80b913912aa61738aa8959310fc21b848a8c5f133c266862e93db0a8c15389ec958f0f0c20189b2866f0a9c22282a5087e0d8419b4ac586ca2aea561c2a3089210dc1e384d9136512e655d8622866f12e419b488d911608e44464ac1896a18d216fc2a3054a0f3416f4abf827a14b613d852d157b0e540ad433989da0ce2312c50307dd18863128343069a1882312c625068e187a55dc2a3054a01b41e682da833b06fc0ce433982360eca177c55f13cd02ee05d82ef0671145620183848a1f024404986fc857b0e0415e43d18a1e0f4428a438f82720e3a55cc4270ad205720fbc2770e0901ce03f81f6808f011c03947eb8fd61f9255bc07f039d1fae3f581db0fd1067622f803503392ad622f81c1005e0672559c47b03552ac602381ac949f010402b438f89ee0e3a508c293049524c623d81ac8313010c0c4492d89ca2842494c50d0a8d248e04281d6829b04e41fb814c876f0edc527473785ea1cda48fc47b0b8d081e10389291232084c496420b84f209f437d4207841624c4103891e841708141058922955f015c556c5530aa926b61e5817b13592aae25a852e95530b041a38322954f0f2c0be8130954b130411a4aa3848208ec482490d848208ec48644ff881a13fa524c34514912a861de83470845020e07d8083003928461de82c1068e12d41568a110b552a7e0258a7c953b0484142817302d1137623484dc80f300b403c4a9b802e002c0554a9982de059254bc08114252a562af814a93c7157c4f14911920624440ef890a952701a4031801c9523078c4414a8f847222a2546c1bd0331243e00a810e913f020453880a29117227c48782451115227e1218241113d211e546884703b6216a124c3bb04912a360f081dd120923f6428891303ce23f2545c0c109750556019810e82a70ffc04b81528297052c1e9815495130efc2124a87864a0f3c2114a8587e6108a541c03907152a0601c803d070929fe21f8445097529f60d784eb08f614f22bec5550afa120a53dc46109b129ce4d98a73136d29e6204838a94ef1364233838494eb26dc4d980fd14e700ec0854989878a2622538c033006e0e120ffc03503fd29be03d80c694db050c0b34a6b87420ebc16f411d827e04740b245738ae60a82534c2e70649299e266899490c7218c0f0891890b3076c0f3885894cb00e4531c469034107fe23281ff034129862d08990925f1284155892e94bf00140e941f783ee0a6252ec13b0802054252dc81d101603644384a5987ee0efc51d4a5787ee10444a48a30934301c408d8952933713dc13d898f133614b24a8c95113c104462af89a0821b0444003810c88ef11dc0d74a558162126a1cbc3970ab9294e042801c92e713dc2cf4751892a25ca1a9c35106a61d42528c2a707dd293e1f88422893b0ec40b5408b893a022c0e94a4d84ee0572525c0350341121e2428487089928760598a1d0649292605980da8ae7154c2b940c3803a05040618162948f04e40ad4a4585960eca521c55d0f5e164450fca1f02b1290604080a2894f116c2538a3f887a136251eca31147725242124a3980f6028a51bc5070a7928d608d813485870b0c19b4a3380c6046409744e18abe17342704a318272053a517c2e7072d28b61d88130928f0b044a34a2b857a118c18c4a2980d604b2513c06b0269289611884c6873b0e741d7813288d711ac15f4a23876204d22d8c5950b61288608b8134943f0e4c1914a1d87b2056250dc047038d2866059849a86430c844e3852a8aff17240e540a780f6029a169c57f05a50a4609084ed0522092a018c03100e9285e03a8a15801e042a27fc4ff07dd284e01980a2942316444d18a10894b1294175831294230c841eb852a941f050c0b54a0d802a042a505c0850f61282627d8a0789ca14b2502c031057116f623084aa8247048c2de4a038ade057a18bc383055e0c5a500c7af0b5610921bdc95106f527de1fb8425027216ac3d7815893830fc426789c093d30c9c4e3852e93c716b421149c389ca13dc29644e193c6144215dc4670575136e270843509b52706211895106dd263e20089ae92cf06944b34985807a11ac0d0494785ce0c8249cc03b0575176616182d88b9f040c4dc45c9805a00c41c245c580920eca2e0c039071116f608f801c8b6b0f1c4fb456187f615822d4c1211381169e200898e8b4b107c49c458d827a27a224dc27b128d065622b8194885310044c844118822270a20bc18f13090df60c7849a82bb105c0ae42ad882210a2150c2a105590c8e209832286df0dbc1be437b86de0dea213c411084d14b620a852c82b3105c0ac415f882e057a297c4150a5d14ae20a852a8a671054299432988260ca2193c413064d0c862098320864b104c19245658b6a15922c0c5c90b01162e2e0858c8ab7) (ReplayFast.packedGroup 6 0x1744908531025a03e41af8005021d08760bc806d025a254c08d811501f20f3410e8197021d05361f883f307ee1ba200cc4d10ac1002607c817900da087c58583cd087211040048019084e0afc0a6810f025d0536036848b14d503e6036821f01f2109c0bc85af029a180a213c18b031a07120a6c06d0a6203e40bc806d043e062c0c6844108720f344a9812d038a0ebc081848b05c20cfc2fe876b0be903e60bc85af00da087c1e680f90026005c55d805d067e265409685310206182c2ff835f011e05342fd40f980da05e448c80f9124204644e5414d87ee05342af85ad084d03e6135806d02f2087c07c8369067e03cc05789530a62044c08d82650dba1c223b5c3bf07ee278c23346dd8f0a2ab413b86dd0ed62ae61df89f6955b1b7c20086df0efe29de09c8ab8800311441688001155a0a82522c94913e5011609a8131008a00b4041419f805e117c0cf4a2f945201ac49a81c4944b0ddc1b8810e944711240058237021e0b7c1254a1d878e042456a49c787fa024c4f18a5c8b47278408285a30ace052a4dcc3c7081229dc4dc45d98f6200340d6453388fa2912298c11702de254a26fc5910f5e288a209c3570bb10e561f98351084d0e4e20983f3145d0e361b8837509bd0ca6276853c864b14c44e3832882b30d2c1c685ab064a05620afc15f02ba0e4c1ca83d907b60ca44e38532889f045c0b881688043008422782f7138b0b4415041af887a06ba2b0c13b0ac126560bc8a988edf132c4ca456d87ee10921e7c0a913890e362c887af14390ab62b6876f0b2a0e341934159884e0ab41e7815882030514080489f89d22892296c371113d12fe1fa84bf160d0f4e4e185aa827b04f44d187af09f614b20acc39102b10c961e9842682b302cc0ac83248a5f1ebc4d1852f0a620f6c55e4b1788be24d258ac25304990ad653182b503412b1615382a30635280e13e8a02955702dc3bc4a0389ee2aac50185df072216cc5834a039556177c05b8a02950f2c9c3cf4a518f5e134a526c37314a1284608d8a10947b018c275435b87ea2642080c22f02010cee1ad82e90675274e20d89d2943f16443d783db07ae287a15bc2b7070928760598a1d07260c9a269c13d09a528ee1738a238166287a3b7c56d0f5e16542d58a8689a702c4526406f8d4e01bc035873285a70d1c1698aa080df1a9c26989ad0f5201bc353812d02061dbc37247a18b621e9a3b7c3c10dc70fdc51e42b187ee28ec0a6406f89a61e7c1b286a700de0ac22cbc10308cd11d608d89ca85630f34036812d13960ebc08a82db0562043a037c6a709a62c5c1e3859700da2b141b28383055e11d430d806e8b2f1dbc269859706ca1e7a2cbc6a7078e2a64269879f00da0e0c157847489a71dc43538b1509a61ea2163c2c70765134e2cb84d30f421b8c2d8c9511275134e21084d30b2e0aac3d345978ee21a9c1e3859680b70ebc02d803b05b5134e3d486a709a601b43cf44d38f461a9c096810307e60efc51e86e4894b16b42af8466890f16c42114485873e288a037c40d06ca01bc1c182af09a60b7424284a5090d2c9e1a387a4964b00e408742bd80760af2591c1ed11b52c86210854c963f040c4d842bb870a0aec4db4b1d807206621afc0f301f20d7c066403f879a042401f432381e603e4057833f06452c2e1b28b0a9637040c0964b1984fa057258bc7710a9e1a9c58ac3cb0b2f2a64399457188c611844d941598b2e15c40ac4b0f8802128458789d10a252c4e2648388887710ec255493f892a24fa588c5d30b662c32515ca2b06290876035821d026a072c0e2811908ed0d9e1b384b0961f0ffc04b8150849f04f412742b5856a0e2a164c2c90b5929c62508746928f02440a8403f856617245388a81007d0d061a08946961b0efc58349a987f226a2585c0a101f1295e0818a5696130d6421745af86d212c2169c2d30b5d2c1e1fa842495cb0d9c5724b05897628da581c41d09da046c51b832d865a0eca4c1c385130626da580c9d102a1290e05982e71486054257fc3bb099e04e42b04afd8842153a4e1c0b104fa27fa4bec4ed051a28da275c11b02650bf626684cf0f8d06960d282fc89ab0f0c4be42c5854a0b12164c5cd07a1069615484c9158d014e029801c824713ac29e40bf84fa270a030c4d5136d014e09181a500c202fc164805295f710e422584d895f303e419780f2947f10c451f4af7886e112426c492b899a133c3e444f1887e1124278892a95eb10e4220818d031612240e34af382360932062c04501892bc6126824709d208da235c03d08d52bbe07e823692bf257c563404f835206ac027847c95db0f0c4be82bb0a292bae3b5827b0f0529562728a5493530eec4d4432b86560fba574c4a10ecd2b9e1cf83a104952b961b082f095c710cc22184d8913b08e444e439b87360fba570c4c115ad12a621a844309512b7e25a80b514d12b761a18a84943711940d049af87260ca203ac07503950aae1df83f3099e0aaa25fc4bf135d0c761cf831c80eb286c03a4adb84f6282256cc431035d0dee272878685570d34155837b08452b5e23484d884a307341284ad58b9204ba569c003000a03124ffc7af134605741ed8a0692570a941b983b29243026404e801c92330f1c08389fe9223244448c81e903b6248248cc92b03c62462080c115020128b61cc83a70261))) (q (ReplayFast.packedGroup 6 0x29e0de882b10d600ac07680a684b3076440688131012202c10bc03500f5062610a81890b6d08562298482824b0094451849f03b20494010860308a2233a092c0251146127c0ec856b0aae00d453188cf1496117c22840f983b2261206fc45f149502b606f8a3880fb00bc0cc403d8a32149c5204025893e00941208654804b07a40f188bf03da20bc012881101da00ac3f4849f0dd2076405480a31472005403e810f021610241e381250102058c01e8307136614642c7403d83c607b44178025102200ac0ec81e9117e03b424f80a30dd21fa40548409010228e443782ed11f603e40db88b7042e085446688c304b20a5429d8292804b078c0f6882f03d222fc22a849f0326076402a8025015a00f412088790066154446382cf070202a4051801505da090c087831306fe233a2a8c03301e202a4051830b002a043c08583c7026a26cc08d8aa504722302115c29b04550e0606780e101e221bc4638041057b2abc15f410d83b2147413940ad83c607b44178055093e090443c80ad04861c22056c03707020af4087810d022a254a03dc07b015900f636f88aa804307644b0846914c6292c00f803d005e15f42b5860f0c0606c4010859711e622ec238804300b301642a881898aea0622010c1e5118a232445b82d10042010c2a9c5530aaa01622bec1d90aae20f441b88090c0606c4229883b105a0b4423880430afa0162384c8cf03c623da374c7e703c61fba36fc8ef03c6231232aca9110f1183e40c81e51021183612e89868b2f23cc16888ee8b1f0a6c139458b91ee13cc47945798af220bc0ed882a8af3079c0ee88a28a3f15e429081d90959114627988c8812b162c2bc81d9117e147c41881e1114a11940ec80950a4a136422184ae812b0764232893510f6286c46e8451007a23541bc866901220254374458b83b202a22bcc1d90ad602a42ab456b8ad607ac0f288be8ad7232c0ee88da8aaf20c441e81df105d01be0bd806e8987273c252c9d113e5114601e8a82884b130c11b43d78536234a0c1c1850306045c50743bd89da09321c8c22100d603ca1bdc2c106920c9a1a3c4b513d10cb62c78512834b158c2b3858b0baa144c1e883d7034902f604980bd0aae2922191ca950b590bbe027869c85bf102c1f74251822e05b4566404f809e0dec3c38771025e1dfc2a2878504a2195427b86df0802183430782df099a264404885cb0e8e268c5038275089e1c24132899b0ed9094612882ef0ef5094616f808f04a21dc40048775043e04bc3bf89ad0eee1b7c2a28785080205f4027878709620d843bc84cd13220b9c160872d0b9601ac2c8832285bf1dc4097877f0dbe15143c2840105be013c3c384cd16022642177c771025e1dfc2a287850af61b7a128c12f0efe26b43bb804f0f0e1dc42a2878509ee0b7c36f8b0f0e8d04be097877105de157c12886df07ee05e416f86df029e040c514872c863302c458c42ef85de1c242d6856b0dbe0fdc0278787084a0e4413e8a4685df176c0278787022e05bc55f81690eda09d4504412f8ee204bc128c6550dbe0fdc0278787077e0dec21285ab1346270c4ec825085bf1b7c09c813b04a31c2455f876c82bb00bc096412f815e1b7c1fb804f0f0e04bc1df837b084616ac4d1815d0e1209f453b415d809e1e1c55f89d90ed904be05786df07ee013c3c3812f0eea0ef41a3877901821c2409c827d14020572097c06d079a05e4057804f0f0e1b7c1df837b00121d1c128876d157e1c2455c856d022616b4177812e84a31b7c27d89d904f2176c2bc8250809f013c3b88abf0a82150c3b687850efe2c4436f82098802273a0adc13901260d14521404f8ee2013c2a1877e809f1c2416f8771009e082427e850702b5082629e82830a82056e3b68a670f09013e48c86df07ee0efc2b685ad0abe04e40a8808f0b9a16c43bd83c706e212cc20e84cd14ce276c1e8876d07ae13d424f828308a2013c0bc86550162024c4fb877702261024174832d0631013e1fb83bf0ada16b42af8139029e040c2d587af009e129455c815b0412085414d88b8894b044c09844518dbe15b42d585910ef22aac4d789f685df157c2cb42df8e1211443bd877105be195427384a50dbe04e417789198a821e12177c6df07ee143458689b90b5a0bbc3bb44a5894a1b7a16fc6df0ee20b7c252c1030a821e142528b0c85bf1dc40bc82de88a31c2457f86de889f045c22741918322063412341ab88a22712091c1ab1566048a47dc409055e0c4a2e2c375046d021e04380c681a320c406888128673107419c443b82321712165c2cb11490cae0f288fa85af10c421d42cb917e0784418404985ae0124165404f883a29f4519804e82c30584195476b879605ec54c46dd81822a72305c4cb131e16862d089a88c0706fc28045fd87f62792064c335019115860b689ee8a7307e42624531822e05c456644bd880a2c22128c13b04a1122e27c8940889f05c41e5848b089d127602881ac891701140b24441893a14f21f9c4b506410b4e1de82c105a50e4e20185c915d90d7e1a18a85072616aa162c53909790afe17a82cf0541087643588a90422228a09fc0f1015103e6006800500ed01961e682c5003a019416d40e7822e04d456580e7027e058a05ec5910f5e04e451d405d823205b405e81628013087c0bc806d12a604540048119043a) (q (ReplayFast.packedGroup 6 0x6161538373159e01c44cb4183830629b2074c3bf04b21884243407180e22bf2072c28f0286005c00981170ac20842038c2a706e62b3c3138507051e050c222843f00e212ec22040718c520efc56e85ab0b220d0c1538373159e10840578aa914d212cc4dd839f076224f431182a3054a01c407480e505b501c61b5807103090966314862114d20c9c160861e84a702dc439424f88320a9c1b984070c49087600f88da82bf02dc25a827d055a057a10ac2150bf501c61e682a3054a0b6416d80711591085612983f70c5218741df821d0be208542ef85b308462a8419f84b9045508562a082150c690876314861d04a618cc12786270be20874319424f877e0a8c56e824f0b59087610e876f0c59094e318861d0bf617c42a28633038218b43058103154e0bba127c5cd0abe0fdc09d84f914ba0d7c28982f7053a1fb2118c289151908ae1a585e2844b05b408b89ca844712944c7421d88122b0a10bc373054a0f1c19c421589f6139425a852a842714545328ac68423031c0b541bd837a08f444541b7836e241c47f81dd1091083e281841f02862932106ca7f12f9070e005801b021e2a9a0e0c403158506f6445823b1119067e0e0819e837309f41c741b7836e079c0f08914836f21740ed8852835719c439280b30f85067620589b28313099c13284ac81a7034c404416589f6281c4d28a8882b7071423b81ca82930b04192413f89f6093a09bc7650a8a1d3a09ac0050341049627482310495035e06b839481c3024c1918394817b1a5c3aa874f0db2277402d80a90a8a12b405e80e1024a150c3ad4125812620f42a18ae90ed103862a18652817b016c32889dd00b602a42a280bd024a2afc070875907fe024c17387d5082a1d943a584f702760e5c52e40e193ba151409281170eba0f241f3829702c902f64ee8545079604e4070811b154e04d40818055017a1d741ae83c90eca0f841f184f713f20b0c27184b30a56176c2af89d50eb102f63ac8345017903864ee80e080db2a3c46f405b8b5e27741e5836900da04d402d812c81c31d943a184ad14e20382092c0cf01521c0c28786fd095a28c441e403b8076281409640f18afe01d2077ca8114c503b64b8853281c3033c1e740df86a619341a6864a81af25244f340ad826e098a053c43d09de08dc1254095805a285a03dc179144d015e143824c807700ec15c4041802e006c0a48a4c807b0f144d989b70566169201bc1770ba100961ff815a803f0764012812503be00f4452858f004a049401e81df114a0a6c012812503ca00f4415801f1156077c45281d9006e1f943f1807b04da140c0208523006e0c0a020c257043900f600f812503ca077c0ec80f911aa20dc01a8a6311e2067427988ec803f015c00f812503ca077c01281d9012a229441588af014e00f445081b9130221ac02088ad01e208aa020c041004e114c16782bf01ae2aba01ec1e51056077c452802708a6010c01e88ad059e154c15f403d90ee1f943f181d901e208ec453803d048a22d201ec45b01521304180830b09b2146401e83ef000e09744ad40a7803e009404a88af024a015c0ec81df114a0794415803300f621ac02080a7045606e410788a0814f009c22980cf01e222b416782bc812b015c02a801f024a07940ef81d9012a236441d803514c623d40538935086a25bc0d880ad047a2382056c0fd12662bbc0858253090a2bca053c1d9006a298c47a82451101025609281e5093e076404a86030aad02560ec80de80af007c09281e503be076402b8095102620240ce8816812b076455a853911b1015e012880d004a007c45781d9024a077c45281e51056070c076822a80430f1c4d9401f804a0494010801f059a0b440f2882b03b2077c4528057036d008600f82d1024a077c24f802109e6237429c881a80af03b40788814803f04940f281df004a007c02b88a512de20c202bc01f024a015c0f281d912de02541128834812b08341098211105a20fc48f881c80af007c24082a9024a079401281d91056015c04a821d052a088c07680f1115a0b7439b409585e6049401281d9003e0794415805710d6025406780ed101a009c0208aaf035502560ec801f0455015e070822a803f04940f2802503b2015c00f8027012a03bc053882b101a03b451c820f10d5029e04a80ef03ca077c0de820f04b102560f281df114a204c0d980ad041e22e202bc12503ca077c01281d90526015c238812503ca07640c48025024a077c24681e500ae025423880ef0082114c0ec882b0aa60a8415f82f3027e22b204ac46f08e2114c04a80ef014e20ac43588a1116603840258a6f063e0cbc45682f5057e16142c185bf0b32128c1aa850d08420a6c2a740a788e207640d8882d042e21b204ac1d90525015e09281e503be00940ec8293014e04940f281d90312009402b812503ca0764415886b01c206da02bc453024a079401281d9041e08542dc85bb0b020f7415082f3012a03bc0208057019e0c1c0d880a910550c1e054882c812b04940ef8025114a22e404a81b3019e293c4094293914a20c401a8a6309e623720dbc29b045106260d8882d09e600d453188bc81df03bc40781b1101903be0db81bd114102b60ec88a5106221c401780ac814f114c09281e503be00940ec820f0312096424185b90b020a8417982f5014e025441880ef11ad) (ReplayFast.packedGroup 6 0xd3651283ee83d307a4486889c869707a411c8864868b0d141208239112d0d1655188888687005400380a2827b04f42ae4337800a243a199c07f0b850756219843513ea0752196c46914950c9e1d383a50495064e04885a280db1504141832700da22a4132819311d62994570887f0476237a0c9c4cd0ec901b6141832d11ce01b412188ea80db064c4b184c100d90cb614183270a82120413287650a860c943b086d90482132458682f50b590c9e2a08283064e23a419681f1065a0a0c19388e9118607fc41a81dd07ad0cb614188a9065a230c0ed83d6865b0a0c454832711d201cc41a81e707ad0c9e14183d7003e07640f481eb115220d403f81d30866292a156c28705590c9647384f311d50c8e1e98410814f0474090816901d2029c2e3431f82f2019c096431b82f201ac1108a2f038a117c0e4430b85d21622183ca9302590c0e0bf83668603141c13141e1857a242448b81e110bd0bee2b5855685ef0bdc493823912150bde121823d12090186205806085eb100427042e1958e24e426a40d991ae205406c883885bb10244e941fd880e0f220fcc46503fa24d20fbc3d907b60cb417d41b5836a07dc0fc85430d650b3e09d84011602263a165ca39000629ba126c003142906d616581b483ef06d40fb82cf03f213d44ed83e50a8604ec28284fd049a07d412487c4849b100408184c2834f069c12642db800a283216ccad712bd0b3e283878b036a141c2a18795059713d44ed41f783ee1bc42a186e483ef06d428381bf94ce1b820dac1b507da0b3c0df823103f106fe16784fd037e0b2c0fb81390a0a13f428383e50a6a14dc2a187810236092c57781f504921f1a165c4fd0e2e150c39041bf859606fa168c45d08b626ca165c2cf0a0a13f428383e50a6e0b44276811b049608b457781f5077e15b42d6894f059627843c942cb877e15b42d5857709ea0b2a168ca590a0a13f41f2813908ce17f408181f50ef90b3e27e86b8859709dc4a042b782f211d2105c4cd07a107e627e81f78a0e09ba0fac3c7130506fe27e8722836b13f437a419f86ee1712099c20b03ee1d3202cc1f5082d010e247802988c2146c255402383662ac2000c0290fe200040cf80290fe20b3c1ba837109b9000601487f100861f7c00087d7006a07ec53182451005000602c87d300521fc40218399074e04cc01187f906e20e8c06c800108d6257417083650c79000601187f90fa6036402c87ff00521fc402187df0ffa000417b8801048a0adc401405980521fc402187df07320e9c0998059037e06d43eb80290fe20fa41f0850112da07f43fe831b10020bdc34241bf837e08ec3fd41bf86ea0ddc1d283a7046e2c5411a405980521fc422f803503f60682021c37106ee2c92011c0290fe207e401487f10596258416c87d300521fc41658a650fbe008c0d881bf0fee1ffc021847105b61ff4168805885b700a44c287f0859700a43f8880305b60b2c0148b1d0fe10b6e16c87df00521fc41d3839902660b6c165c1bf05950b6e01487f106e21ed43fe83790d0d0b6601487f1098a00a40fc87f0859f200c165c4f30ffd00a612082430fbe200c16687d706ee25e416587fd00521f4a166c033144900a615b8801059a1ffc16881ed00510ade29282b6859b0dd44b142cb86e20ddc016810e85870e641cd42bf83b2077c49a8820857b0af40f381eb03ba240215ec2b91096076c42a42b983be07a442142b788c20e3215ac56909a50ace20d83a306660fba014c2f70051009e2bc82ca8003009c000418786a2271a014c029030d0ab608d83bc854f05e41c842a587860e4a0f8c1f10ea10a862478458852b0cdc027429383ea24fa144c9ed009d0a061468b0284a7102415a424f8072042a115c139128d08560cb81ca8423142444f418788ae15cc0c340ff84ba03fc4ad420f8c1a125a106c1e903d620aa0c2c409056d057e0ca815e82cf20a411e882482bf059c0a081ce81d3048457840e5821e007408c85b4809f013c30e407182360f1c03d404f81ca013c0af8546809f01c4074804e80e318a403880e502be06143188633140618d20c2c185041a17a20afc0e5089210dc26c82a3158e17c40e1860905462b1c07285f1038618442f884cb02fa150c3148445087e12dc56088f881cb03942a0861c81cb0394222843f096e01c40ab8629002e004c0668ac104a505362a2861c81cb039430e40e9841a0612072c5450c62150403886290be205e407285e515820562072c22b02bd01c610a861300e218c4314860101ca053407483b10286093c53f89bb158218742248437041e135c14488f8829b180407280e9137e17aa074c1770bd50396300841f022e061407280e90796269c27840e98c02061455f80710c31039630080e5030901c6300821500e203a455f861281d308543098211084218a400b8013050203a40b980c70516283c30283b1125a05342a0863481d308441408a6d015e083c07483ab08420536222843f160a151a074c629054e0dcc5678541029a2b04074420f937e0e8410782588513099c3174211830a084410783c504b30a8c005801b02162bdc1c44211830a0a9c1b98211159e17cc2f385ef077e167a108c5e70bde0efc31482110bd901c63008071030b08543094071884201c40c2854b041f102c1074185830a18a41df86150bee185c108c95115b9)))) (q (q (ReplayFast.packedGroup 6 0x45c1e587330ed619844e68a21014a041c03180c30f490abe2a289a70ee105263cf81490f490a3e2a287ac814f1514353401b855e1d3c3b28401051e1d8c34a86ff157e045c0b78745050a26ac053811d07be05a44c5801a851f0abc3b282b3051e0b043828133034d0b063a782b9856a0bba147c691051e1a62159c74f05662afc38042b38e9e19f401b868e83eb0f1c08d81f5136e13a4260824a83af16840eb42af85de0abc2a3401b8322046c022802300360c1c11f4045878e2b0c02242af855e0acc2a482b50e4a1c8c0d382790e190ad60be811b050a0c0c0e0801a85670abc35d86b9034e09e435042af855e09944d38714855f1a9c01b8682851f09e40d3c4cd080226720b5c4ef034d05060a0816a851302a4204852c84d315bc18c423f8776132c066422b818a09ba109caff005906761e182a30512146c0ce413784d204da0a4c4b5029106ee17481bb09fd07ce0f582b880af13b402b41a5850e264a0bfc1f3066503861e380e08037006c511416187fa069206ac41b02c1034e200822a80b705fc02d404988f20122068ca5b01a203540694211841e12ea0ebc4011322263c38841c387de125c5684065930a084a01fc40306e21064157803f06c60c5c04080648203041c08040a5896a02920ddc41b09de0b1a0c2c23d11a104be26485ce81c304240c24093872a038406b80930b5a040c1ed82a90b9a2c4c288409381260e5406b85ad07b2161c17c405d822e05b405c841f0286140c097805d07de0b9c1784187930a17020c1c969095505de12a825b049504be0608250821f10344da40e7876611f424e40cd94c20dba062c17113dd02d61ac89fc8113075c4918088815b2be406640a5816a0dea03bc28f030500b63d380238dde039c13386b101ce2afc38f80770f6e008c0168669072a16b42af83ff012604e40a8402d805a1ac40978022805b039c35882e10047008c2a287c480470bbc35880e7157e01dc3db811b04fe0644159818709b608442a3841907962a9c0e18a35066e00b40878a25001e08bc0a2824713ae11f411f8669014a024c06281ad004626840dd8265031200ec2368499089a098c05687b1011610ac19e834f02ee219a11fc27f048e0f2c51a876b1561061e358817d0f89039e07385410f9615143e285d70f21039e358823f030e18b431580e6830f1f143c887c90d6208fc03b87b7077e061c334812f022e05bc14286dd023a0644027844f056a151a11fc23f058215143c8871f128a1f12160c23f0e3e1e443e484e51256266a11fc2c10f221f2c38f823f0567150c3e2423f816e1f220bbc7cb096a1efa03bc2f300ee08fc358407785661514159817713ba0bcc2a186b1135a0bbc1e58aa704fe28d401684db021e003c1178077048e06ec3e5827d064905de1598545056605f433b82b30f9205dc38f817f0cd2150c19d87ca85e70bcc3c840bf8b96268c05f433b82720c644a180be85e70bcc15984050d6226b41e5817d0cd210bc315862d0f960d643df84e514321c7c073c0e705dd0bce2a182b385e60acc3e24303850a064407342b589da0a1c212824a85671bbc3d382b306060ad2183c103060d0c864c38a8a8607150453387c8856b0ad415942e7888e007215ac5d70f9509de15a8410816f104413b85ab0b5a15dc2af85cd016d0ace37787910f4e1edc358823f027204bc1fb82b305c219a413284110b5a157c0a880910ebd0b860bc84db04fe10843e48547132601b414d825b099a237410288ce85b3007c1e842b385660b062a087ca8567104413e85ab0a5e27fc4e184b3096a02bc334833b0f7d08fe55f871e83730a742e841af8842151a089c3f70371027e04d809e81cf05c41e58a350b5200b455340b78276122c200823f131d021e2a180870e8202dc0bf85af0a8a0c0c15983c3044226540d740b78a86021c35d40a78ba2029a043c17f09620d841e1808701ce02dc35740e782fe16bc1e1808701ce0b041778a990d55039e0bf83c3060612c4089808701ce0b9c27284f7067e0fca073c6ad016f26541774087822605fc2d785450606021c2a1829509620d841e184f7067e1cec345873901ce0b0405b86f8835f01ec0358119039607240d782d88567100c1e184a705a20b820d1c2c1016f09f405b8346822705fc2d783c30a8a0c0c2a184b1067e0d843e887b30f761f0435c84b505ce0b041e084e5082a0d04190859307aa068c089807b0e7d021e21c8afb05c1013602683a307de0acc0434015802a05521bbc8cf116a076c46e437582f228a21b9c84711f90bde17b8239047a0d42055c003001a02aa1b5c07f06d5005600a800701550dae01580aa85bf0dc416f4233889613a400e8233098d0da608289e11296054a1b3c00f0006043a1b2c10507f625344f0435f8072058a09ac29b0a42147414e826704d60d7c09a82fa86bf2adc00f83551496117c2c5431f83322c7418f4355803e0d741aa88da86bb007c465435583b622c209ac135156e08361aa820d1162079c41e4355914a2c8c41841e1839a0d520b1c2bd03c10226044816286ab09e4461435383ba225c11e889a865707ac48941e383c6225411d891c83c7091411e889083a307440ee81e51131074641181df104d04d60e881cf086604d20eac1d512c903be07789b283c307840f181ed0655078e42281e3109d0d4642681dd1205) (q (ReplayFast.packedGroup 6 0x33437583fd017e1442066c5f90bf6113c36283cb09ee10144ee84bd085e1b9c376833f0345031606686e501b60314071817501ba1a9a06dc4210a86006a062c0cd0dca03ac0668421003614fc0da826f0286031429f84190d361744090828b09da10b4026895701b61aa2075c0cd0dca038e06684190842006c29f81b504de038c38b81390ee61cd43548249023613b4146897d005a095c0b5895706e2100c0e140e3819a108400d853f04de06d420c86a70ee21ccc1e58a35023613b4146897d04ae15ec0b5842d005a0dc40e1895681bb0f2c51040cd8a860334210801b0cf1033606683c3053a28d417740cd8a8a150c14e84210046006c37a86f70cf22c6c066406386e2018a06dc57b005903361dd84cb07f2033206ac9bd0711034e23d85d8819f07640e94035806a0d0c0858252817b000c05e40c38256049c1d9404788120b42015c02b039500be0178046817b10c40d6406f8f9a01bc3b040b5886a110c25540b3919e23740ee8840815f007c441407b88e60722015c02b00e901be25087b880cb15c425540638ae2060a02ec305095900e603e8199007204b201fc961030e066201bc1150b69006e01b803f026a006a01bc0370a8d00fe2a6803780f6006c01f8545006e017409f806302fa07640438065015212b4037406382fa0f2c202842f067e12f44d680630cde1f0404880b305de2a9c51a810300aa052c2ac80da80c705f41e58405085e0cfc25e89dd135a13dc03186630346199a02ec1390186021c35c80630c7900de2a2803700ba1c8c55f82b880bb0174179802280bb076402e84ad038202bc0ec8087015205f4258833f00ca100409b871b012e128405e81f7109609040a9405d82fa0f2c25e89dd0382021c02e80af826e1c8a02ec1370e321c7432384cd00ba10a2052c23910b501be14d820c806f07643418271006e1a7202ec5cb0b22029201fc07b0036017401f80af00de1a9a057c661027208fa01fc213007e26b4353403f8a921a9c0ec8065078610641368503051214843308091015e140c0ce8139083200fc3d280b3069202d42ae856309be156c17280dd05be097c15e40b58122052c081851d09a902be20385210169018e26682b301a5017638a801b00f61a9c09e805d019e041c03181170172101c1e5842f08320764136851704a2050c09880eb01c602bc49b803915ca0d32031c1d90152018c20383cb085e076413685170a42263429882550452046406a80010fb2077c3ed413d819e01740838715135a0f2c25e8661012204660ec826d0a4226342988255058a08a40fe82cb10d221840ef8856820f05c40bd864503261c4a067c1d904e5018e04880970cbd01761e581d906e2100c067854900c626b414a85af0e2a045c50e82bb020e01741364063819e018c38a81d9015215240328229015f07641368521131a09540b14063819e152438a837109ca018c1e584bd13ba2634567853104ea0b940578148819f05c438a407b803601ec06787ce8137026c2da81150232027a067c7ad0d76151409e84db004605f409c8105099e033c1b48671135a1ef2067c1d9019e024444288410686055209ec08702fa15141e5813d0ce21f4406980bd0f7a034c2b385d50aba1004258833f010e12f40ab87c30356133450f8510827b021c0488670817b12840b0407b8f9e02f403d813d0046069c2a281d70e4e0ad43c441d78a8a133c08282b903ad069e08286a50c16151435e413d80f61aec3928545038204de18182ee817b01ec35d8abf0e4901ee1478548803704dc05e801b027a1d8c34a81a70e921d1456d811b0bb6253c4f08023078e2954327807b0e51069e3a281a7056e1d4c1e08729132a0f1c011826712e61d920d3c7450272193c124802304ce1d9426684290582174c204856513ce1d5a09ec137003604f409fcaff004504f609b80bd003604f409f826b0f9e08b41e381a702f226544e681030e5e169c39e41a782720abc13d8adb034e177c134866c855f19643cb840109ee133428882c10ba610242b289e70f1908b61358aeb0f06069c3c0413f8d6e1a7c13d81a704d61ad209ec265026f153405ec01b017a151417787ad0d4e04dc104813f02721e2c09e87a2827f055c3c5827b027e13941168a1909361e940578955075a284209bc50d026d08fe17087a2841301bc330413d827a279a01fc61b0f3e00fc0838988817b006c2a4820905ce05f400d82af004608fc3b280bd077225ca11fc02305de2a9c08182c704ca08fc4f0859b13462b6c32e876b0e610b1e553810300460fec16342af8036021c15787650cde099452a8798855f0abc00d42c782720b1c0a742e78a920b9c157876485cf0b9c178802305e627842cd826513462b6c35142f3820a08fe1fd823e85e3021c157863e85cf0cec35c42098a921aec00d876705de2a9c08182650fa204e4200814f0ace1754104879a85c3279c163c9c30ab9095e12b825d04950b0620081a7099a09d421481f50ba6040c4cc42b393a210a2157c27d034d07f625a87a4814f0ba447d401b8036029c0fe826b0ec107f600d80a70a99030e1248022814f029c2a287150a8a0abc14780c3005a1e2c27289d90b3a2782061c2af051e018e0b88117080e28741e5842f067e1514177878b09ca27642ee859500c61e7c0fe85af13ba1e943308adf0f45018e30e861b02e2) (ReplayFast.packedGroup 6 0x10840c0804b00af002414381b5065213b414d8063024a05dc02b8ad70706147a031c985075e047c1278389070a28fc5718a6315c20f9c25d800515a6019c131405789da10741b8805701da05dc12b812b0a3d0156286804b009a06d4276841d003210840c0837100a20e84029c29b02ee095c1aa851f060a009a028c41d00120a2414d802a808301341438009008200fc0cc819b017a0c72020c0190a1a012c0268287036a0ca420e84210302002402083b5063a2c1c06985ad003e1734105404180120a24113802b80120834013818904be10240314019878e0dc42868421012600641e3811b06e200ac026828709da06d44fc83290966035a015c50d0012013413882ad06e20f1c19c8051083a046c27680ed050e06d41948931066225ac00482890322040401540198032010414e89a080831434025827f023600641e38995032204040048371009a10740da84ed06720ab44be828901da259c0648331005701a40a3817701190066286808a80270d6c37b400984d6037400480250f9a0024132802a8013002401286b304ca012c0df4009836a107413280250032002414381a5055a0644194819f08f6015404183c7002602740508099081e0104107847b003205e425d807b06ea03f4029407b88f624c45588112802700640048265034a067c02a83c7036a0a1c19482ad08f6020c276801902f2087c009837500d6259c15383370159004e23d891f156203ca004c019001205e410f811706ea01ac57a807b03f602640ad8013000501ee00c800902f206d410f806b054e121414b853d153e01ec4ac40218812008200cc26b003100f61ab80a680330094132801900561f32018c1270de900ae02586f4803300942a3829d0252099402582ef01ce0a1c2768967036a14f420e821b0186048408e829101fe26ac4fd816b02d2262c11b895b033e1a7c1f58089018e0cbc19a81190766065c1da802b007a0062015c435091200ac0e582030062033425440c38096042434f863b0802273c061868082130a1c0da84ed0a7a264c0cf857b00460f1c4e68339020625fc06484cd044604bc43a406986e2085c1e3801d067201a4084839c81ff0a1c090816b052213b44b3821b02de08c408e89a113160fb407f8237086a04642448069042904a613281bf0de1039e14e80e680ef0f1c1b8807681cf0994094802501ce012c34440e7804a0994073412f8cb202c43854129822e099401280e700961cbc39e84cd044615ec08189cd0045045e01282650d8e012c39540198032008a089c367025904462a086f681d3150400d40e78d921b4c53386ce81c71fcc3ee83790fe902de05b872a81af1bb436281590c8502de09386c6811710841e383710a8e01de08d841d09da039c156406781161ec419e404b85de049c03383f7009610442d6855f1362040c14e89cc80cf1e6453382ef024e1a841e3806706e21e3c0d7805500c2196a033c2ef00ce02dc03b812708120a1c3508a5703e9019e05b807700ce035c191879c81af02dc3cd811300ed02de05b8076817308ec4534077824e102402280770e1e104426689df0b5a19fc17a870701721c4205bc27700cf019c02580b70cb502e6081828703e9019e093804b078e0efc1fb8077128a15b403385ad0abe02dc20486730cae0a1c58f81f4816f049c1e3837108420bbc049c0550a8d01de0228723024e012c1e383bf00cd012e35086b9016e012a033c0e3025e12fa02ac41d02360ab4276899501cd0136210892880971a0c022c12900ce0f1c1b8800f0096108402a856100ee141c0a1804508160bbc026833880cf003c3d0405580aa003c3c5406187ee024a02ac13b001e04a408b841f07ee186c30e80670cc2035c208811114ce1e8c2d6802d0f560384204855f06e20f1c0a78103131201841c2879f05520bbc3998a3d09d6015416987a505c606ea033c129044a003c094811702da02e430e861b027610842a785b5001e1e7c094802d05560d9408287a3011e270420680668097003c590404595fa003e02282ee8007000c00780e4808b04a40b78117050a26ac0c883df02d2012c2a08045024d020e0b78117050a05a44d58abf0641012e09484210a8e049c0b78117050a05a455f811d01d2012c1ef81911356273450e808305461474010412982521a9a098c267035d04a609482ee82570dc416e412983721a84094854114ce1ae2094c6a10bae1aea093c5b10045044608283f7022226c2085c1eb024d00be0d9802e81cb03940854127857e07ca08cc449046501361d4804c81eb21641a840c1804a1532033c16d067e2a1c06082e901ea019c515411581220b3a083c29b004d03ae0ca8141039d038e5228b0681bb00942a340db804a153a062c0250ec1030e52885ca817f024410c88308093046c0984025817e009421087ab0dca14fc00d4025817e1a9c05f850d0a9208ac01280bf0dc9009628680bf018a108400d826f036a1c5435383cb041215ec3d38371080601243d180250f4a0bbc276811b0502036c094842e80930dc41e5861d018612c425e82ef067201244be40c388060f2c2e484190252030c1b889b913a6112c273843b12e9030e094841906e226e428a843d09ce27c406140db8832145415282d512f503361898201062902fe2a184210036151437b829d052e19e437a84cd09ee17ec2fc844f0d8a))) (q (ReplayFast.packedGroup 6 0x18600487eb0031017e093801a80bb002405a8a7a80af102453d838a809f0d4c0b34031926608d444a80070486286c443402f83ba207a006c035001a0024012801300dd005e00b802f0476042c447402f8656214200bc1d103be079411d885a802b005411d802e802b249443281dd123500360048019026a09c414d829d002e00c4006832d14ca0bec441825b0476238a006c009003204d4138829b053a00c447b8245047a220c471800d04b60bea006c01700122c7405480ab002a26f418d8071001900be0e88892802f005c14d80310012006401780a902f20d540bf836b0259005e14d80310012006414e820d0012006401880170536015c027825b053a26f405c887680af00c4028c29b053a00241aa8018809f096c027402f806200ba027c04f02fe014402b81ed0149015e11c892480a3079c1a5404f83d20d1200bc009002e0062018c009006212b2025c1f902ba286a023c2f706e5010607a8863121500f630d829d0536002400c818f03160d5422384390012006409a84aa8073002c0c78a52801b063400681a88023004402f8003025900ae0358427001b05e4004822106ea01ac001802b02b62b6449a400380160034001402b83922c5c0e24017826a09c2005c5fb0072002c20582a3002e0f1c1c281030055005e30e8017001e17a2015c02b002e011430e800f0bfd00ae30e8017001e0efc00480190016013c15182b1011e024404b85e1021e181a00bc00b01d21872005c61d001200e402782a30016111400b843700562a6c051840909560c2a015c0090072111421b803d081200aa01ec0090016111421b84af034200be14d802e8073009401c854f007a17ea01cc61d0072053401ec1270c6100e62fb8035801200c609a8018805f002400c829d041900ae2558ac4804f0bac4b48312803303143a7801385de003e00c81350012003c01586c100261b5c00c85410db6009c2c683f10046139424d8675016201c4320402b801e002400c85410026009c093802b0e0a1d3420886990b5601c43d784d30ca500ae013800f0032049c1fb80090a82004c09981650df62a242d58691138601c4324400f8012003c36c802f02e600ac1428121001e004c37086430012073413c821901d60a7c48a402f8056003c0098009050a057c36c81e10dc100ae00c800f0221009e0048019026a1ca200cc01300960062009c027026215040098030804f04c4276829d006a00bc1108009002615043b2850712fa107413f842106e201c401583a1078a2b9c0b5825702ee009c0338057007a007c256858a805f004c0988541005e01dc018402f808e04c2013c17704ae002401787eb00ba009a01ac0130012108409885410eca00e4029829b03720604283897d0012150413f8051006a010417d846512ed014e093867a80a313b420e837100f60142023c0130a821a3201cc29b0071010e19b87b08073004c098854109da25f402180090eca00e4156811b005e06cc37a8127078e0a7451a4043801212b4021848f0956118c0108030807300242a082270071006637a80138032049c00486d90026006409386788027004c27680190046132c08d893b0b5a1734286800904e20a740bb82d8802700640118127133e004a01cc97d036a13b420e8009055a034c08d8009053a00e40298027059a28b2009c4d1002500d601a80a88083261412f826104b600f4573838905b624dc0e940198a1a002413881b9003100fe0048270805f0a740bb835480570a740154019805e006433c402f8012006434b829d005d00f65718ae114c6297c131402f805e00f4110850d009609fc2108547083a13b40da897d007e0e84573816b02ee095c023850d001212b4025806d06ba081410e403f8a1a012c01e802f00321084015c00904fe064401f82210a8e25f4015898500821024030832d01a9018617d825b1416091c0d980f280af117c3324041930a03ba015c54712fa1074004802b08fe0d5201ec0090e520a7401e403f895a102412c80b505ae29ec2b88a7514e6113424c8145092a098a01ec50d009609fc01783f50012013420e897d007a0ed418e8b0701a6247c2d6801f0abe173428983db02a2023c083807d053603ca01ec009007e1434025829b04fe0024015803d06aa0624188848f00c900f612d80d3048d00be02080090db200f40048019008218e4286804b00ae013414381b5065213b420e842103020a6c03083a1078a2b9c18e816b04ae00bc02380a901be0db406c4061801200f400c80410c7214340258057009a0a1c0da832909da107403080630d2605ac125806784ae011a01ec0090032010431c850d009601341438057036a0ca4276841d0842060414d803d07420f14573816b04ae011c05480df06da27ac349404786e210244e98210807b18e421081810a1a0a2403086930812011c1c18a3f15c6010c01e84ba808f03c421084730196122425380470712037c1b6809501b1015e02080090e51010602684ed050e006421081810a1a002402086d100ce261402b83a115ce0c7457081b104e205dc117806880af002402b827080cf06d4276841d06e21434033807b8742014e004805304e1019e0da850d00a30024028827080ab10242b84041809a13b414380190842060428680090096010402a898500ce0e84573831d045e2b840d8817700d3093c53c851e80cf) (q (ReplayFast.packedGroup 5 0x2400c800d0de2004420e850700360a6c14e80be8037284c166833708120202008c01b0de1002e3d480e90de1000e0bc802300d61214110842706ea002400c80350022009c08d876b00e20cdc001800d04e205dc13f800b01f603f418085468017002c00e809f06bd009e01182210055008e01a8023004e021c2a34023804e017c01386d30046013436740238016009c36a86d30bea008c14b81790012006402d89ad089e1b2c256803b0d9a1afc13e892e804f003414d800904e205e44d6841d001200641418507063e000401e8011005e0ab405b800b06e20384204809b12ea058c1f7803305da009c07940338016021401b8038806300241068018805f002413880250032151c017800f12fa01dc01880d309b62442017c5070245009e01b89c8800f001c12080b8800f21f411c88768007036c000c0250012006405a829b053a0a5c0008003054211644b18495007e001c0fc81b7004e003c4be85d1003600ba003c03f0012000c22c8495016a258c1508001052e0a6c012800712fa151a003c009054200640138a1b000e08d410381e3048a013a018c02505f9000e0018001052e0a7414d8009016a003400c8025093e09c453d8547036a00c44c28a1b08ca07e40258057000e12ac247849312fa08d413183e7062a0cfc01982fd016500ce0118053076e132c16440318012000c000829d020e0062017c6f304fa1b0a013c041008e09141218933006200bc444400380b2002424a85bd03e2096c0de800d001212542558297004a151c0018a37073e015419b82988007096c1308009092a12ac23185bd052607c40008297053a0a6c05a800d1416000c573837d038e00cc013840907060084161824d05fe01e407b80d10c6d00ce02b80328007000c14e8293052e002412d8261092a12ac23181f10536003402a80270066142c069837d0f62274c209804913ae001418480bb00e900ce01281c7048e02da013c0090085000e14b800904b607c414d802506e20c9c1be81c7016d000603981ff053a0a6c00480010b7a000c01388a50486090444d40278012006401381db0482090c44a40278012006443b824506ed000e0128003036a151a001c00b001209c4166803303fe0034188829d053600f403080028003002405a8a7b001612440068311053a002405a829b03fe0004138803d00c2009c01982cd00072a5c182800312e9009e0ff830f00ae008c013830504ba06f2013c805100e1f82000c00904e207fc006830f053a0a6c004801900ba0184013837100020b3401181db01c5009e0058491001a0c44187830d001200f4013808104ba0514031803301ca2a5a031c1ff0379) (ReplayFast.packedGroup 4 0x1c00c8005002e002c14e829b0012000403f8002800300040184005800e006414d80090016000414e800f00320a6c004800501f200340088003800600ca008c2db00420cda007c00505f6005400d40038006003a003c0190016000400c829d053600240088013000d0046002801d002a007c008401d803a221411d88e4803b08f4122887c8037006c00e81eb106608f4420401d91c608f447b401b830a237200cc0db0017006401a80250036002c02283bf0dc61c5200cc019001d006e01a86e4803300d408180190a3a0e1c0164019820a1b9200ac25b0029004600888f6802700d4009825b002d004e00e8012802f00d40008050802b00640114005802e00bc01580270a3a2b84571801b000a033c00a4017821a00a4234849f004e00bc00b803515c100a628e802b000a2b8c067401b8a4a2b8c0144013801209ba008c245015d003e35382ef00261aec00785430021004e29480c10026006a00cc1d903a90026004801880670764509402f83b20cb2014c1d9005100ae0ec8a62804f0764532402383de006200ec1d904e1006e01280118d66002c3e684cd00221e543d480030cd6002c3e680090032045437840118f521bc4006801105de09fc08d812500161f344dc857b0f8900463d480030cd6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15059 : (runProg 6 (evenMask 217) (s15059,get4 s15059 0) p15059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6434,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u94 Z1141 94),(R u45 Z2339 45),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u65 Z227 65),(R Z7183 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1601,Z2628,(R Z4932 u12 12)⟩,⟨⟨Z455,Z7419,Z455,Z455⟩,Z1973,(R u109 Z3139 109),(R (R Z5218 u56 56) u120 120)⟩,⟨(R Z825 u78 78),Z2201,Z3633,(R Z5700 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6904,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1244,Z2435,Z4596⟩,⟨⟨Z289,(R Z7293 u16 16),Z289,Z289⟩,(R u49 (R u1 Z1688 1) 49),Z2754,(R (R (R Z5008 u12 12) u56 56) u120 120)⟩,⟨⟨(R u107 Z557 107),Z7628,(R u107 Z557 107),(R u107 Z557 107)⟩,Z2017,(R u128 (R u94 Z3199 94) 128),Z5305⟩,⟨(R Z934 u90 90),(R u107 Z2230 107),Z3713,(R Z5762 u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6930 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u28 (R u26 Z1321 26) 28),(R u113 Z2514 113),(R Z4753 u78 78)⟩,⟨⟨Z335,(R Z7321 u16 16),Z335,Z335⟩,(R u43 Z1789 43),(R u113 Z2928 113),(R Z5058 u78 78)⟩,⟨(R u109 Z659 109),Z2050,(R u128 Z3294 128),(R (R (R Z5414 u20 20) u56 56) u120 120)⟩,⟨Z1031,(R u60 (R u43 Z2250 43) 60),Z3830,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,Z6979,Z173,Z173⟩,(R u94 Z1501 94),(R u113 Z2553 113),(R (R (R Z4864 u32 32) u56 56) u120 120)⟩,⟨⟨Z382,(R Z7348 u16 16),Z382,Z382⟩,Z1888,(R (R Z2998 u90 90) u124 124),(R (R (R Z5144 u56 56) u78 78) u120 120)⟩,⟨Z764,Z2084,Z3454,(R (R Z5499 u56 56) u120 120)⟩,⟨Z1101,(R u109 Z2314 109),(R Z4004 u27 27),Z6186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6715 u16 16),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u23 Z1156 23),(R u109 Z2360 109),(R Z4492 u27 27)⟩,⟨⟨(R u65 Z237 65),Z7190,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1608,(R (R Z2675 u120 120) u124 124),(R (R Z4947 u12 12) u20 20)⟩,⟨⟨Z500,Z7430,Z500,Z500⟩,Z1983,(R u109 Z3150 109),(R (R (R Z5254 u27 27) u56 56) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2205,Z3654,(R Z5707 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6915,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1251 u87 87) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R Z297 u78 78),(R Z7299 u16 16),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1731,(R Z2781 u120 120),(R (R Z5019 u12 12) u32 32)⟩,⟨⟨Z602,Z7665,Z602,Z602⟩,Z2022,Z3211,(R (R (R Z5323 u20 20) u56 56) u120 120)⟩,⟨(R Z983 u87 87),(R u107 Z2235 107),Z3756,(R (R (R Z5779 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1408 u92 92),(R u113 Z2518 113),Z4802⟩,⟨⟨(R Z350 u87 87),(R Z7327 u16 16),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u107 Z1828 107),Z2946,(R (R Z5077 u20 20) u78 78)⟩,⟨(R Z665 u78 78),Z2056,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z5459⟩,⟨(R Z1040 u92 92),(R u107 Z2273 107),Z3868,(R (R Z5858 u56 56) u120 120)⟩⟩,⟨⟨⟨Z181,Z7031,Z181,Z181⟩,(R u94 Z1554 94),(R u113 Z2557 113),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z388,(R Z7373 u16 16),Z388,Z388⟩,(R u109 Z1918 109),(R u107 Z3041 107),(R Z5166 u78 78)⟩,⟨Z775,Z2093,Z3460,Z5508⟩,⟨Z1108,(R u109 Z2322 109),(R (R Z4076 u12 12) u27 27),(R Z6244 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6766 u16 16),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1162 23),(R u45 (R u43 Z2383 43) 45),(R Z4508 u27 27)⟩,⟨⟨Z261,Z7216,Z261,Z261⟩,Z1617,(R u113 Z2712 113),(R Z4955 u12 12)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z7484,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1989,(R (R Z3181 u30 30) u64 64),Z5267⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2214 43),Z3680,(R (R Z5739 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6920 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1293,(R u113 Z2506 113),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R u23 Z308 23),(R Z7303 u16 16),(R u23 Z308 23),(R u23 Z308 23)⟩,Z1770,(R Z2786 u120 120),(R (R (R Z5043 u12 12) u56 56) u120 120)⟩,⟨⟨(R Z614 u92 92),Z7815,(R Z614 u92 92),(R Z614 u92 92)⟩,Z2034,(R Z3236 u64 64),(R Z5371 u20 20)⟩,⟨Z1016,(R u107 Z2240 107),Z3761,(R (R Z5798 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6960,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1490 u30 30),(R u49 Z2525 49),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z354,(R Z7332 u16 16),Z354,Z354⟩,Z1853,(R u26 Z2965 26),(R (R (R (R Z5084 u20 20) u56 56) u78 78) u120 120)⟩,⟨(R (R Z695 u16 16) u30 30),Z2064,Z3351,Z5473⟩,⟨(R Z1090 u87 87),(R u45 Z2300 45),Z3876,(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨Z187,(R Z7056 u16 16),Z187,Z187⟩,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u49 Z2579 49),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨Z395,(R Z7381 u16 16),Z395,Z395⟩,Z1939,(R Z3047 u124 124),(R (R (R Z5183 u56 56) u78 78) u120 120)⟩,⟨Z810,(R u109 (R u107 Z2129 107) 109),Z3467,(R (R (R (R Z5668 u27 27) u32 32) u56 56) u120 120)⟩,⟨Z1128,(R u45 Z2330 45),(R (R (R Z4108 u12 12) u56 56) u120 120),Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6775 u16 16),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1204 23),(R u109 (R u107 Z2409 107) 109),(R Z4572 u32 32)⟩,⟨⟨Z276,Z7234,Z276,Z276⟩,(R u128 Z1660 128),(R u113 Z2719 113),(R Z4965 u12 12)⟩,⟨⟨(R u107 Z547 107),Z7576,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1993,(R u94 Z3191 94),(R (R Z5281 u56 56) u120 120)⟩,⟨(R Z930 u90 90),(R u107 Z2226 107),Z3691,(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6926 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 (R u26 Z1309 26) 28),(R u113 Z2510 113),(R Z4736 u12 12)⟩,⟨⟨Z328,(R Z7308 u16 16),Z328,Z328⟩,Z1779,(R (R Z2835 u87 87) u120 120),(R (R (R Z5052 u12 12) u56 56) u120 120)⟩,⟨(R u45 Z622 45),Z2044,(R u128 Z3246 128),(R (R (R Z5386 u20 20) u56 56) u120 120)⟩,⟨Z1022,(R u43 Z2244 43),Z3794,(R (R Z5828 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6969,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u94 Z1496 94),(R u113 Z2549 113),Z4854⟩,⟨⟨Z365,(R Z7338 u16 16),Z365,Z365⟩,Z1884,(R (R Z2994 u90 90) u124 124),(R (R (R Z5098 u56 56) u78 78) u120 120)⟩,⟨(R Z746 u16 16),Z2077,Z3393,(R (R Z5484 u56 56) u120 120)⟩,⟨Z1095,(R u45 Z2310 45),Z3881,Z6054⟩⟩,⟨⟨⟨Z191,(R Z7175 u16 16),Z191,Z191⟩,(R u23 Z1587 23),(R u113 Z2613 113),(R (R (R (R Z4917 u12 12) u56 56) u78 78) u120 120)⟩,⟨⟨Z405,(R Z7395 u16 16),Z405,Z405⟩,Z1965,(R u45 Z3115 45),(R (R (R Z5204 u20 20) u56 56) u120 120)⟩,⟨Z820,Z2175,Z3591,(R (R (R Z5689 u27 27) u56 56) u120 120)⟩,⟨(R u94 Z1132 94),(R u45 Z2335 45),(R (R (R Z4174 u56 56) u78 78) u120 120),Z6402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6442,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1144,(R u109 Z2356 109),(R Z4294 u20 20)⟩,⟨⟨(R u65 Z231 65),(R Z7184 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1602,(R (R Z2651 u20 20) u56 56),(R (R (R Z4933 u12 12) u56 56) u120 120)⟩,⟨⟨Z459,Z7421,Z459,Z459⟩,Z1976,(R u109 Z3141 109),Z5220⟩,⟨(R Z827 u78 78),Z2202,Z3635,(R Z5701 u27 27)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6905,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1248 u87 87),(R Z2457 u16 16),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R Z294 u78 78),(R Z7294 u16 16),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),(R Z2755 u56 56),(R Z5010 u12 12)⟩,⟨⟨(R u107 Z558 107),Z7630,(R u107 Z558 107),(R u107 Z558 107)⟩,Z2018,(R u128 (R u94 Z3200 94) 128),(R (R Z5308 u56 56) u120 120)⟩,⟨(R (R Z960 u20 20) u27 27),(R u107 Z2232 107),Z3715,(R (R (R Z5764 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6933,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u28 (R u26 Z1322 26) 28),(R u113 Z2515 113),(R (R (R Z4764 u56 56) u78 78) u120 120)⟩,⟨⟨Z341,(R Z7324 u16 16),Z341,Z341⟩,(R u107 Z1815 107),(R u113 Z2934 113),(R Z5068 u78 78)⟩,⟨(R u109 Z660 109),Z2051,(R u128 Z3300 128),(R Z5446 u27 27)⟩,⟨Z1034,(R u107 Z2269 107),Z3854,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,Z6980,Z175,Z175⟩,Z1518,(R u113 Z2554 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z383,(R Z7349 u16 16),Z383,Z383⟩,Z1889,Z2999,(R (R Z5149 u32 32) u78 78)⟩,⟨Z772,Z2086,Z3455,Z5502⟩,⟨Z1102,(R u109 Z2315 109),(R (R Z4036 u56 56) u120 120),(R Z6234 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6732 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u23 Z1157 23),(R u109 Z2361 109),(R Z4496 u27 27)⟩,⟨⟨(R u65 Z239 65),Z7191,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1610,(R (R Z2676 u120 120) u124 124),(R (R (R (R Z4948 u12 12) u20 20) u56 56) u120 120)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z7432,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1984,(R u109 Z3151 109),Z5263⟩,⟨(R u113 (R u65 Z866 65) 113),Z2206,Z3672,(R (R (R Z5713 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6917 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1253 u120 120),(R u128 Z2475 128),(R (R Z4678 u56 56) u120 120)⟩,⟨⟨(R Z298 u78 78),(R Z7300 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1742,(R Z2782 u120 120),(R (R (R Z5025 u12 12) u56 56) u120 120)⟩,⟨⟨Z609,Z7683,Z609,Z609⟩,Z2026,(R Z3232 u64 64),(R (R Z5358 u20 20) u27 27)⟩,⟨(R Z984 u87 87),(R u107 Z2236 107),Z3758,(R (R (R Z5784 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1409 u92 92),(R u113 Z2519 113),Z4804⟩,⟨⟨(R Z351 u87 87),(R Z7328 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1833,(R u60 Z2958 60),(R (R Z5079 u20 20) u78 78)⟩,⟨(R (R Z692 u16 16) u30 30),Z2058,(R u128 (R Z3313 u124 124) 128),(R (R Z5460 u56 56) u120 120)⟩,⟨(R Z1041 u92 92),(R u107 Z2275 107),Z3873,(R (R Z5859 u56 56) u120 120)⟩⟩,⟨⟨⟨Z184,(R Z7053 u16 16),Z184,Z184⟩,(R u94 Z1560 94),(R u113 Z2558 113),(R (R Z4894 u56 56) u120 120)⟩,⟨⟨Z389,(R Z7375 u16 16),Z389,Z389⟩,(R u109 Z1924 109),(R u107 Z3042 107),(R (R (R Z5168 u56 56) u78 78) u120 120)⟩,⟨Z776,(R Z2099 u120 120),Z3462,(R Z5658 u27 27)⟩,⟨Z1111,(R u109 Z2326 109),(R (R Z4084 u12 12) u32 32),(R Z6248 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6767 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1163 23),(R u45 (R u43 Z2393 43) 45),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z262,Z7223,Z262,Z262⟩,(R Z1622 u87 87),(R u113 Z2713 113),(R Z4958 u12 12)⟩,⟨⟨Z512,Z7567,Z512,Z512⟩,Z1990,(R (R Z3182 u30 30) u64 64),(R Z5271 u32 32)⟩,⟨Z883,(R u43 Z2223 43),Z3683,Z5741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6921 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1296,(R u113 Z2507 113),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z309,(R Z7304 u16 16),Z309,Z309⟩,Z1772,Z2787,(R (R (R Z5047 u12 12) u56 56) u120 120)⟩,⟨(R Z615 u92 92),Z2035,Z3237,(R (R (R (R Z5378 u20 20) u32 32) u56 56) u120 120)⟩,⟨Z1018,(R u107 Z2241 107),Z3762,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,Z6963,Z139,Z139⟩,(R u94 Z1493 94),(R u49 Z2528 49),Z4812⟩,⟨⟨Z356,(R Z7335 u16 16),Z356,Z356⟩,Z1859,Z2978,(R (R Z5086 u20 20) u78 78)⟩,⟨(R Z696 u30 30),Z2067,Z3357,Z5476⟩,⟨(R Z1091 u87 87),(R u45 Z2301 45),Z3878,Z5978⟩⟩,⟨⟨⟨Z188,(R Z7065 u16 16),Z188,Z188⟩,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u113 Z2602 113),Z4903⟩,⟨⟨Z400,(R Z7388 u16 16),Z400,Z400⟩,Z1943,(R u60 (R u28 Z3067 28) 60),(R Z5186 u78 78)⟩,⟨Z811,(R u109 (R u107 Z2139 107) 109),Z3496,(R (R Z5670 u27 27) u32 32)⟩,⟨(R u94 Z1129 94),(R u45 Z2331 45),(R Z4116 u12 12),Z6322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6777 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1238,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4574 u32 32) u56 56) u120 120)⟩,⟨⟨Z277,Z7236,Z277,Z277⟩,(R u128 (R u94 Z1666 94) 128),(R u113 Z2720 113),(R (R (R Z4992 u12 12) u27 27) u32 32)⟩,⟨⟨(R u107 Z548 107),Z7584,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1994,(R u128 Z3195 128),(R (R Z5288 u56 56) u120 120)⟩,⟨(R Z931 u90 90),(R u107 Z2227 107),Z3707,(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6927 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u26 Z1310 26) 28),(R u113 Z2511 113),(R Z4746 u12 12)⟩,⟨⟨Z330,(R Z7316 u16 16),Z330,Z330⟩,Z1780,(R (R Z2836 u87 87) u120 120),(R (R (R Z5053 u12 12) u56 56) u120 120)⟩,⟨(R u45 Z628 45),Z2046,Z3252,(R (R (R Z5399 u20 20) u56 56) u120 120)⟩,⟨Z1025,(R u60 (R u43 Z2245 43) 60),Z3799,(R (R Z5833 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6971,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u94 Z1497 94),(R u113 Z2550 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R Z375 u16 16),(R Z7339 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1885,(R (R Z2995 u90 90) u124 124),(R Z5101 u78 78)⟩,⟨(R Z747 u16 16),Z2079,Z3395,Z5487⟩,⟨Z1096,(R u45 Z2311 45),Z3882,Z6086⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7176 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1588,(R u113 Z2614 113),(R (R Z4919 u12 12) u78 78)⟩,⟨⟨(R u65 Z437 65),Z7411,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1967,(R u45 Z3121 45),Z5211⟩,⟨Z821,Z2176,Z3595,(R (R (R Z5694 u27 27) u56 56) u120 120)⟩,⟨(R u94 Z1138 94),(R u45 Z2336 45),(R (R (R Z4176 u56 56) u78 78) u120 120),Z6406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6466,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u23 Z1150 23),(R u109 Z2357 109),(R Z4480 u27 27)⟩,⟨⟨(R u65 Z232 65),(R Z7186 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1604,Z2664,(R (R Z4944 u12 12) u20 20)⟩,⟨⟨(R u26 Z478 26),Z7423,(R u26 Z478 26),(R u26 Z478 26)⟩,Z1979,(R u109 Z3143 109),Z5221⟩,⟨(R Z829 u78 78),Z2203,Z3639,(R (R (R Z5703 u27 27) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6906,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1249 u87 87) u120 120),(R (R Z2458 u16 16) u64 64),Z4624⟩,⟨⟨(R Z295 u78 78),(R Z7295 u16 16),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),Z2768,(R Z5011 u12 12)⟩,⟨⟨Z593,Z7639,Z593,Z593⟩,Z2020,(R u94 Z3202 94),(R (R Z5309 u56 56) u120 120)⟩,⟨Z970,(R u107 Z2233 107),Z3719,(R (R (R Z5770 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u26 Z1323 26) 28),(R u113 Z2516 113),(R Z4774 u32 32)⟩,⟨⟨(R Z347 u87 87),(R Z7325 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u107 Z1819 107),(R u113 Z2937 113),(R (R (R Z5069 u56 56) u78 78) u120 120)⟩,⟨(R u109 Z663 109),Z2053,(R u128 Z3306 128),(R Z5449 u27 27)⟩,⟨(R Z1036 u92 92),(R u107 Z2270 107),Z3861,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z6988,Z176,Z176⟩,(R u94 Z1547 94),(R u113 Z2555 113),(R (R Z4879 u56 56) u120 120)⟩,⟨⟨Z384,(R Z7351 u16 16),Z384,Z384⟩,Z1890,(R u60 (R u43 Z3005 43) 60),(R (R (R (R Z5153 u32 32) u56 56) u78 78) u120 120)⟩,⟨Z773,Z2088,Z3456,(R (R Z5504 u56 56) u120 120)⟩,⟨Z1105,(R u109 Z2316 109),Z4048,(R Z6236 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6764 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1159 23),(R u109 Z2363 109),(R (R (R Z4498 u27 27) u56 56) u120 120)⟩,⟨⟨Z244,Z7200,Z244,Z244⟩,Z1611,(R u49 Z2688 49),(R (R Z4950 u12 12) u20 20)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z7440,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1985,Z3158,(R (R Z5264 u56 56) u120 120)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2212 43),Z3675,Z5727⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6918 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1254,(R u128 Z2477 128),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R Z299 u78 78),(R Z7301 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1754,(R Z2784 u120 120),(R (R (R Z5032 u12 12) u56 56) u120 120)⟩,⟨⟨(R Z612 u92 92),Z7685,(R Z612 u92 92),(R Z612 u92 92)⟩,Z2028,(R Z3234 u64 64),(R (R (R (R Z5359 u20 20) u27 27) u56 56) u120 120)⟩,⟨(R Z985 u87 87),(R u107 Z2238 107),Z3759,(R (R (R Z5785 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1411 u92 92),(R u113 Z2521 113),Z4805⟩,⟨⟨(R Z352 u87 87),(R Z7329 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1849,(R u60 (R u26 Z2959 26) 60),(R (R Z5080 u20 20) u78 78)⟩,⟨(R Z693 u16 16),Z2060,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z5463⟩,⟨(R u23 Z1044 23),(R u107 Z2277 107),Z3874,(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,(R Z7054 u16 16),Z185,Z185⟩,(R u94 (R (R Z1566 u78 78) u90 90) 94),Z2574,Z4896⟩,⟨⟨Z391,(R Z7378 u16 16),Z391,Z391⟩,(R u109 Z1925 109),(R u107 Z3044 107),(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨Z808,(R Z2101 u120 120),Z3464,(R (R (R Z5659 u27 27) u56 56) u120 120)⟩,⟨Z1114,(R u109 Z2327 109),(R Z4092 u12 12),(R Z6265 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6773 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1165 23),(R u45 (R u43 Z2394 43) 45),(R Z4560 u32 32)⟩,⟨⟨Z263,Z7225,Z263,Z263⟩,(R u94 Z1653 94),(R u113 Z2714 113),(R Z4961 u12 12)⟩,⟨⟨(R u107 Z542 107),Z7570,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1991,(R (R Z3184 u30 30) u64 64),(R (R (R Z5273 u32 32) u56 56) u120 120)⟩,⟨(R Z906 u20 20),(R u43 Z2224 43),Z3684,(R (R Z5743 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6924 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1304 u90 90),(R u113 Z2508 113),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R u23 Z310 23),(R Z7305 u16 16),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1774,(R u23 Z2807 23),(R Z5049 u12 12)⟩,⟨(R Z616 u92 92),Z2041,(R u128 Z3238 128),(R (R Z5380 u20 20) u32 32)⟩,⟨Z1019,Z2242,Z3763,(R (R Z5819 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6967,Z141,Z141⟩,(R u94 Z1494 94),(R u49 Z2529 49),(R (R (R Z4845 u27 27) u56 56) u120 120)⟩,⟨⟨Z359,(R Z7336 u16 16),Z359,Z359⟩,Z1867,Z2989,(R (R Z5087 u20 20) u78 78)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z2070 u56 56),Z3359,(R (R Z5477 u56 56) u120 120)⟩,⟨Z1093,(R u45 Z2307 45),Z3879,(R Z6037 u16 16)⟩⟩,⟨⟨⟨Z189,(R Z7066 u16 16),Z189,Z189⟩,Z1572,(R u113 Z2604 113),(R (R Z4906 u12 12) u78 78)⟩,⟨⟨Z401,(R Z7390 u16 16),Z401,Z401⟩,Z1955,Z3105,(R (R (R Z5188 u56 56) u78 78) u120 120)⟩,⟨Z812,(R u109 (R u107 Z2140 107) 109),Z3498,(R (R (R Z5676 u27 27) u56 56) u120 120)⟩,⟨(R u94 Z1130 94),(R u45 Z2332 45),(R (R Z4126 u20 20) u78 78),Z6342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6885 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1239,(R u109 (R u107 Z2420 107) 109),(R (R (R Z4576 u32 32) u56 56) u120 120)⟩,⟨⟨Z285,Z7244,Z285,Z285⟩,(R u128 (R u94 Z1667 94) 128),(R u113 Z2726 113),(R (R (R (R Z4998 u12 12) u27 27) u56 56) u120 120)⟩,⟨⟨(R u107 Z551 107),Z7586,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1995,(R u128 (R u94 Z3197 94) 128),(R (R Z5294 u56 56) u120 120)⟩,⟨Z932,(R u107 Z2228 107),Z3708,Z5752⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6928 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R u26 Z1311 26) 28),(R u113 Z2512 113),(R (R (R Z4747 u12 12) u56 56) u120 120)⟩,⟨⟨Z331,(R Z7318 u16 16),Z331,Z331⟩,Z1781,(R (R Z2837 u87 87) u120 120),(R Z5056 u12 12)⟩,⟨(R u45 Z634 45),Z2048,Z3263,(R Z5410 u20 20)⟩,⟨Z1027,(R u43 Z2247 43),Z3800,(R (R Z5834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z6974,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,(R u94 Z1498 94),(R u113 Z2551 113),Z4857⟩,⟨⟨(R Z377 u16 16),(R Z7341 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1886,(R (R Z2996 u90 90) u124 124),(R (R Z5127 u27 27) u78 78)⟩,⟨(R Z748 u16 16),Z2080,Z3451,(R (R Z5490 u56 56) u120 120)⟩,⟨Z1098,(R u45 Z2312 45),Z3884,Z6174⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7177 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1592 23),(R u113 Z2616 113),(R Z4922 u12 12)⟩,⟨⟨(R u65 Z440 65),Z7412,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1968,(R u109 Z3134 109),Z5214⟩,⟨Z822,Z2178,Z3613,(R Z5696 u27 27)⟩,⟨(R u94 Z1139 94),(R u45 Z2337 45),(R Z4190 u20 20),Z6422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6486,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u23 Z1152 23),(R u109 Z2358 109),(R Z4484 u27 27)⟩,⟨⟨(R u65 Z233 65),Z7189,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1605,Z2670,(R (R Z4946 u12 12) u20 20)⟩,⟨⟨Z489,Z7426,Z489,Z489⟩,Z1982,(R u109 Z3147 109),(R Z5247 u27 27)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2204,Z3641,(R (R (R Z5704 u27 27) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6913,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1250 u87 87) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨Z296,(R Z7296 u16 16),Z296,Z296⟩,(R u113 (R u65 Z1723 65) 113),Z2777,(R (R (R (R Z5017 u12 12) u32 32) u56 56) u120 120)⟩,⟨⟨Z596,Z7641,Z596,Z596⟩,Z2021,(R u94 Z3203 94),Z5312⟩,⟨Z971,(R u107 Z2234 107),Z3733,(R (R (R Z5775 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1407 u92 92),(R u113 Z2517 113),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R Z349 u87 87),(R Z7326 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u107 Z1827 107),Z2942,(R (R (R Z5076 u20 20) u27 27) u78 78)⟩,⟨(R u109 Z664 109),Z2054,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R (R Z5450 u27 27) u56 56) u120 120)⟩,⟨(R Z1037 u92 92),(R u107 Z2272 107),Z3866,Z5855⟩⟩,⟨⟨⟨Z178,Z7024,Z178,Z178⟩,(R u94 Z1549 94),(R u113 Z2556 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z386,(R Z7372 u16 16),Z386,Z386⟩,(R u45 Z1892 45),(R u107 Z3037 107),(R (R (R Z5161 u56 56) u78 78) u120 120)⟩,⟨Z774,Z2090,Z3458,(R (R Z5505 u56 56) u120 120)⟩,⟨Z1107,(R u109 Z2317 109),(R (R Z4052 u12 12) u78 78),(R Z6242 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6765 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1160 23),(R Z2381 u78 78),(R (R (R Z4500 u27 27) u56 56) u120 120)⟩,⟨⟨Z247,Z7215,Z247,Z247⟩,Z1614,(R u113 Z2708 113),(R (R Z4954 u12 12) u27 27)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z7442,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1988,(R (R Z3180 u30 30) u64 64),Z5266⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2213 43),Z3677,(R (R Z5728 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6919 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1292,Z2483,Z4688⟩,⟨⟨Z300,(R Z7302 u16 16),Z300,Z300⟩,Z1768,Z2785,(R (R (R Z5038 u12 12) u56 56) u120 120)⟩,⟨⟨Z613,Z7799,Z613,Z613⟩,Z2032,(R Z3235 u64 64),(R Z5368 u20 20)⟩,⟨(R Z988 u87 87),(R u107 Z2239 107),Z3760,(R (R Z5792 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1489 u30 30),(R u49 Z2523 49),Z4808⟩,⟨⟨Z353,(R Z7330 u16 16),Z353,Z353⟩,Z1850,(R u60 (R u26 Z2962 26) 60),(R (R Z5083 u20 20) u78 78)⟩,⟨(R (R Z694 u16 16) u30 30),Z2062,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R (R Z5469 u32 32) u56 56) u120 120)⟩,⟨(R Z1089 u87 87),(R u45 Z2299 45),Z3875,(R (R Z5865 u56 56) u120 120)⟩⟩,⟨⟨⟨Z186,(R Z7055 u16 16),Z186,Z186⟩,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u49 Z2576 49),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨Z392,(R Z7379 u16 16),Z392,Z392⟩,(R u109 Z1931 109),(R u107 Z3045 107),(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨Z809,(R u45 (R u43 Z2103 43) 45),Z3465,(R (R Z5663 u27 27) u32 32)⟩,⟨(R u94 Z1126 94),(R u109 Z2328 109),(R Z4100 u12 12),(R Z6278 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6774 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u23 Z1167 23),(R u45 (R u43 Z2395 43) 45),(R Z4568 u32 32)⟩,⟨⟨Z267,Z7227,Z267,Z267⟩,(R u128 (R u94 Z1655 94) 128),(R u113 Z2718 113),(R (R (R Z4962 u12 12) u56 56) u120 120)⟩,⟨⟨(R u107 Z545 107),Z7574,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1992,(R u128 (R u94 Z3188 94) 128),(R Z5275 u32 32)⟩,⟨Z921,(R u43 Z2225 43),Z3688,Z5745⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6925 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1305 u90 90),(R u113 Z2509 113),(R (R Z4735 u12 12) u20 20)⟩,⟨⟨(R u23 Z320 23),(R Z7307 u16 16),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1775,(R Z2834 u120 120),(R Z5050 u12 12)⟩,⟨(R Z617 u92 92),Z2043,(R u128 Z3241 128),(R Z5382 u20 20)⟩,⟨Z1021,(R u43 Z2243 43),Z3793,(R (R Z5824 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6968,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u94 Z1495 94),(R u49 Z2532 49),(R Z4847 u27 27)⟩,⟨⟨Z360,(R Z7337 u16 16),Z360,Z360⟩,Z1870,(R Z2993 u124 124),(R Z5091 u78 78)⟩,⟨Z724,Z2076,Z3392,Z5483⟩,⟨(R Z1094 u87 87),(R u45 Z2309 45),Z3880,Z6050⟩⟩,⟨⟨⟨Z190,(R Z7173 u16 16),Z190,Z190⟩,(R u23 Z1586 23),(R u113 Z2605 113),(R (R Z4915 u12 12) u78 78)⟩,⟨⟨Z403,(R Z7393 u16 16),Z403,Z403⟩,Z1962,(R u45 Z3108 45),(R (R (R Z5189 u56 56) u78 78) u120 120)⟩,⟨Z813,(R u109 (R u107 Z2141 107) 109),Z3589,(R (R (R Z5683 u27 27) u56 56) u120 120)⟩,⟨Z1131,(R u45 Z2333 45),(R (R Z4152 u32 32) u78 78),Z6350⟩⟩⟩,⟨⟨⟨⟨Z35,Z6902,Z35,Z35⟩,Z1241,(R u109 (R u107 Z2421 107) 109),Z4592⟩,⟨⟨Z286,Z7246,Z286,Z286⟩,(R u128 Z1671 128),Z2734,(R Z5007 u12 12)⟩,⟨⟨(R u107 Z554 107),Z7610,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1996,(R u128 Z3198 128),(R (R Z5299 u56 56) u120 120)⟩,⟨(R Z933 u90 90),(R u107 Z2229 107),Z3710,(R (R (R Z5757 u32 32) u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z6929 u16 16),Z87,Z87⟩,(R u26 Z1317 26),(R u113 Z2513 113),(R Z4749 u12 12)⟩,⟨⟨Z333,(R Z7320 u16 16),Z333,Z333⟩,Z1782,(R (R Z2838 u87 87) u120 120),(R (R Z5057 u20 20) u78 78)⟩,⟨(R u109 Z657 109),Z2049,(R u128 Z3293 128),(R (R (R Z5413 u20 20) u56 56) u120 120)⟩,⟨Z1028,(R u60 (R u43 Z2248 43) 60),Z3816,(R (R Z5839 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z6978,Z172,Z172⟩,(R u94 Z1500 94),(R u113 Z2552 113),(R Z4860 u32 32)⟩,⟨⟨Z380,(R Z7345 u16 16),Z380,Z380⟩,Z1887,(R Z2997 u90 90),(R (R (R (R Z5134 u27 27) u56 56) u78 78) u120 120)⟩,⟨(R Z749 u16 16),Z2082,Z3452,(R (R Z5495 u56 56) u120 120)⟩,⟨Z1099,(R u109 Z2313 109),Z3885,Z6182⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7180 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1599,(R u113 Z2617 113),(R Z4926 u12 12)⟩,⟨⟨(R u65 Z449 65),Z7415,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1972,(R u109 Z3137 109),Z5217⟩,⟨Z823,Z2200,Z3620,(R (R (R Z5698 u27 27) u56 56) u120 120)⟩,⟨Z1140,(R u45 Z2338 45),(R Z4208 u27 27),Z6430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15059 ok15059)
