import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 114362363281476) (lf 57349)) (node (lf 26940786647049) (lf 900818886352863248) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 109962437656616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 936836692819181580) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 774702703892070424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 138550545711156) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 792721505279934484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090457605750796) (lf 864780749256523806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412501) (lf 11543085084) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 9371873836529263165504) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 11946688562) (lf 16980599019) (lf 16980599019))) (node (node (lf 86871821664394) (lf 954873085252239432) (lf 86871821664394) (lf 86871821664394)) (node (lf 581699) (lf 6641602572536254922782) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 7010429355525432049672) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8560226090190170095654) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 105558217064464) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532684431) (lf 8855337967672552390696) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 8707628891700623392780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 107214463729680) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 131951596797976) (lf 16040419495) (lf 16040419495)) (node (lf 1777875) (lf 9372026952319524274228) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 846774596413046804) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228276263) (lf 13422362652) (lf 4228276263) (lf 4228276263)) (node (lf 15101305045) (lf 1080977167783411788) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 15570567272) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191075032088930599054) (lf 10200743952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026937276495052932) (lf 8855247890182446678046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 846766899026231304) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 129753781469226) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1080977167783411728) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 105564659515436) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1071960074803331084) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136398098442) (lf 878307490654584856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605713) (lf 9371873814539030609944) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288969) (lf 15033172044) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 792723705108496420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080579607) (lf 12886237248) (lf 2080579607) (lf 2080579607)) (node (lf 139100905971885) (lf 109956263641116) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 14161182740) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 123151744991248) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 8265006123018195828766) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8560090965708674318344) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178801) (lf 129754184122416) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 6641539518842936737816) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955422773448) (lf 1144008871808434220) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946225) (lf 792721504877281294) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 107215269134364) (lf 10671480971) (lf 10671480971)) (node (lf 12953460905) (lf 954849988058529820) (lf 12953460905) (lf 12953460905)) (node (lf 761883) (lf 139654083887216) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 1044928582776586282) (lf 2023667) (lf 2023667))) (node (node (lf 10268893333) (lf 16912449603) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 1008922871206674460) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 8560226089090658467876) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 864783491727163408) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906121) (lf 8265096195010743402526) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 846754804666581004) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 13154877508) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 129757942218856) (lf 1106053)) (node (lf 97318121824421) (lf 1135006070465789968) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939107644646129676) (lf 131952670539816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 1098966279404814348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261243017) (lf 3506559) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879669927) (lf 9371720692151699734552) (lf 11879669927) (lf 11879669927)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 1062937482922655764) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 954852741804097566) (lf 10134659219) (lf 10134659219)) (node (lf 12148170917) (lf 954857684640038940) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956932425629850) (lf 9371900858127027437632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 127555966599272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654468620) (lf 138551552344140) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 7600833264370896437278) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 96768432144426) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 1135012667535654928) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125265038) (lf 8855364989270316662824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399415980) (lf 7674638245168773726220) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476885643) (lf 107215269134352) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 864774696439644184) (lf 12819161231) (lf 12819161231)) (node (lf 2023635) (lf 113262583201856) (lf 2023635) (lf 2023635)) (node (lf 64329148440629) (lf 1062952876085444628) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108257235091) (lf 954870334929666092) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953493673) (lf 15033171996) (lf 12953493673) (lf 12953493673)) (node (lf 778319) (lf 1135039055815114828) (lf 778319) (lf 778319)) (node (lf 14093884496544902529118) (lf 16375873652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 1008889885857349648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528711) (lf 109961766567966) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 97868346441776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 774702701744455704) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 116559775957036) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 104463000387596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9463480452) (lf 1080971123154092056) (lf 9463480452) (lf 9463480452)) (node (lf 62126769446953) (lf 9371954879332323426328) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368585) (lf 116562057658446) (lf 14564368585) (lf 14564368585)) (node (lf 16443547861) (lf 1062939682751217700) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 1335372) (lf 10671562903) (lf 10671562903)) (node (lf 138551150149804) (lf 1080973869248479260) (lf 138551150149804) (lf 138551150149804)) (node (lf 8302034753247350751392) (lf 116011094540324) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 97867541135396) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 774706000279355408) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 7822320294045380313118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145191) (lf 1098981672299167752) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 7674701316454277955634) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 8264852997332330070040) (lf 103915728511141) (lf 103915728511141)) (node (lf 696403) (lf 8855392013067104190508) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 846766899428884494) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394254614662) (lf 116559171977244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030833321) (lf 810740295393411100) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007691) (lf 7822320312737077985344) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 801737501433020464) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 17046683715) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 1144037459110920220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 7231754255613330292744) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 129753378816036) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 1080956277062172688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262138234951729288) (lf 8855446048566051340318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 6493920523659648335884) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 1099008064067895404) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 622608) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 7600923341861002149928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 846766899294666764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7379454317793297612932) (lf 10938974224) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243175) (lf 9297969744653746339864) (lf 12819243175) (lf 12819243175)) (node (lf 974937) (lf 9371810779537410097204) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 90169885884436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1080953531370700830) (lf 12013756563) (lf 12013756563)) (node (lf 12685058197) (lf 12080021532) (lf 12685058197) (lf 12685058197)) (node (lf 8389402717) (lf 9298239982621621616704) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 1540256) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 9371720695450234617886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 792721504474628104) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 882808892466692138) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 1342096881098178570) (lf 1008916274136809488) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53331750412365) (lf 7379508371979579588652) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 846774595876175884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740957921293) (lf 131954482479120) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731369638) (lf 8855301930079440338968) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023623) (lf 138551351017536) (lf 2023623) (lf 2023623)) (node (lf 13724904574675183108148) (lf 9002866873271107174420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 1144021519279570988) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482905) (lf 900825483422728220) (lf 1482905) (lf 1482905)) (node (lf 1827023) (lf 8855446078252865290324) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454617) (lf 92361661317136) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 123155906297886) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 1044938479454978096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 900803493189877784) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843385361) (lf 139649520484396) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718443) (lf 114358605185036) (lf 17114718443) (lf 17114718443))) (node (node (lf 11543879812) (lf 107213926793244) (lf 11543879812) (lf 11543879812)) (node (lf 11216124835161333661736) (lf 756691601501437980) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1843417) (lf 123159530176596) (lf 1843417) (lf 1843417)) (node (lf 139104664461493) (lf 792724804620124198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 14228414548) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 116553870311452) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 116011094638640) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1062952877159186468) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 900806791724777488) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 1008893184392658974) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 104462731952136) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 134152364916786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304812916909) (lf 6641584554839210524696) (lf 130304812916909) (lf 130304812916909)) (node (lf 1990867) (lf 9298239971626505338924) (lf 1990867) (lf 1990867)) (node (lf 111225344864161882050265136) (lf 7674638246268285353998) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 26939175854089) (lf 131954482479132) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920812058490978322) (lf 92364077334556) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827037) (lf 927847081589702720) (lf 1827037) (lf 1827037)) (node (lf 1908953) (lf 936845490254381104) (lf 1908953) (lf 1908953))) (node (node (lf 14563877001) (lf 105564055633984) (lf 14563877001) (lf 14563877001)) (node (lf 12953575601) (lf 6641584558137745408030) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 6493893499862860808200) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8560081975002093977638) (lf 3375377) (lf 3375377))) (node (node (lf 1035920284480454790) (lf 900814488306286608) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 9372026940224896368670) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 9002893917958615629886) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 16107044880) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644899552838074382) (lf 9298023796645367906344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 846767998806310924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 89620801110032) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 10201169944) (lf 16040583345) (lf 16040583345)) (node (lf 974919) (lf 1080962874132234292) (lf 974919) (lf 974919)) (node (lf 111830139851395719213236274) (lf 93468420816916) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29139004497941) (lf 1144003926154002462) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154581) (lf 927840484519739420) (lf 16443154581) (lf 16443154581)) (node (lf 6241820701) (lf 1080973869248512072) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 1062957274937262148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282391) (lf 83564762955792) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026937276696404162) (lf 810734799445983262) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 1062937482117349384) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 1098981674580869162) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 123151745384464) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523123217) (lf 8264952087519248678956) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503521126143666995278) (lf 882808890453426188) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42334217805837) (lf 107212584484888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 138551887888456) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 129752305074196) (lf 16443662549) (lf 16443662549))) (node (node (lf 954862087250813074) (lf 927840490224205876) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565197238424) (lf 1008911876090232860) (lf 105565197238424) (lf 105565197238424)) (node (lf 12986944728738600517712) (lf 950367282642059272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 8707628904894762926116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123158188531870) (lf 105557411463184) (lf 123158188531870) (lf 123158188531870)) (node (lf 8486430125394151096454) (lf 7379562407478526738462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 8560081958509419560968) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 9002866888664269963312) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511147) (lf 1080947480969052184) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353743) (lf 927836086473424940) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 130851279847436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961376916589078724614) (lf 1335324) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91882494649641645356941328) (lf 864777994168942620) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777817) (lf 131956428636256) (lf 1777817) (lf 1777817)) (node (lf 8523800691) (lf 792727003643379754) (lf 8523800691) (lf 8523800691))) (node (node (lf 1261056275853262856) (lf 16107462768) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 17114341567) (lf 139646433067036) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1827004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 7674701308757696561188) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 1080950779503951888) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 7822347315643144585246) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 114358336749576) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 1062953978281427006) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 8264898033328603856920) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 113261777895476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 12617629710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 10603487262) (lf 44531361882121) (lf 44531361882121)) (node (lf 133052920774802) (lf 1080956277062172700) (lf 133052920774802) (lf 133052920774802)) (node (lf 1810587) (lf 1144019866924712000) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 1098975076840013872) (lf 8523833459) (lf 8523833459))) (node (node (lf 1946378259) (lf 954868679756505152) (lf 1946378259) (lf 1946378259)) (node (lf 106115557105825) (lf 8264898036627138740254) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726437) (lf 6124985639985762959368) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1044938478783889446) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 1135001672419213328) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 810740297004122152) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 792721504743063564) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 129755123646526) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 129755526299716) (lf 90117)) (node (lf 57727649128485) (lf 98961147199504) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 113260972589096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 1044923083876270092) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486540) (lf 7600833261072361553944) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704470204565) (lf 139650057355316) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 103364831641620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389090457605750792) (lf 878307491057238046) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 900814488306286620) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 8265096213702441074752) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 104466222415934) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279038238836817932) (lf 1135017070347386952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 129753513033766) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 927847081589604368) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 927833887450169384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 93467883945996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 1335312) (lf 11476770955) (lf 11476770955)) (node (lf 12819193999) (lf 138548666662936) (lf 12819193999) (lf 12819193999)) (node (lf 1777863) (lf 9372080995515052818484) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 7010564470111323176980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 900827139132686376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1396180759832051734) (lf 622620) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 16980386013) (lf 1135020364117164108) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1099008062188847212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140627843104918) (lf 864774695634010128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9297969747952281223198) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7010501413119470108680) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 134151828045866) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1080987063388209168) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 109962706092076) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1098981672567603212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000834017453136196747268) (lf 900827138058944536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 8855392002071987912728) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 16107044940) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 103365100175396) (lf 16980549861) (lf 16980549861))) (node (node (lf 204823) (lf 12885450816) (lf 204823) (lf 204823)) (node (lf 105565801316524) (lf 927851479636181020) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709890896033) (lf 116009483894820) (lf 123709890896033) (lf 123709890896033)) (node (lf 3187075) (lf 96768029491236) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 131948911755280) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 8855301933377975222302) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 855787292420718600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211569) (lf 134152230699056) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 86871619387416) (lf 130303739125925) (lf 130303739125925)) (node (lf 131956429430990) (lf 7822347323339725979692) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856913489) (lf 103364831592462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 109964249595932) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 1008893184392282140) (lf 16174686377) (lf 16174686377)) (node (lf 680011) (lf 139654889193596) (lf 680011) (lf 680011)) (node (lf 2089207) (lf 1062942981286101034) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 16913031292) (lf 10805780631) (lf 10805780631)) (node (lf 175926223028272) (lf 1080980466318344220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 720652915320127496) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 8707800041680603316260) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436549) (lf 92364077334544) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769540) (lf 8855392005370522796062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 7674485122781442850828) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 13960183888) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 130857722298476) (lf 1138821)) (node (lf 11342766245) (lf 1144013269854748688) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 138549740404776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 10738565132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 756688309476966532) (lf 3539327) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819243179) (lf 98966247473176) (lf 12819243179) (lf 12819243179)) (node (lf 9002984002601856041108) (lf 8265006135112823734324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 10738630676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 954870333990141982) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 1080958476085461020) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810525) (lf 8855446067257749012544) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756268) (lf 129754989854828) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478164980977407000588) (lf 139648916504652) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 7822194193255813709854) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 738678308946083848) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 846774597889441834) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 15637815465) (lf 1144019866924613648) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092016033906830) (lf 8265096200508301541416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598572) (lf 8707655913298387664908) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 109964249595920) (lf 13624500363) (lf 13624500363)) (node (lf 16040583335) (lf 7600923333064909127704) (lf 16040583335) (lf 16040583335)) (node (lf 1728663) (lf 116561118134336) (lf 1728663) (lf 1728663)) (node (lf 68727329300533) (lf 1098981673104474132) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283283) (lf 1080958479508570156) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953493657) (lf 16107044892) (lf 12953493657) (lf 12953493657)) (node (lf 1040479) (lf 1144046255204073548) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 6494001601647080685604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910169) (lf 1080947480969019408) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 10603823134) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 6494001586253917896712) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 855787295105073200) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 810731499300290584) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418129) (lf 123156845821996) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 7674728317161321299980) (lf 17114734831) (lf 17114734831))) (node (node (lf 94567463469188) (lf 1144021517937393688) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695639569) (lf 9298239960631389061144) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777877) (lf 131955220676686) (lf 1777877) (lf 1777877)) (node (lf 16443547829) (lf 1071946882005975076) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 1597516) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898681516) (lf 1135017065582231580) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1013431976714764448) (lf 950373881590972452) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 855787294299766820) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 810734797835190288) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 9298059819944828796958) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 12617580552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227955) (lf 9002866889763781591090) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 8855148807692109463576) (lf 97318390243469) (lf 97318390243469)) (node (lf 942163) (lf 9371900847131911159852) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 846767998940528654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9346855575561) (lf 116561319460892) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607917) (lf 11274616860) (lf 132504104607917) (lf 132504104607917)) (node (lf 614427) (lf 8855337980866691924032) (lf 614427) (lf 614427)) (node (lf 2023657) (lf 103365905481776) (lf 2023657) (lf 2023657))) (node (node (lf 10268876937) (lf 17047249022) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028272) (lf 1135039055815114780) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 7674476113383164837896) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 134151425392676) (lf 3211535) (lf 3211535))) (node (node (lf 8412526037914533249156) (lf 1134999473395925008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769480) (lf 9298167906335885885470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 846758103201513484) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 15839232108) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 13825064976) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 7822284270745919422504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 7010501415318493364236) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 900812294652502150) (lf 4496523280) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879637135) (lf 9371756720948718764056) (lf 11879637135) (lf 11879637135)) (node (lf 729111) (lf 900818886621462580) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 846767999343181844) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 1080971123556745246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220149) (lf 864790088797028380) (lf 16443220149) (lf 16443220149)) (node (lf 6510321693) (lf 9372026958916594040896) (lf 6510321693) (lf 6510321693)) (node (lf 1711436585663037532) (lf 1098982773421408318) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777399830) (lf 1135030264486920288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 98966650126366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 103364831543304) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 936852087995236394) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966025822242) (lf 1080973869248479248) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 62127843434573) (lf 810742496027377708) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324303) (lf 7010564465713276665868) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143965709) (lf 138551552344080) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953479747289230) (lf 9298023787849274884120) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1630359) (lf 139650862661696) (lf 1630359) (lf 1630359)) (node (lf 112434676543674628493180980) (lf 104463537258516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283269) (lf 12080930868) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581225) (lf 105558217064476) (lf 1581225) (lf 1581225)) (node (lf 2089183) (lf 9372026969911710318676) (lf 2089183) (lf 2089183)) (node (lf 140204578889967) (lf 91270471270436) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105563922088088) (lf 94560953008144) (lf 105563922088088) (lf 105563922088088)) (node (lf 15503794375) (lf 131951999451166) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 1062952877964492848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 83567984214040) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192721) (lf 900814488574951468) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 127552744914956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 98966985670684) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 774706000279355420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272217) (lf 131955623329876) (lf 15101272217) (lf 15101272217)) (node (lf 139104664330421) (lf 103365234393126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956063) (lf 123151745384476) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 950373882530496562) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 1098981674178215972) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 86866519113744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 1080950779504328734) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 7674728314962298044424) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 882809993186279486) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 92369177608216) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 9372026947921477763116) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 96766553096206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44531361898505) (lf 138551552344092) (lf 44531361898505) (lf 44531361898505)) (node (lf 98968060313746) (lf 927833887449874460) (lf 98968060313746) (lf 98968060313746)) (node (lf 1810643) (lf 1008911876090331200) (lf 1810643) (lf 1810643)) (node (lf 135256306680024) (lf 1044931881311469616) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7969714099905612644488) (lf 105558217089088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575585) (lf 92369580261406) (lf 12953575585) (lf 12953575585)) (node (lf 1597603) (lf 846754804398145544) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 96768163708966) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 94563100622864) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 9372080983420424912926) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 738678309214519308) (lf 15906726059) (lf 15906726059)) (node (lf 3408201) (lf 107764890763326) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 16912449552) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 9371810772940340330536) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 91268860657676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 86865915133968) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 113259898847256) (lf 16040468623) (lf 16040468623)) (node (lf 581655) (lf 1135006070465986612) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 846773496901402644) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 11275624488) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1008905279020367900) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 8855392028460266979400) (lf 8389369933) (lf 8389369933)) (node (lf 139104127525053) (lf 13154648132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282383) (lf 711652306021711888) (lf 105014166282383) (lf 105014166282383)) (node (lf 954873085387358340) (lf 7600869293167915466782) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 10738532360) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 12617859114) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 131948912148496) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 8855247897879028072492) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584176538450182222) (lf 936852085981970444) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 80999653353768227677749252) (lf 878294296514854936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1008889885857775640) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 139651399532616) (lf 6510288981) (lf 6510288981)) (node (lf 16443662517) (lf 134150351650836) (lf 16443662517) (lf 16443662517))) (node (node (lf 954862087049461892) (lf 1008913530995081268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115557138605) (lf 1080969471201902620) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 116009215295500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 93469494558756) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1008911880453079192) (lf 109955994845200) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 864777994974527518) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 96766150443016) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 104465416306736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 1134990677302804504) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 954857684640301100) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 134149814779916) (lf 1974385) (lf 1974385))) (node (node (lf 9961593089371192508422) (lf 548892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 900806791724777500) (lf 11879686313) (lf 11879686313)) (node (lf 761939) (lf 138553498501216) (lf 761939) (lf 761939)) (node (lf 974963) (lf 801734202898137130) (lf 974963) (lf 974963))) (node (node (lf 1261056275853246472) (lf 16107724912) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117023) (lf 1008919572671741980) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 14161576004) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002866882067200196644) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 1134993975837704208) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668971721) (lf 8855364983772758523934) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145129) (lf 129751499767816) (lf 16175145129) (lf 16175145129)) (node (lf 3473729) (lf 12752224318) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884109) (lf 9371702677753190219800) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 116560312827956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 7674728318260832927758) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398541) (lf 10940039198) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 1134999473395925020) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 7822347334334842257472) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 11812470832) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946378251) (lf 954870336271843392) (lf 1946378251) (lf 1946378251)) (node (lf 12953460897) (lf 8855193846986918133790) (lf 12953460897) (lf 12953460897)) (node (lf 7852597349) (lf 6493920521460625080328) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 1098981674312433702) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663433) (lf 1144008871808172048) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8264952085320225423400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 103364831576076) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 130854635290686) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 129756331606096) (lf 90119)) (node (lf 57727112224777) (lf 1008905279020367888) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 116559507521576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 1062937482385784844) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79791760605869320014209028) (lf 3441023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8707709974640019669132) (lf 8855211858086892765208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 7379562419573154644020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 855771900063236116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605734408) (lf 900827138461597726) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1387172460461588500) (lf 94563100622876) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1663131) (lf 8855392024062220468288) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 107764757299268) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 7379472335485979164702) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8559955857719852957704) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 846773498377797674) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1008911876090232848) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 1080956277062467624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 6567833600744187363340) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 1597456) (lf 13624254603) (lf 13624254603)) (node (lf 16040583339) (lf 139648178307096) (lf 16040583339) (lf 16040583339)) (node (lf 2023641) (lf 109964048269376) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 107213927055404) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1396180759026647062) (lf 13825064988) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 16980353237) (lf 1080987063388209228) (lf 16980353237) (lf 16980353237)) (node (lf 1139544861982818492) (lf 15839002732) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8191210140627843104910) (lf 83567984181264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302198343) (lf 9371756724247253647390) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 846774598292095024) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 711652306021744664) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 11543347244) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 12617613324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017453136398098436) (lf 107212584878104) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 9371900836136794882072) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973286937) (lf 16912449612) (lf 5973286937) (lf 5973286937)) (node (lf 16980549845) (lf 855774099891798052) (lf 16980549845) (lf 16980549845))) (node (node (lf 253975) (lf 13087801408) (lf 253975) (lf 253975)) (node (lf 138551351550132) (lf 954873077803057180) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709622460577) (lf 122606553661476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3219847) (lf 846774597486788644) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 138546786828304) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 9298023791147809767454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960348811304) (lf 882808890184990728) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244337) (lf 1098981675117740082) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 7084261376612771282968) (lf 130304812884139) (lf 130304812884139)) (node (lf 1080987069898670280) (lf 9298086849239174463532) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 936836692953399310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 10939367452) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 1080950779503951900) (lf 16174817457) (lf 16174817457)) (node (lf 1007699) (lf 900825483691229248) (lf 1007699) (lf 1007699)) (node (lf 2023655) (lf 1098971778305130538) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 17046683683) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 1135023662652096540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 6493884492663606050824) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 114360215797796) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 954855485616750608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7969930299079227113608) (lf 9298113863140357341214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 1099005865044639848) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 134156257230956) (lf 1204357)) (node (lf 92919941079177) (lf 12885426192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 7379562412976084877352) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 6272631652368769122316) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 900803497552822404) (lf 89620398407696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879669903) (lf 7084360455804573614104) (lf 11879669903) (lf 11879669903)) (node (lf 9003002017000365523092) (lf 8855301945472603127860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 846766899831537684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 1008895937332641822) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 1135001672419213340) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321749) (lf 9298167925027583557696) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065756252) (lf 130854501482606) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654419468) (lf 139651063988300) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412128261) (lf 8855211861385427648542) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 747685508200841224) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 97867943788586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 109956263641104) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 8855446054063609479208) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 9002803818478277361676) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1155085) (lf 13086851088) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 7822284261949826400280) (lf 16040386703) (lf 16040386703)) (node (lf 1827015) (lf 123158187999296) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 12617678868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 1080971124496269356) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581237) (lf 16912449564) (lf 1581237) (lf 1581237)) (node (lf 778271) (lf 8855392031758801862734) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 846768000416923684) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954585) (lf 1143997876691730448) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302181895) (lf 113260301500446) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 6567788562548890320904) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 882808892869345328) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 10200776728) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 131952938975276) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 107761535320076) (lf 16175194319) (lf 16175194319))) (node (node (lf 11543879818) (lf 107212987154460) (lf 11543879818) (lf 11543879818)) (node (lf 62126769446929) (lf 9372026936926361485336) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368537) (lf 138552290541646) (lf 14564368537) (lf 14564368537)) (node (lf 16443416757) (lf 11007164452) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546503) (lf 13825761358) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1144024264971190300) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 1004417077119418404) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 936852087592583204) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 10603446288) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 9371846796239801221150) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 7231979435594699227144) (lf 15638257865) (lf 15638257865)) (node (lf 3424565) (lf 104465550524466) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 9297870665461944008728) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 8855446056262632734764) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 846770197963816974) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854093) (lf 123156241842204) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607913) (lf 864783491727163420) (lf 132504104607913) (lf 132504104607913)) (node (lf 1007643) (lf 9298059838636526469184) (lf 1007643) (lf 1007643)) (node (lf 2007273) (lf 855780696961564720) (lf 2007273) (lf 2007273))) (node (node (lf 10805780617) (lf 900827140743299136) (lf 10805780617) (lf 10805780617)) (node (lf 21475369008) (lf 1144046255204073500) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 6567806593440074252326) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 810742494416699408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443753096) (lf 9371954882630858309662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 7010429357724455305228) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 15973449838) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 14227767312) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 8265006128515753967656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 8707601870102859120652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900812294652502148) (lf 13086457872) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040468647) (lf 105563317338136) (lf 16040468647) (lf 16040468647)) (node (lf 680007) (lf 927840484519936052) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 8560036929110215540756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 900818886352863260) (lf 12148056213) (lf 12148056213)) (node (lf 6241820749) (lf 9372081002112122585152) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 12751994942) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960982613777399822) (lf 1144046257687216240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 7084360459103108497438) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 855771899257929736) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 1044938479052324906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 1144024264971190288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523155985) (lf 7600869300864496861228) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 97865930522636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217707533) (lf 139651063988240) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369614) (lf 9371810764144247308312) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023575) (lf 13422395464) (lf 2023575) (lf 2023575)) (node (lf 13724936101521842143284) (lf 114359142055956) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 810731505810817156) (lf 13087703092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581209) (lf 927847081589604380) (lf 1581209) (lf 1581209)) (node (lf 1826975) (lf 9372081019704308629600) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 6494019616045590200356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123156108132504) (lf 98959536390160) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 138549069316126) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 846770197561163784) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1098981674983522352) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 927825091356753944) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 7822320301741961707564) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 8781713105571002810380) (lf 17114718439) (lf 17114718439))) (node (node (lf 43431850270731) (lf 107214463729692) (lf 43431850270731) (lf 43431850270731)) (node (lf 11216124835161333661712) (lf 810734797835190300) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777865) (lf 138552693194836) (lf 1777865) (lf 1777865)) (node (lf 9298262528114529304756) (lf 1062940782262845478) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341855) (lf 131948912148508) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 14161428530) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 12617809956) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 927828389891653648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 1134993975838081054) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 107761266884616) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 936853188714823742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 105565196386356) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 882808890587643918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398543) (lf 139651063988252) (lf 44533509398543) (lf 44533509398543)) (node (lf 133052988022946) (lf 954855485616750620) (lf 133052988022946) (lf 133052988022946)) (node (lf 1810635) (lf 1080969471202000960) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1062946279820984368) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 107215269232704) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 7084306415907579953182) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 78074452492296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 8560090982201348735014) (lf 3440913) (lf 3440913))) (node (node (lf 26940786663461) (lf 954857684640038928) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 94569274638376) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 747685508469276684) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 9002947961154144174142) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 17046683664) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 900812289551695912) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 6494019602851450667020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 107212987154448) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 116558433779736) (lf 12819194023) (lf 12819194023)) (node (lf 974871) (lf 8855364995867386429492) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 7010555462912068419604) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 13087604776) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 1144013269854748700) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241755165) (lf 8855446071655795523656) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 13959954512) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 105014032031887) (lf 774702701744422928) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 7822230222052832739358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 104465013653546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 138546787221520) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 9297969755648862617644) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 1044938477039058956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000833945388945089052676) (lf 10939990040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 1080947480969445400) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385289) (lf 13825065036) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 747687708834709540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250813060) (lf 1144021519816441908) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139101174472885) (lf 1135012667535654940) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 122606285062156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148553160883421374) (lf 846773497975144484) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123158188531864) (lf 5100503056) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729796874309) (lf 7600923336363444011038) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 846774595607740424) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 107763951239216) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 1143997876691763224) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670280) (lf 1080958476085723180) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 738678309348737038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593097067841052678) (lf 1597468) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12953460909) (lf 86866519113756) (lf 12953460909) (lf 12953460909)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931)) (node (lf 1040503) (lf 103365502828586) (lf 1040503) (lf 1040503))) (node (node (lf 88520954929301) (lf 16912449571) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325151) (lf 1135020364117164060) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1098994321514725456) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 104464611000356) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 1144001175226662928) (lf 125905692598437) (lf 125905692598437)) (node (lf 119311039013001) (lf 9298086841542593069086) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 720654015100207116) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 1044942878306795588) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 6641602569237720039448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 123157382692916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 114358739402766) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398537) (lf 10603749406) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 1144006672784883740) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 8855365002464456196160) (lf 1728715) (lf 1728715)) (node (lf 17114833147) (lf 103366039699506) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579283) (lf 1008913531800387648) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305052832) (lf 9297915704756752678942) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258181) (lf 6567707497755597504520) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 12617826342) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128487) (lf 12080021520) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 9371756729744811786280) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 855771899526365196) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 134153170223166) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 134154378182736) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1080962874132037648) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 123156577386536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 1071944681640542220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 9297933715856727310360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117540287063797563540) (lf 864790089602433076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 882793497827508244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 107212987531294) (lf 3422724115) (lf 3422724115)) (node (lf 12685058227) (lf 927836086473162780) (lf 12685058227) (lf 12685058227)) (node (lf 2056347) (lf 9298113881832055013440) (lf 2056347) (lf 2056347)) (node (lf 2072701) (lf 114361827065936) (lf 2072701) (lf 2072701))) (node (node (lf 1279072873654468628) (lf 116561319460940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 774706002426953758) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 9002677715489687502856) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 8707655929791062081578) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 1080969471201902608) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 1134999473396219944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 846773496364531724) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476787339) (lf 105564055535632) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 7379562404179991855128) (lf 16040419471) (lf 16040419471)) (node (lf 1777815) (lf 12885524544) (lf 1777815) (lf 1777815)) (node (lf 68727329415221) (lf 855787293226024980) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516071190675) (lf 954857689941966892) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396180759831953430) (lf 14227767324) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 794719) (lf 1144037459110920268) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 15973220462) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 954846689523597328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6912811079) (lf 105563719991326) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 9002749773083725561864) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 7010564485504485965872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 756688302966538264) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 113261241024556) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 9002866868873060663308) (lf 16175194343) (lf 16175194343))) (node (node (lf 94567463469188) (lf 954870333587488792) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416572945) (lf 8855446045267516456984) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 17046683724) (lf 15101272277) (lf 15101272277)) (node (lf 16980549813) (lf 882795697656070180) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (node (lf 138551351550124) (lf 1008916274136809500) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764496) (lf 1826976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3252619) (lf 7010564478907416199204) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 139646432673808) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 9371810767442782191646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 1044938476770623496) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309873) (lf 12617924658) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 7822131139562495524888) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430984) (lf 9371873825534146887724) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 10738581518) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892837519) (lf 13086851100) (lf 13892837519) (lf 13892837519)) (node (lf 106114751766697) (lf 1134993975837704220) (lf 106114751766697) (lf 106114751766697)) (node (lf 679963) (lf 7600959383852160712768) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 11409817642) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954912905) (lf 17046986878) (lf 88520954912905) (lf 88520954912905)) (node (lf 21475369022) (lf 1144030862041055260) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 846753704886501384) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 127554355527716) (lf 3326221) (lf 3326221))) (node (node (lf 8412526040113757855906) (lf 1008898681950502928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560226109437932765320) (lf 9371900839435329765406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 720657313635139596) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 15570796648) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 13422362640) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806735) (lf 864783492532666408) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 6493992581253686394892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900812293645844612) (lf 107212584452112) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468651) (lf 810731500911099928) (lf 16040468651) (lf 16040468651)) (node (lf 729159) (lf 9298023803242437673012) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 7010501419716539875348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 1008913529518686238) (lf 12013723795) (lf 12013723795)) (node (lf 12685058213) (lf 1144008871808172060) (lf 12685058213) (lf 12685058213)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065690716) (lf 134153036365940) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9297933719155262193694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 765699906710355976) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 855787294702420010) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 954873077803057168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523156041) (lf 98967589650476) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 96766418878476) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 123158389325840) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583311) (lf 8265006119719660945432) (lf 16040583311) (lf 16040583311)) (node (lf 1826967) (lf 131954281152576) (lf 1826967) (lf 1826967)) (node (lf 13724936101522781798452) (lf 7674701299961603538964) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108257235077) (lf 1144008874291871788) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482921) (lf 17046683676) (lf 1482921) (lf 1482921)) (node (lf 1843423) (lf 8855446074954330406990) (lf 1843423) (lf 1843423)) (node (lf 14093884494345342271550) (lf 7674593222366639472676) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454623) (lf 86863432089616) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 116558836432926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 846767998537875464) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 936852088397889584) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 864774695634042904) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 138550008840236) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 8707800028486463782924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 94567463469188) (lf 107213658325020) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132547092496) (lf 9372080980121890029592) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272265) (lf 139651802185806) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 765703206855852070) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 711652314142883974) (lf 13826023502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592287) (lf 113254932774940) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 14161313828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326211) (lf 1044938478649671716) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 864777994168942608) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 927828389892030494) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 9002866866674037407752) (lf 15638257833) (lf 15638257833)) (node (lf 3359031) (lf 129754318340146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 9371657641756916432920) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 846773496498749454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361898509) (lf 123158389325852) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863656) (lf 900812289282998300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007257) (lf 882802294725836848) (lf 2007257) (lf 2007257))) (node (node (lf 14563942553) (lf 105558217064483) (lf 14563942553) (lf 14563942553)) (node (lf 12953575613) (lf 1144052852273938460) (lf 12953575613) (lf 12953575613)) (node (lf 1925283) (lf 720654014831771656) (lf 1925283) (lf 1925283)) (node (lf 3293455) (lf 846773498109362214) (lf 3293455) (lf 3293455))) (node (node (lf 10847144904496058220550) (lf 11543085072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 9298239963929923944478) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 7231790286609372577804) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 16376103028) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 15033171984) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 8855301938875533361192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 90169349013516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 86863767650320) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 109961363914776) (lf 12819243151) (lf 12819243151)) (node (lf 778263) (lf 954862082686812212) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 846770198366470164) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1135014319085289502) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443154597) (lf 98961147199516) (lf 16443154597) (lf 16443154597)) (node (lf 8389369941) (lf 1008916274136842312) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 936856485370658884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 7379508364282998194206) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 882793497022201864) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1062952877561839658) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 113254932774928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412361) (lf 7822230229749414133804) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 855787292689154060) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 42333143932933) (lf 89620398440472) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176731336846) (lf 7822320290746845429784) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798002143725928598) (lf 116561655005256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 127553281785876) (lf 16980549875) (lf 16980549875))) (node (node (lf 954846693886673028) (lf 878307492533633076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1384601) (lf 954868679756480540) (lf 1384601) (lf 1384601)) (node (lf 1843297) (lf 630578720192692232) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 846770199440212004) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1008911880453079192) (lf 229392) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 139648580960286) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 846773496096096264) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 12617908272) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 954846689523630104) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 9371846803936382615596) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 129751768203276) (lf 17114718415) (lf 17114718415))) (node (node (lf 43432789811215) (lf 286748) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124835161333628944) (lf 10603446300) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14564270233) (lf 139652204838996) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 11141382182) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275853262868) (lf 15033983072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575583) (lf 138546787221532) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1728700) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 7231979450987862016036) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 1008893184392282128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906181) (lf 1144001175227039774) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 1044939579771912254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 12080218164) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 1044938477173276686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 26939175837705) (lf 756694358199435294) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 1008898681950502940) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056413) (lf 1135012667535753280) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 1071953479075741744) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080612379) (lf 927847087293972544) (lf 2080612379) (lf 2080612379)) (node (lf 12953559201) (lf 7822176178857304195102) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 855787294433984550) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 1080958476085461008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 98967321215016) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 765699906978791436) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 127556100358206) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 900825483422728208) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 7822320299542938452008) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 846770197829599244) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 107213658325008) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 123155503644696) (lf 11476983951) (lf 11476983951)) (node (lf 103367511432038938879508502) (lf 9371954894725486215220) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 96766955749396) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509573) (lf 864783498371137576) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 12885426204) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 1008919572671742028) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 1062977066146562152) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014031999119) (lf 810731499300257808) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 8264952079822667284510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 114360618450986) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 1008919572671741968) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434513) (lf 9371756731943835041836) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090831) (lf 1062952875548573708) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000834017446539126980612) (lf 13087473688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1143997876692156440) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385241) (lf 14227767372) (lf 5973385241) (lf 5973385241)) (node (lf 139104664576181) (lf 765702107344224292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 12885426211) (lf 1237015) (lf 1237015)) (node (lf 139101174472877) (lf 1144019866924613660) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 116011094343692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 8560081973902582349860) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 113254932381712) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 7822284265248361283614) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040680) (lf 7010564463514253410312) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 127555160834096) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 6346391613663047041048) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751240) (lf 1135001672419475500) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946257) (lf 747685508603494414) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593097067773902854) (lf 105564055535644) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16174686381) (lf 927828389891653660) (lf 16174686381) (lf 16174686381)) (node (lf 1007709) (lf 138554572243056) (lf 1007709) (lf 1007709)) (node (lf 974951) (lf 882798996190953514) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 16912769148) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650863194270) (lf 1144027563506122780) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990885) (lf 16376291444) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130181) (lf 11274616848) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035209) (lf 9371873817837565493278) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 6493893502061884063756) (lf 15638012073) (lf 15638012073)) (node (lf 3522881) (lf 1062957276816310340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 94568200896536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771141) (lf 131953475846196) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 765699907515662356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 810742494416699420) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 9298086860234290741312) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 855781796473192498) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671579275) (lf 1135014321366990912) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 9371702681051725103134) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 846758102933078024) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 104464745218086) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241161) (lf 864790088797028368) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 105564391079976) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 882793497290637324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490125) (lf 8707800059272789360708) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p31056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c0ab5179819a45de0598e0aa2ab14b41aa9154a2eb02cc7024489826212228b9c5af0bc145c637b90faa2df04640c3516d828605528b5c07502a945a630a87010e39459e2c981e6a2ab1bdc8aa9018a2cb1304227853aa2c71494244487f910221fc88050f98a2643e2892c7d50fba22044168797105644940c950a388da428a8b0d0f9028220bc0c987a18fc21e823e8c86b0fa1457e28984c321f2055c8aec82722b721ac3c251598d5a436a8abc6e50dc215d28aad02b21f5454e43a88730e1d454637b90f29a6f02cc2628075074a34dc0ac914f893e1e044408816a29b1f543ee8881105a1e5c415819309c214f2860d0c1032543ce1a890f3220142fe85f887ea26f0d442958513226d452e299835b0346141c39c51498e0a1c0c2ba5147808a04d400d80cea28b11c438186a28eff11b43bf514391021e5c810514188da122289fc46d090944f6416882aa27717b433c90aca273043417951378986443429e51358286055a899c1872263431c3c150b782ee050485b8192a05f40bc0ab40958a660d74325873c8127024c0048094a25f14cc1ae8738a25b148c39050cf8ba2433a895c797110244a63ea8368a11716a42c6908aa24f03340598e44a24b124c29e51238d721b24890c6510caa15d288fc6bb0d9615d288ec64b0e6d446637185330d6e1b0c37e9118a237046c86ac46921a9446639b91178c7a190c2ba51158a4e406c41188810f2e4062889c5ed0caa4322888c51f21bd436628f90d8a1ef14bc87b50db897e11a486d510fa03644361b3910b905620b43ee50ff8a1a43fa884c88110fd441e2ec8694a20b03ac0c251038dee440629586dd06a21caa87fc11d21c143f61a88f14a1f714ac36e83550e5543661a990d8a1f3130c29e50f7899614842a550f58e5643ce43f88810faa0d9a86fc6dd06a2437a86bc52f21ad43c61d883eaa1df21d443950ed90ee203c23e50eb902620b443d870ca1d302cc03a8d62a1cf02cc3038e04a1cb21d43f950e38e1a410480d480f90d6203a870c469097611f4824901aa1bf14ac37b90bb0e56437643988751105436e23e8157101b203443a8782a1b314ac37b90bb10e621d43cc88830326127439550d789a2431286ac47d101e21ac3c78186a1a716a439b50d18e1a14f4820d04110e5433e37185330b9215d4382863d0e6d433623686c90bea15d2865c6a50e19432635b86c30ae91e7e416879ea18f21d43c650c58a46152a861c34f204243061b38797217f22043ea50bd8a661b8c39c50bb8dee1c3285cc177204242de0c390b58f2e22043c5462d8a5e18b23d6c17f0345074e01d81d28eab01fc3d6886d0ea942ce2db85b5096d01ae0e485b700d542c602280cea15f028c06350ad8b1a189a855c5f30146099c11f50a9859e210e42187a4a14f1c642ca862a81a3165439040cd819a002c06850a58bd208d22a2c4a3094a151211ac09d0469428e2908488a1430dfc1ff8392a13f4054067509da0ce1e8a3f5c8210fd5426e83d87a2a13308440f85097821a011409a46138bce184a84ac09b0185424e1bf84770721404e0e69012a123026407680baa11f132425b508d809a120c09d508b8cf21782035c06b03e117de02685f6907b21a441e476190de1d82844c7bb0e8e41723a0c741000d421e07682cea10b1eb443688638f820b3a3a2c5a10cca16fa358c74510c61ac2841d07305ad219e1bf858708ee0e4a3e4c1c700960c6c0f64789899212223a9c86d0f911d363a987888e4b1d34433471f8e3e13dc392508180ce12da1d0c383074141fe2d485e090cb1fa44288864a0fb210c42247498fd21d2443286b09097071c023827503c91d0e2f381c30e851ede3db886d0fc5210e43787c28e87026c1ff861110861d0c3db82348ea31d44425507b90da1eb283cc1c7009e167c0f547b1908618423a3c7470f6110861c28067084216c41dc50778bde17c4284507585a241ce3d6886d0f8141c604d8245046141be3d787b990de1ee2836d0670ebd41ae1c1804f0b3e0e72834c383009e167c1cf477f8996122a3a6c74d0efd419e43687b6a0cb17cc313506390921d964108764a0c31d8c3f3c8690fcd211e0e3804f0b3e07a23d3c8470bfb21a43d340ab8bfa02ac11f48358e8e20d42ac505f8f6e21b4421462d8a42131c2a446298c521574316505d8386015c0f7505b8ee241664408796a0af165c38e505580aa168c0f745458a5e151439b850308451fde42d87f69b4b07f40fa8da4a0a714bc268854a9b4f414c6c382fd1b4d414e18082ff1aed41462989036a09f028c12d80c6a09b0f5c1e584b6a09740940d483ed82fe00921f3c3ed09460f9a2fbc3830906166c1d045f58bee17d42845049904a171e43a880c8b8b171c2a885c4a08f146423d8185208b203c435878ea0871e34820c875104940fe1f784029d8f3b1c10e8eeea07b37cc10e8df8a07706c456c4497893a125c39550398a5e115481bc3b1085140d61d8852f08aa1092819c5210a462f92818c159205f1e5c4408780a05b1cac815c79f105a2222814c0a9047d409e2d085e90c7140960a5817d0351408e166844b01660402810c52d02ee407280fc6190c4215d280ec34f2031406e29384bb0a1a14f280cc1450325405e2878449080514e62618538a02b02840528508a027043417b5011837e074a807c0450191) (ReplayFast.packedGroup 6 0x21023f6c7d30fd91dbe410876e8eb720843ad477d90a21df22acc86d0ab11d064368740903b21b4426476990da1da234cc85f0d3115664188558903720dc2ac481990661562277c81f09dd127e40d849e8fdf207424f474f9032127a1d7c7ef075d001e3a78006a44305140c9c52d0325487e261853b8a4e14ea90ec14903451cbe295872ea03b14b480e50d38a4a434a374c5330dd1482622b92088f5b14d43d65139839a44e2862c5332189219e01c8866a14b070c85241ed838e07b20f5c1c703d50e661c18398873f0e0c1cf46a388e21a8a814c1cb2051044e239811283cf071c0f341e9838e07a20f2c1c703c907c60e481f08a9b14bc2a6454b8a5e152a2a4c52f0a91151e2978546891b11b4246448788da121a245c46d09150fde1c383f687370e0c1cd439d87060e72212c5310849153e297854e87730e141dc423f839608fa213c531084d108e2988422885314c4214442b8a6210aa39fc5330e7d1cde29987368e7714cc39d42f9839a0be217bc1cd05ed0bce0e682f285eb073417a41a78a6a069a0d0c5350341068e29a81a2834b14d40d247398a661ce239ec5330e79451637e90bc8dcf1b9c8a250ab839642aa055c1cb0155409629a9024835314d40d4521b876612da90cc19109d6104a90bc6071e4948560a185398986149c0ac915d0a71484626a91fb8bb21bca8d9c03d0115434e23686cf23651ba637490d2a3f314c41d884b6a33f07fc7964c6d8d5a31b23cbc7971102467a8dac52f09aa116c2a751678236458e29391b492571ab4495513382ee4552889c87b0fff20b43ff4c6d88d2147c6364813902621ea872c3a5207e0f1487287faa1f305dc0c350ed8b261782868c6f70a3e1c3282dc52721a131b6386812121d9310e29390f89257147c86a453d8a4e14f2439d13302a520ae43a88730e191e16415878509a2312a3f0c6f30e3a16e430086708f0b2fd46208c4312561bf485e834d0fc23134164878498770c4419c478594fe416c1b187d910d61e149084b8d8a5a05040c9492b89b2310c37e85330fc231045fa86e3217a47e439b8299171a24ac1648eeb23f23544198816d02c636dc25b806b1ede07fc0fb8fb11e7a24b60e3916692571bf429986e30e6e47e4636892d1256148c8fd91130e452e3662186fd217a14cc3718737053231045fa91f9171a0b247db4b8d98821f8462186fd22c631a428986fd217a0d745c690b902420cc461d51638d8a14948fd4c4397ea458c6218c4122c62fd43f08c4d14fe0b241b687d910d61e1482d921182a601cc4f7520d822a45028b1cc410fc220ac5fa8c4d18a2312c16491f117060bbc1a9835f1f7544de38086ff0ae920ae62087e117ea144c2938c4d05920db43ee882d105614fc2238c448fc32fd43f084d91887132c26884d51886312a3fac86b0fe9310e2938a7f1886312403c811b21f245740a947e1a40231043f0921322c6312c628913714fd481630d920ca2c70cc41a18c2f1e2205a48b18ead024231223f0c7e117ea29fc62180792421416e08a811b22c631223f0cbf518821f846288c4b240a14ac29785230a8e05dc1a9845913de311c82d8c448fc3144c2938c43098214f4415882d0fba0db416389ee8f2b1f843ca52138a46461a908c09313de03349018c44a41f1e5c44082c72251483630a8574a41705dc80c52098c9a40da903c52f2189481662591f117054476299911c8f9721a43e55203816635b2900c6fd23ff14cc371911ca3fb17b431351fb8e4247e61988342a3ef0d0c38f4489899a12228fac0ad080d47ce29a84f906ba068a3f8c8010fe140de29a80e7206d11ee234847aa3e314d429184d3035a152a242c485072a189a8f7c11923860db28d8d1b10f0947b629781b30a9547ae08d90daa3d301dc08251e7869e450e8a19128a33314b48cc51e5a18e1f5a3bac7f510d61dd282dc2c701ae065482d91be878f0e941e351e391021e5c80c51a38a3a468a8f0c11523bf132c8b151dd85920daa8edc121030d435609090d48e97001c410874aa3b306e478a51d78a2605dc8b0c52d22c112263698488a3ab0d4c1b351d3a286208a8e8c9fb239f02cc63050198a5a0d5480c51cd81661124700478d904a21d43c68188a397431c3b951b190d646c28ddc51d2375204e41688128ef71f843bd51c982a6456c3ba4801910220020adc2c9058e27da0a9c15b0926054a8e3c6f3228a433a8dec5332379471627684df030d470e0ab91c1a2b61f628b1c46d22c546fe0598435020146f6325873a90b3216c42c51bb816606328dcc6e50b921bca8dbc5d10c361a3a8dac14322bd46ce1ca8484a3631f641b6478988da14943698788a2c71b148b1517b897e45ea244c46d0a4a12228d7c6310ce946b6415882d0fba0db28d5c2c706d946a608d8186a18314b486051a788da12228d2c51f023245bc8988156a05b14ac81650f58a5643d28d1c0b30309468635e8574a33f1e2c0c4519d8f2620b443d519b8a32046c0a090daa05b40b40c95199a256064a85fd0bf06d1465e08a8186a32b11a41c58478a32700f406547cf91021f3a8c8c6512319463e1d288179102205c24f518d8dce1ba42ba518b89da44028c4c4ed21f5461e297845b099e151a3efc7e10fbd4616443880790b6201a8c1d01709d606228c0c07502b145fe36985250e4145f6166836ca2f7)) (q (ReplayFast.packedGroup 6 0x1d4958492fa516148c0d784d123a24a1462386a523720dcc1bb91450e3e1c8449789310c3644da5c7cc41065a046c28c8c2f171e45645c04c2f985e27ba09ec07302a504e609e800d02714c7608d8526a60b416490552f589aa17641f1515982864562882c519263a406a42dcc4918824c8c42d8b00988f05040bb84bf0236146494e847d1016205482c8795220a064242dcc4710b629fa92bc4bd24ad216e0d7885b17064a2e08d851906aa21b242dc1af10b647469828b9090b74a140a08177097e046c291851924ba4c148e88c61030a216c1c5878b18ae416422a92f503214a1698289fa988f311c4ce8a870cb618a49458a80a3c71a944154c2f897e30ba623c1af188e478c4e48b8f0cb618a40669285170d478e08d851902ee4ca40c291e30f154ca60bb93290166455462f5329a2aa27e2623cc51035e1b8c623837b06ee0cb41998bf526520b2c7db5329897e27e494c89ec988f202c82c8b8313de05dc0a0819101ae311a993c047018d4c96073842aa647312498fd31f14fd4c8620f8464a63f2c048b38c4aa63b209486390f8a637116498cc64d0d254c5e27a8546a42b112490a5315a0364c4e8c48822a623017c8d9530f80860e82986c3870a114c2e325873ca613143429d53078c92108a617c141065a0ccc5fa8073189e4a6c617530586e64512623cc4726070d6432b873ca60316a48a452ff808e07b297ec5ed0ae94bee1ac8738a5f341841c752bb81ae4aec20a5273a4e6056297bc0d701fd4bd606b8c66a5e7035c0c852f18c0e2c1290ac0732429194e3f687aa8c9f194c3278574a5df450489f871d025e4352976c38b0242216a975c17703254ba61dc84b6a5cf048475652e581ae49a223cc515207e495423c52e381660e2c6ff417f82fe03840d052e18f16416440092bda57a06428dfd1bf0cc2101a96fc59b07314b7689e853ca5b71bd438e52d98762108a96bd28110494b56412924da18e43bc92652d389d2101a968d13d0a7d4b3e024839aa59b0e9491452538a1a12ec220838b24a54b2e0d480e581c2039401247b18ab21ec2964c6fd258f1b8c39b52c58166392a927c6dd249d411e3189046a587175c2ba52c18b3e0e8295fc80710514af624d8412a57713ac0c852b98762118a95bd10910021bdc31887290932105a95ac6550ca24322959c58d23f94ac6059838b21c94abe9408782a55b431c0c252ab896210aa940c0b325014aa640388870e5d4a9e024839ca54b10448c28728a547050406b815524e3456c93852a18e9a21f294fc4b5034549be22b926ea53b48cc23e529b823a48cc94c47f58fea0f1294cc517023a1ab423e52978d8a44fa94ac4c90d920e5489f5293880e4a463fd8790a51f49cc8bd528d8bbe175c1ce528b819a4a163039284a5130234943c01502694a160598e56a507201c3ce52818a3a431c3e9818524ff13ac201527d901a054a93dc4e90e5149e6276872aa3134164884918920311ff62f285790b8218443fe883aa4ef00fc0465275803604d2939c74d111549c63cd88051b49497e1aa925f21f54836352920ca4df0ec4212526da37244dc390526b82860562934c3a50825206640c883aa4cf010c1cd52658a461532931c09f019d4986291925ca4bf22243cf8196a4bb13442a3525b828205dc0c852598c9a109a92bc38b08f6100492ac7fb1021494e23d85c7104a14ea928c14b0049493e37b872a8a0b1414215524da38a1c32925c6070ce549261ae9144a48f0e2c743524590ee1c32921c81f0b7d49062cd839ca29b130c8a6523f89a2153a421d01110860b6291ec3ef082548ee2758412a47315fc80850498a76412423e52378296044a8afc8171015206e28e811b22f60e2c8af474b8e96206a91ac591073948ce4068154a4631f1c167522da45a0562917c04f0b3e07b2916d15b104e1502915c6fd0e6d48a61f78410a44f431c42852258a26487a911d13f228204cc1ce5219880213a4387516f809a0e728b2c78b030d457e406847aa29b487c413915b22d944962c88398a2370d348a250e387620f8a82ac4cb20a9438602190d58b2e0e72866c03f0086121a85bc061096d42861c486cd227d426608a848aa0e316542cb86f309620f8a82ac5210a8d412e025848aa08f1b74394503b8d7243326d2c5292431121623684849103146486a48758a22438a293c52722bd21be293914c90db14b485b486b8a32446a434c5272249217e29a904a90b711a482348538a1a4382428c51f22dd1d0e126874282b70aec0ad484d8a4e45920e9c58b03a508d60e08234908b160c85048418392426241bc1fb1b4920ce0ff90549063070c838482d835a40ea0cac52d03291506293854085e3071417841ef838207ba118c1c3046108de0e182368467070c1194239838608e21c7c37f071d0e461bf839087270dfc1c941d7837e075a209c529082511f6234847c88f311a423c453f8a4e14fa395c52b0e5506462968190832f14b40cb472d8a561cb2394c52b0e511cc62958730883314a420c44178a52105a208c52908211056294841483ab06fc0ea4779905a1de23c9c82d0f251d664348758903321bc40c47e590de1f923d2c86f0f491ff643788448ff7216c3fe477790b61dda3a7c86b0e9d1f3643587cc89df21d427747d390ea1fea34cc8810d310ebe3e983ae90431f4c429481f8fa6) (ReplayFast.packedGroup 6 0x42e2a34c975071625eaa33c98d130a0e2c4c85465a7d2188c2f78736a8c7431c87791c50e21492e225924aa1c7115c87154618a42121a5c3c0b101662e1a961c5cf258521ae25f886a8e270b14a30470b8e16137c38954618c1219ca989d3130a7d458626f84ed22c1517e004801301955176024945b8b2e0e82a2cc6470c8215d22ffc5ff0ae941ce02b907290670704419545780be022aa2ad37b0b7d514e0e5823f0ada00929eac04727a951462c9944f808e07a2a26c69705e150c66a383612861512e2c98227289301040f4543d843650f2a23c75b0f5151162b28626a7f709149fd544387be023aa18c331286151062d781f0a87f50a465947438b061d0aa1ec5af2877017c0f854398bce08daa1bc03303ad50d62f28610a867103c81354318a5e14d40db542fa50a0b52815d02b0e61426e84d9418a85b4d3405d542b8eca02eaa14c355174d509e02a9412a84b1f0c1695423813a08daa10c0f1059d507e2f48236a83b1994a0dc5a10b81506602b9412a82f015c0f754158b5214c429985ed0cf21962a09c5a503dd4fce2f493f2a82317a4a00540f80ae168c0f7530989764c22a06cc15182210c4607540b80fe50263ac87c4a80f07bca02c5c12807207c3da5401813a4fce9f982cea13b427411b454b89a6152a9a1c4d509b202420afc15f268502f601a838f20c202f29ffc24327fb00b480847a78f4e18429bec5a126f94fee04d93f4a6fb15fc9be93f9806640429fbc3d520d54fd62f482d327e74a1411b53f180ae168c839c2d320e607ba9f7c5510aaa18423aec7ed0eb94fb604d8236a7d70e9421b8412a73f00f49cf53e98bda188a94bc4cb0a4a4a5a322c645076a108a97bc43525ed4f9e2c685950de54f9626084370a754afe2608540910f10ec31888870e52124424c853b257e1042443c8871112201c89e8411091e14ea9f1ce271e7a09547d94f75808616441ec839c9e5717cc2cc82630c4d36ae13093269b3f098c9d840cf801e0074067459b8b2e166c38f4d9d9b3e080c0fe82071b39367e6cf820503f236aa6e0cdc11f6d367e7958d9e9b833d541278e449b5b370410281f91b5937067ba81f71b814f369e68f54a7c33d341248e3aa7874f849e18e1f049638429e1c24d27854f8671f8f5104923e5a9efc5990e3d4f760048015026d4f6e4f78b01016631129eccfd91f1e093471b53d782ce022a9eac59903d1412625d9048a7a71dec41753d18356068a9e7c0b302094f3672282491f354f2e1908f2ca79306c490353c78b3a079a9e2d3c5017202c450853c5936e02d459153c384aa3cda9e0c04703c9415e29286cf20ae44fa9dfc783218e060a3c6c78d0a754ef617f8ebaa7773d0c70b82531ed14ee6792824d1dcd4ede05585f9205340a42844f2b83fe3caa9dac21f03c94ece00d813aa76316640f353af808a04ea9d6c51d0172062a0c6c0b1142d060e0c184e1031926ae4d5844908a62af24d5c9ab088e26929d5c5250c361b3c38e53a989ba14ea9d3c50f0a754e9628784470a754e8e024939ea74303c4733539f813e03228c1c8250fa6431c2899182a73b1a5420f868ea73703347225399809612329cbc04b009e121a61ed3130a790c960e081c506491d3e3a786090c0e30ca3a7cc9b0c1630f2271c79d100e1e6c29680d7074a1d3c2718412a55b4ab43cc539589d21042530d13314c14e3e89f938f22814e4e1bb854aa6a3039c9a85391a28244fc086938f809a04d29c6c79f24154e2e26483eaa71301140248486a70f163411743eda6ee069c0d2814d07d94e168c6873ca657011c9955383a292464639c91910e754cde2279336a703130c29e537f8abe0bd29bec5c126f7207c3d553799dfa3a0c17e8ec2a6ef05f40a581a2a6eb1ab442953738ca60e3a91bc17d246d4dc61218fa4a6df170403f936d8eb620fa9b5c1430a4d4da620f8462a6cf0fbc20a536582323ab29b1c61f0e45436e08e90daa6c3140c39d5251829a4942817c11b097e05dc8174479871602cc23c529fa53e152c25284a722954a7e27c84f706b64a7c9afc35b0e714d7608c8e8aa6b70d5c0d349c98c02272224fc7f7093d4d6608d8e8aa3d714640a191eaa6af05dc5c65355816614740c45159823a45629a9c56b0c4d4d461fb8508a69f0d6439e50db8a2e436a951c3a5254543ae875847ca69b17f43b1534b894e152a9a2d345269a4d2c7c2534d8486093c70f534b8492389a9a2cf3d268a3cda9a4c24304a23e5a9a3c24b1f654d161228e10a68704240a7534180964cfe2ce81eca67b187c13f502f828240bc5c6533b88be1a4a99cc4570d254cde03a8538a54701d4951533589be14f21edc3db079a12da999c5ad0b5612da998c50d08f94cbe0e1824303a54cb67f78fc705fe3d52987d30f1e1d4cae2cc827903d94ca61c5847aa2b3145c8ac5323813a08c2987d30f1df94c7e22c854ca61f0bfc76152b1899e152a942c7b90f8537766ee8d6f01ee39828e8c3b108ae0faa87cc4530a7d312628990f8988f0d3c0a2886f06cd216e42d8c48985f024c6b64b8fa61e0f8a5c4c7972415149e08c8526812b1b8c04a41578232055a42dc85b14fd2e16059838b1c9924be22c925c90b7310498f81af1602216c626892f171d2726317868e9263456c8bd492fa426148c25f81af0a3249742168459125e27245c28b871712))) (q (q (ReplayFast.packedGroup 6 0x176c19c4b8d8986311a0acc07302b11e7e89e879f270213845c64c3d898605041aa86dd187a4584270902caab31b7481655578bb20f9a91dc80120b2035c0cb8195093648ea2e9c141032d07662cc81d90c4d172e2e985cb0ae94c36237930caaab114c2a055538bfa4fe2aa8d551143e114c6755551889e1134513554f8a2242ea820d0410e1d55363be87e8aa97182438752bd85820b1c5fa522d889e01d491652bba57a4aeaaa4c7e510754aee21e92baa7cb035c9d4d2bb257b126c20b4f818b3644da7b0c79d20b2201c41193a908251fd61f780d7257910de21b87f527c9375e6eb8f6103ee3e02954c631255248a2093c147024e05ca23ec11b08f9551e08d8c48aa8b003c0108134aa87450424684c920d555061aa8cb2aa7f00342af82f689cb0e9427287eeaa7b43d4a96d52d06cd54ee025813aaa73095477a553790421ed2920c4872482450296ed2dd0fb954d61a98b2eaa67012c0f255319b363b340fb8ed680a3135c0978050a32f465c8a0552f8f4a0752a96c7d7218e4712a95c6d32145047e08f874aaa5307eca134b67963a04745b343a18b360e82a93c4f70e71549641290c71891548e1d2842f0789019603281f0aa43165c2ca913e901320243d08190aa3f18bc948551d89ee4472a8dd19d0e1d5466352848aa06305048188190a9cb145ca72519986d247940c44b6596ca2d2c1c58b5690c305148cc45598ab22182a4cc51d2931545e27a9034a93302e40c45493a0c618420ebc57f03ad523e3ef836882b7056ca49948f13d119dea4c8676a9cf02c40c45015a02a0fda384d3890191100620094e70e1101461cb90cd27124e5c02845458a8a192422c84f509ee108c2588736a5a7181c28f80b308960624966c7910f2a1fec43e92d2a52310bc966440387de4a44201512b81ae44aa3fac7f5104d5456288853caa2720843d5551186c20d14788550f8cae118290cc51b24315436326868eaa173bec6cd82011d994b8606b83ef25c20622a84c2c906d94a4e059929326a9541e163836aaa0b0e94a7c5503858e3022739ce2f1b7603ac73954f981ae0fbca7c550184c242baa7fc59707310d96a4c83648da33f3475982fd1eb91afe36886bf0ae953f626784550a8d47d613f827d0c0247d2a7cc197250653e2a7dc435207d53e621a84128813539c20452e5888a0fbc97254f78c0e182c4fc50a3898e428aa7ac4cf076211541f254f3a1de1c2aa78c4c72712532aa77c0b51cad2e3e22a83b1099e2e3ca4a54ed8ec21d5aa75c7d906d55246302874aa63f0b6c62045458c92116498f85450a8d14b62969490a9d3445c39b526f99de49bc680549187de035c21a9491032212542778798a9cf0e243528db8a9cb047479854e384863d528a9c6f719651d5641980550ea943061b390c10fae13b48a954e1808e52c2a6fd0b303e1537612e8628934f29dc03b89a6a9b7013c96054d98cf61cdaa6bc0751b3553562cd8398a9a70c54a68c04b03d5533e02594b28adf158c2b78626a99b4d048358db8a997131c851924128c1532630582c5016a38aa9a9c55f26a5531e2f9823e8817071c0e5827c880b101426e840aa98b0d5466e523587a648d2a61c59903d54e866cd93a11df5530606b8412a97f0d5450e54bd80b6022aa5dcac507162ae2a5cc26d0c5152de2ca8597091952d62af856b0c454e9e21893a6a96716640f654b18b3a07aaa57c6fd0e4552b61d29490a95707447aa49c985ca2722a54c6170ae9529e1ac930aa94b0b941be54a38c1e02d420352b987d24ae41f354a1884e10ac1d88466a93f183c385549d88924e9a519c441146512162648484a93743340b946758cea526642c87daa92f0d445db5495899e1154878549382b60b045fa549187de035c0c892830825523e16482c317e952361a990c109da43d2969c70f09be4b4aa45c60b0c1e337a633cb9118ce035c4fd5489870a11bc25b54878c1619caa42d48508622d0aa42c42f08822d6aa41cdd11fee08147ae4fad9f5a3ed423b8e9aa9030fac1f28591074151fe02d803d011d28fe2258447086628fa474c4690a2a13ba042c8e911d60092041c08300020212a3ec6310e5e46149b34915922a245c012534b834a069c27c934a8a93133c22a8548a8db18c42198672a653145499453f183fa4fc29edd3c527b5436e35690daa53712fc94d41578286055a92fc14524bd41c62c6907090eb1ab443a54298be651b29ffc35128514f5e12293eca68f00fc9eb50498a1a412234cc20127fd11ae1219346875f11ac34c438187020eba86cc17721b151de2999476a623084c98853d182924f420afc05d02bd36ae0518daaa76b01049da5299897e4a620e9c1bf03a5211601a8844a8c3131ca3053c989a64f2294fc1af253d4d0618f9340a1a7132486953958c624e54396510582424412895d12b032951ee0d890f6a11f11b48475479925613b4636547788de0e1426c86e3096d4f861ac9144a1d71b1c38f4f318d5a43aa6dcc4c70a4244fa6d8c6f712c5367610f81e8906f36746dc88371e6208046d8537187060e1426b83e89f274f847c9472b8e5612740c95307a6e23d127b8c33303d537be0598dee9e7f0e1c1c293069b7336746dc8f3f03ee3dc297ac383070a4bd2a3ac22128a151ce2658486a8e3047408c88eaa8df02e40c1546d84ba189aa35c1210a32) (ReplayFast.packedGroup 6 0x10d497056098e4a1e2ab03c38b2a4517d62fa92c2a9d7456ca7547798ef21f72b02c5910de5580e26a91f8ac0313541f554d18b3a5342a93c6e32a4e414aaddc5a50bd256ea338c6070ce108d683d906720ba155411a4f2f845617826ebd6011e5e07fc6eb5601839e08146eb55ff83de500c2df55fd82ee035c81855fb86ba039c39f85030a0e10ac25981a8abf343dc0b490a2abef1abc80986a10a1140a605585f320510e7619e86d30a4a54ac6dc871f0e4204cc2cb8701073a461c31355f5a21a310aaf9cc43104e57c68ad815682ab03ac0aa55ef822a428a050c0a1019157b62f38f6301364272af5cb9707162e7215fc15b18820afc60b82c513c10afe15e82bf144d4d266fc80eb1b214a7683080c283ab07e40ea5015a02a142279ecf3d1d813cd61268f349e7b3b641248df89e6f0f3c03083b88b5707240e582b2878f0e9429484c508d2046c28c929d02aa1a943c08787102e1fdc36b83c70b721bca26dc14302ae04643c08783102e431c27384db030d0e7e2d59333209a132c1cf446b9e6e4d242358f849e6f3cf47a882471e6d57a6110892c8c7f18fc96c51db8a32476a279c43f27c9108626c86e3029214d40d6854b09e613dc27c84b7258e10840d055e78a2642e2af2c67f2569578e015857b078211dc1c895e1aa92170aaefc16f02c612da84dc21d21353ffe13493b49ec7161412a93f89ebf3ffc7b185831ebd3ffe2c585851ffd574e29195d2a49718c421f86f724962154914c801221248a424cc4990e51552e28f954aa94b0d5ca5255dd8a3e55faaedc61f2975576696e8368aba7574c93051f3a3e6152aaebc1192bab1b74a9ec3512a79574e37e86e329b2446438e52b5a19e1c0c96352798dc64ad4915486f8faa21bc4349109092249e2ae8cfeb1eaa092c7cd55cf8986055a21bc4c1074a10daa5bc521219a532a3fac11d0fe942260de81a2956f0b443e28747283128be844823493cb1b8c39e45ffa96e12348a084c9254d13f6237847109fa13fc2ff46b58b0e1ad24d3c9a713ca01e40398a2e934f269c55b54238bce508aae6c3f9077e0e3aae5c3d307315726269854e90cb090431346b588ee424c43286b48e9311dc3a49092ab8f129c034509b84d20c3c0f3406980d607c403484b683ab426c0ea4fc5814206827a9c0130016023a755c26328953a367558e8d1ea60c047a24eab9f8a3a8417f8eaa9f8b0c0c17e8fc4ab8b004c005808aab87197ca1a55c18b120c0c01b81d4a88f00bca23807eab7f15fc0ea55bd8f6a1efcaddc1ef000a08daadcd3a3273e0f92adbc507035146062629180a8fb05f40d0527d8362152a3fad27d26511c96400905902ee1fd2201c51d214636e408a83890806060a359c43328f9184e12586128247041c23b869702461c94359554d824655341c955b583ee08047b955b39d160bf478055b1ab5256be95c8466ab5b3d5475682fd1f8d56ae6e583c11fc156a626a84d108cd569e1f9842aa55310cc95455a585e644e40878172ab471434287851316a1511ea2381d2ab43431c412853ea7a741e40f5859307d1452e9e98100a197432c8514ff783560524371914a9eff3b5c1908f009ba33eec7bf81fd03f607d47fb8dd11eba567e020959d8b2607aa9adc14903564d6aa4dc4cd025e526a9d5c69d05e9468629293ab23421c72a68c31f29a1566e029802901d601faaccc5790b460f0c33485c0ab2f15f4419838f0fca1ebaacac2292b2705b404553e3887a55b2798d3e31e61469e26691a6ab2306c442d45fb8bf608fa6aac6af1aa9563e32492c8ab1b51cc36a558b862e52c2ac4c20327f1561e04c80bea7c7561c9f1824f1c7d561e12a82511c4d3cc67a88f3127c5561637e912c864f1b74193558385be5606a2c868eaaff046443654bb868243aa93dc50f089214fa8dfc5250dfa1c728c2d4bb157d126e0858134883311b423886d4882b177c0449494832f105c20a849924f506560cb81950936127427584ed08324614398480987de10d406b851d016605dc0c888090f321e743e98777237d55f60a481ad034d55ee006800b04be08fc2b582f6aaf300a42bc83ff07820e3aabbc351217e440a8d6c2cd235a43e2abac4bd18d9125e1a98496aae71b8c98155718baa17348a44497a212416424b556f996618c465753e5900241649f2556d8a2214fa9d4c0d720b2200491d834d0e7a18bc9d45283887a48ec4119282a92f0d3ca4b507189aa41c28dec35923794cc625d9330a65312f499452ef8a4a4bbaa31c51f28c5138e21c84e2aad7050c8d2481b897e206a976c4bd25d94a7625f929ca1cb10bc87255698dc6529a955d2ab0e7955662e686f2a983177c1f4430d861a1a7436a4c0180e63002820c51120814cd60a29558a507035c21e93350a82138426e848f032a4a0ca60480981ae202420a52bb81ae10f499a853f069a208c39f9059100218bc95d548fa91e20ba24bc195032e13b424b5567889e4afa99ac43d0a7e48ec411526b89ce205a7b0c78124d5369621e80d7098221341d288231ec220046d2482b90561f5a437c3530faa1f744379109227a4cd424b4f3184a6384260fc51109763cc24f2c9e500ea307aab2c04b03d9558e8ae8154aac3165436a4e718dee1c3a6f1cde301ee39c2357c47308e20bda2acc5590d5d557e39784992729557637186f32ab7)) (q (ReplayFast.packedGroup 6 0x170c42581e50082358a2e1c21d044636422abcec11be6362c114803d2a9100c678882f7049a091c77382410062170c7608df9008e212cb1982fb06363be42ab8e808b8700c478885c317f235be187884a97f30bdc78880310b86160c126860104822fe496081e51ffe079c70480090096358c2ad8de721261f8c83d883303e237d25fcc2fb06360c746f385571c111ed63f58bf88f5f07fc6c745c39dce0bdc12696371be500c62c182f7049a3b9c12081f30062009c01787af0f6a168c6b78df324c6170c72e4d6f8f5e1ed42d181f30b06093410f85c31add1ebe0f98583049a091c7608d91041a398476885a30b873c7c82e403185ee091c77380310b46170c760820b1da1170e10e8ee70062168c2d08d8c806307cc788858305ee09341238ee7048200c43d78ec11bf239840238d6f2c663be4af185c31d0220ec18d8eda8f5f00c475f82f7049a09043d782091bea37dc72f47af9dce00c475f8e5d05263af2018c1f30f5e0bdc1268ee7048241740188ecb04123b3e0668df29d9703346fa403185ee091c0184d8d9d7a0a5476547b58f6a36341048d8a8f6b084c10f8ebc8f5f160c3d790ad0f693afe0f98d8f05ee09341238ee7048235bc730821f1be6397473fc03d24c539861208ec11bf2398402092629adf09046c58d631ade37de02392629b1f168c1e0802f0b06565c419860b2809155e01c858321261ad43a487eb0c12155c5fcc83f0b790bde76e96391dbe160c7738ebf0c02090418792c105ee088c10e82251b1e58c476c8ee12bc2417cb1d95fe85ef3b9418781e51096079c004800d009601046fb855b0abe164c73f8d8f07fe3b8417b8bf903fe07c4767563b907639fc0238edaa12700e484956399dce3afc02782410b3e07b41878edc9db71f94b1c42f786020bdc76d5639805e0f041c884750276006c85855e184823b9c75f86012c62417c0238ed91dba58cc77285812bc21fac41f95feac6b164c97f55ff83e6082c1128ecf1dc2168c1e0866b0b81578601582411dce3afc300963120be011c76e96331dca160484983c1044a3b82aa4cf53018d533e02e81650115513637584b6a80f07e42d18057280d4ee62d180572bfd4ed62d180552bfd4e66083944c9dcf092c77352c184824f1c2ce92ff25820874b1852c1843a417a856c7e5103e0e3c30585c0a13711dc78d4f1988ee3c6277bc68721591df62d195fe8d633bdc3be81250482426c35892c1061e4ed2960cd99049a363a84dc77d024a09042cc8d9b1b3b01046ce477d8efa3bde77382491d993b5625886f2992f28ec05c89c290cf0fec07c8a2c90831bcc37082f68fd33b741248ec28efb09043be86b1192e1fa4a6d877d1e0a1ac409282411d064b0477b477d90821fa4a6d812510ce1df476a46d58ad61b5276aced50b3a426a76ac24d1d12536c78c96391e45219e12087c9063615dc2cc886690833b743f494db1dbe00a40928241043a426c18781e50ab6164c2cc80091dc23b8c1e083ff2b2e21047674b5188ee3b545a852c1862e08749d84f1fa806170a77bc5992c72426c78749a5934a02d405c8998934b26940588a529dab02d450a4867848257a4014804b03ca07cc1048ef7049a3c7c78c88671daa168c02a85c3107620fc3f2875b071e02d403f4ef79dc63b8476f8ecf2af20f042d195e08fd31fa42ce812504821b3436281e706921ac417186288fd3049412087e90d62132c64b848b1ddf08744234c97862a533a433cf1f07823c623f4c12527721df62cc909a8d633c2c1268edc88ff11fc6fb82431be511fe12782451d7d0496b1b8e0b006209147734031ac6e58d41208ed91bf209247758ec10b321f24740803108fe1c6c314862b0cb617b477b93991df204948358847009e4b041dd85dd03e652cc23a8ef305f60c2c2bd85a11dd2170434b86b1107504961208eeb04923b042cc87c91d0200c438d86290c564e6477c856b1dde11dcaa48a15016202d443387e90efa04940f68c97001a0c0417b8ee8824b0bec1858125020e3ba2aa4c2491d823bac12085990f921dfa9ccc56b0cb60c749e396330daa07cc02780410bb611d47778d911de615f41e083912a92171223fcdf904923b042cc8eeb04824e6438c847f0ad618aa9ccc2410b321f247409399061e52ca9cccef92732013c777963988ee285405880b516a111fe3e4831d2c661b54ac6847f272d58de12080ccac6b0904b1880cd20bd58ce18e933eac6358c4129824d1db158c677182451de9417e6fc8e05048e37da309c58520be184ab17c3670fb258b68ad9134900f132c8a041978f42222c3ce880701ae18c40cb562b899e115498b92d8ac53162c1c886538ca6074ab12d62526514e660279398ac4f0d3c8175251a4a212daa51c3ef2945471e37191c688f7046c23d56259016200494852238a42131c3668db92c0a488ab11d1130e1d10263c887950ff621f4387870b09d21022b10d2c3067111f628c847ca48b203c2769244ac3f47040a95361a77e054a955d3612555587605987250ee24bdab0dc08d1bb1586601e808d2c2f004c06441858a32046c0c2561589a206bc2a75277a7ba49dab09c1af240d584628e80b329f54b5e93d844925ad583e36295f8ac1b416497554bba03e52ea8f4c2bd23d1469e36691a6ac1704548d1514ba29614fa8f9c149035a47ca970c1770166) (ReplayFast.packedGroup 6 0x2c2c58390c524922c3a24dd0d7035e06b41e3921324c2115424d83bb0f0a177c4f7878518820334272885b059a249c9248c70924f07cc7298e2f042208741148e1b1c2e35b42d1857f1e3e20ca42dd24918e513961a884e506d60b3462644e582861f543eb87d92212431c3e9915b220245ec27684e5218a31a462e8c5b252d13966318c592c16477a24dc0cd188226745248a8515022a0c16680b31c5e492454483510c62392414c8e58878f435c0d68a7f21ae06bc62081ad02860f1c24d878513662c0c95e903d1dca0d44587449b865e4a5c8ef804d0d8a43548fb43c78286435c0d78c4124c206b442d849b0f0a0f1c1978aff02723a7a1e3d0d724c206b40d78c410286216c24d83c713ea24a44938c55059a13148c08c690f021d34ae98459221231ac631852b0dba139488043c78286046c8bd8783218e0f1c4f780f703050f1e0a183c713e2206c4f943c7a1ae06bc620814322f61e0c86387812212046c93082cd24920f1c6298c572316468a1e3c42d09a2206c1e38e02893726cc5818b09098a01d48c087870fee126c1668b0b08b22c14b038b06893726cc5818075161236ec24d8093065e445a42dc14321ae06bc62082b910b626cc581903d069a0d448a28b0e90b727bc86b81af0f0a0ae40a18c4110b640f41a68351228a314242dcc55097e47bc1978c3089373a7c93b8dba873b313c7038b8322d64f241ce8c3313da216c24d4c3389364f242918c61073a47048e78177028a10b4909845910b630c461994ad1869216e9e4836110b6484c1ce93010d8a44e4a6683772659473e5248b0b242611645818797160d470632d849ba7920e74291836110b614bc98092970d8a01341bb849b21aa1c7a8b5d16b170545e636e948ca2d731048618b00a253148c72f5043a38246025c1ce07189e410c5c181b2a18b0b341a889f92251410e9e48ad3066e1e1272fc4d123d9381e86b8c4e98e327ec8e78b0e98cb0d7ca4b8f14873b06cc1ce916a98c3153482a916a8feb01d43fa455988fa11ec2c3855898bf1b342454c5b87125842622d2b324f52e1e059927b161b410c0c141318262122a543d1d30a7d065e21f819693f344244008631087e557a3a7c4352c3915262a484d3240e45e4066854902a2311487b91b52b92382c3148f2507fe3c6ca6d83d307aa3b347908d9b040a15fc9fc87a90eb6020c0598b0b0c0e2c320cbc353032b18c40cb80d7032915268bc874f1882133c5c389f9150229245438523218a15245448a83019a267431882cd016637e4703829918c12a1e540865b0c522a1c3038a49150203348ba899c93f34ac45c3874f0a46319462d89f918bd316e632865b0a4618a42908f251e22181c1a58c5b02360c447454c658cb6148c3148b0d242e2c125c3cb87236a2c2a630c3511bf92e1e8da8c608e9f45e46328b870e9e318662e80cd22ee27da3a7cb870e9e3184267920713f303348bb89f898c31d3c6328607099e481c3148f248e9f2e1c3a7929f099e481c5408c5f18c21bdc87b8c5b097e31b41968c32970f2e1c5824c6586c2397a5c3c4cf240e0d845c3474f8e9e31945824b87961a397c5c34c65899e481c58691b5170f18a490b8b0a8e9f1d3c54080cd22ee26723a7c4cf240e0d843a78b8724cd1d3e267920706c2499c066814118ca05dc267920706c243dc72f8e0b0c5202cc7928c5d18b612fc495832d0e9d3196267920706c2317c2a78e5f24ce1154638880918c9499e72f862913ee27cca7b8f24970f03345c38e0aa2f327c4581917918a5402e22c854e9c9718c4303900a986f35ac9338e4a95ff30dc57f5301a1ae477c8b5527182ee58248d1516b83660d8442d501d898a45aa3cbc0d708720e940a09271230116ae28e80b302ee1e5c80e4017802e007407485aaa58306c41ac9526a16b003caa294ca989341548518db9009a48d20c9c177189242d40c952b3a0864d52944c1771de7482c7798798a4db0f7c23351a5863a4f1a898c03f2511445e23a811b15fd42b6898917aa1270064011814f291141760a1903da9d646027ffc6e313ca4c0439c4ef3a18e4d52777d03b0de53b9e1c590e49dcb4b2437e86e31dce1bb47724ee7a1ae45141b984d10dc61bcc36383389dcb148c268871d0de619e429184d10e3a4acc3794ee1809a0e6a76fd3cf0ef31de41b1449b88da4a5c36291df072e1c7c24d90770909397e8da91870a42216a2fbc16b0bee0fa257fce5f15fd3b6e2618ed982860562768d2970d8a14942cd926c8303007c011818126193b3e9d893c70e3d30de08c8c36970706bc5c14ecb8a3a4b8261bc11b186d3b1e03a83c69d7f05dc0a091a49d7b06cc87b4e618d72445a72fc11d02322c2272ed15d2269382626283a509b5380e62e845918b137d60a294f89b2345fc188952a8c4b163433c86249b1f014c1e0807f26da17126c6c05720ba03643b787b2909717b433e862685ef1644953403180620bdc12682471dce09044258ec31e0a3bbc775484b9d9e212c6ff903d108d212e18792ff1096167c7634d8b80be4c440b8c17129bd2fe62d185c128064172018c2f7049a091c77382411e2200c4766830f17f237e4b1a8ef297f30c3c10e95e91096380a3a0c1c3013a014c3a045c388ee160c08381230c1e55322abc81d0c7100c678882f7049a091c773824100620eec1e08557061e)))) (q (q (q (ReplayFast.packedGroup 6 0x31aa447c3610e4a03fc4a78145069e223c1af88b118b2252c4a39505114922c64b5894f0ada15a44ad865918c1223e268852f0dc6424c7fd88dd12c605dc810851f0f32431c0c4890711491dee28b8c6289bb0d5436e902b241503fe07f84dd12ad1d3e05a8e4e89bb253c008802311a206b4629813709ba1d3c3bd88bf12b6253c008801f18b2032462e809507062634a33893d1bdd1dee0d6874f18a60e0c008801f0ef622e446488c718b203244628b8511851dee629888f0ef623c2447c74f12b6050c36e8c530a52004400f801918b20324046888f130e34dc4c0488f82861b742948469097e45ec3c08817074a251a3a7cc53142a223c44a88b1115a050c62c881b1155137646881ad18a61d3c4a784dd119618c48628a15111e22541a886dd02864a3c39744dd98a61b8c61888a511ba22fc4a9813f059a13741b648cb98a622d447a899111960b3449e84bf122b46c489a48d18e9e435c45288d1122a245c4cb865b002215b400f856111ea032431190e71319245e1ae9526922b2344008801f019225ac4ad894b186631646f388be920f2374059894a91a3229486b894f12c62374881851f1106431c3e990ef1dca252a3bdcc5918b91d3e4a7856d0ad2158439284d10e9e251494f96130cb2188c3bd88ad116a22cc72588b08ef72514008801f035e03244a5917711b91d3e1c18011003e006462c80c90e9e22a44ba896d11c202cc3bd81ad1182314c046807528d235a23bdc8a912ea02cc1c190f728d237fa3a7c8dd035e43dc008801f019231641c1894b114a251c97189528e4b03fc4ab44dd92621f6220bc32d1269040e26092911002381a07fc94f114a105c26e80ff0206245c4c4850f25c223ca081c10311fe252c21e92832ada208c392874f069e23823a7d56912d5040e48e86f724be23fa07fc4dd0032007c07488a50a6e253c1c1838518be117c26a85d907d201bc48e8707087a040c48389150a1e12ec466853b016620bc3bd80fe82070e0c94b8707087a1d3c98488d1104620bc47393e50ef618bc07f810301620ae488b89248e9f31543a7898691a31d3c21e9309104620bc9f2877b0c5e4bdc08180b50572445c4684c5f87064a5c21e92f518be035c73d894b12a60e2c4a34c5f8e0e0e0c008801f120e2454482838b01924b14466491d81ae23fa26ec53708c6006400f80e9129e229421e8e7d11fd105e20b8095114a252c287894f087a137445f921f104e456c8e0896307064a5c4a984bb1b4a44d226ec96b082e14d44528537129e13640a494890dae0cd44a291cf06a2208c41791090fbe1cbca83862f123a176c62f82e32675105e4a788a5087a14dc1c18011070a0064231895b082e13744a3882909aa0f941f188590b72177c045891d18660b2c8d7896aa383253c45285111296473c41290c70fa643bc46e8ee5870602ccb089355030613b408a870d0d4a11dc3bf89529b4b046c46e44dd87064c244a992972ada258a20bc53712b6253c45283bb08ca47bc45f84171046559a20bc3a5087a2004772841727d618c48e084dd12d625146d291d29dcb442440080d301ae23fc619935b12d63b944a251ef8776229421e80110032054403a961a9b4b473c41180d71b4a125c09f947712d5473e21e838327c6473a8e9cc3311fd473e9848963252e254a8e0c62f0c62380c4b551a9869a4baa772c351272924f608c8ee5127946069138824a2d7144c8d450dda1ba1c3a369c5250706004401186d3090d3a1e1ad93d09bcf004400c808d0706008c00f90f7026e379c4718085112a0e2c03a8d969bcf379c50a90e91301379e1c1811b1d0e379c1c580b31155445e30f868e8da71b4c89f50df8706004401194611b721b4e369813491d70e0c82a9001071623aa45dc923117539f606b8e7ca07b3e6c7db82471fd5403ea3093411b713fee29985230dfa47c40c04f1f80ea3c7c26a896c9e3f0e0c1c2806f00ea53044b6492380ea01cc4914ee58706045408d8c3513213b4600880231da20cb409a4ed18dc614cc1c184cb090e13dc9af90929cb3456cae74e0790464e9a701c6e3269d317e04485df26e124561c180110046007c00c890b252e24524c7cc5f11de147c28c898e98bf144462f4d6385321ce2639c5070e3931c61ab93d098d713442978c6a8a5b05042964c6b8dc6424a634c6e32a39318e35690de98c318c47fd4c5f8a26143462a41998dc606646184c5d8022008c00f8019010a225447388e3028612fc8c0807507161e1c3fb952298b3116c97a498f8706263a4c9d62d0f1d263e4c99297131d31561c180110046007c00c8085252e23ca0ccd1450332435a629c3830022008ca308db90d9a04d2628c4bf29c9313608d9134986b132c62f4c33829251da098c4cd026130c629784d129112e0e113959e961f046c7564b09897a24aa581c4ff09f612da57fc26923492a16292913e95071874a544a818a46151a524c8210f7d27d6025831b03c927ce26886f293e3310c08c92d4861b167418649ef8446562a4f6c5e727ad18ee2f4863a933b12f4919932892530c54807827c924f03b46b147f1ab161bca209c3a507160fbca9187f10825127e1d2849f2a451e163c28383252d216e2ed868e8f0b132c76844e5862e4f7c0f4449ba6fe07aa1e3c63124510e76627839d21ae49840d78c41078e484c22a849b1366) (ReplayFast.packedGroup 6 0x12e41a686fd06c20d1421c847910ea13dc28381a9029240949c786fd06c20d1436487030e0a27947be81c90b6615d445d80fe90eb1c0c17a882a88f31c0c17a86fd06c20d1423c882b86423f1a23cc34d0dfa0d841a286e31d2510e608984b9069e1bf41b0834511fe23ec788834d09ee06dc371873d224605a48a04113869e044c37a8ea715ae2ebc21c8875176110e6356851f0dea13dc4e6882b176615148c38bad17522eac25e843908f13a9e1a6850709ee3b740d1813f0292414c7538b2719a2149c54e4edd82261bd476e8eef0a2e1ab443a8a171056025466c482b905645f2777cb2719a2147c04a8cd3235a285276ec6fd06c20d140d681391d4e2c9c769d36515393a9e09c81130dfa0d841a2915925ce293225cc34d06c2141c25384b9034605bc26890889d271cf4636c2ad1ef912e6089834f099612e437a8ad718da2eba4b1c7030e0a58844f9495fa2462792154c51f0dea13dc86390ef030e4834386411392c60aa487486fd02262a8c4af957e98171bf4a8842a98e6a0aa44b1c34f02251cd638182f485531bf4154833718150aa60f984d90dc61bf41b083450e061c1427f84f70a660aa40b4816302da577ca44806b05761cd47bc8daf040a1bcc2598f2c8e6b43a437e8361068a1cd40fe914302251cd60f986e30e061bf427b8dc703ee1bcc7a784b3a0f21674ac642bb8dda4ccc74681c71ff50aa60f986e309fe3c0c39a8f0d05523bac1488ed305763c2437684b3261e18de025959c857716e40ff81f90de6364c4f78ec2855307cc29987270576258c76982a9053a01a47318edd0b5e027431b8f0892c707ec0fe81f51b263c245c18ec292bf147466241138dfa044c5da44b39dfa3a0c1808f0e87d316649c3411386ba0fa487486fd022606b466d8a1b0dfa144c8d6809519bd044e25986fd12be258c38182f506c21c1428383390dc64b0c74981130272132c581873d1d43132c371850709ee14cc2d88eee9d270d8419c86fd12be258c382870325861b8c28381a909ee22fc84480e509a21cf45818547055a448414d86551e6e077c11744b386c20ce487486fd1546046438182f506c20d14259813919aa3a9c75091eb06421a94749820b1d1912ce0a584b5094e13dc9c786fd12be258c38186c922421cf21f4d0e90dfa0d841a287030e0a141c27b896312be0d740d19377094e12cc0a48aa302323a0c19c8139026a4b0c866804d1e12364c78283e9078232e2874c6fd1659439e1028f2ca1973ddc7d581f503fa07ec7a58fd71706370a853c13925cd41be0b68092a0db1644ae55041a9260312815c1e90016531a802c6610bca0ffc308500183fa503a7fdc5930ae93ece3e2883d0b7d21162aa82368c6f17a4a0f86650b421efc4108636817f41b405f47e388ee026c42287e320ce50e27c2c0410446564a7b5c75b24613cfe112959c9e7b11b4239953a9e73010ca2d4ee58afe07e42d185c09cfb19fc9b44e7b8d16151a237c5a908dd317e1e08c5e88df11c4237858d25f9393e02980f100fd38862d294192a6e18e270acfb31c4e09347c24e0d9c1a093c12982451e7138367068e1504863882706c24704a23832725d06b29a244fa703c44f08a634626ffc4bd2329125e24b882289af135c04490f09a2f345c22584471461345e51684531a2d37ce6f98e4d20020ff48014867877e219a6f9cdf3200a0fec72b4df387f20ffc7284def888a374a6f3c5e9284e41bc11b4db1805203e403f4da5a082150223fc47f1e790e661cc92df2c0935a603a8dd482030b140804d378d064da2437c35310dd1ad601c86b498c712d4ae34c618a3255fa62fc02f2b2d252e262922c923b00ec4a5425f84be2472392c1f30e49231628d88c4913f131444f4c5d8a1e485262cc03b2c5111ee25f847a9867131ca5b4c318b0657325c2c24f2b110e4e2c58392963b091ca1149f38dc627ca31fc301273118962f6862488fb12fc23e43f387e618fa185c30b2af527be02089ee958f09aca3a4abb84f24f52520cf3f01fd133626692ee935714dca4249918a2a495a4c6c52326c5262629094f086370c6c0258134872700ec1c948798a3a21e427584e92a364d5243cc51d0166101c94987fb09da21e438749878166146c86390ef26aa060c2768115219526060bb94e692d744f487c4953a3be04540c9c1450325253e549811b1639252e2c5937303a5251e025831503c924f6024945d27164352498c585202124ae495934d1ec524ae01983fd01de02fa492c25104a637ca491c2fd06023daa48ec30f11911d262c38748920f17cc85346d58aba1b52474d3bd1d2123462188a40919726ac4d48ac708962aea464c1e703ca1574005823e918f16149fe48c5886a528a461c36f26ed22fe32b95fa91770d7432b80e72555141632b814906ba039cafd81a909621412458c51313e1227e21c92a2911f12949154101816204020cac43f06aa0652243c0751ad9105e0088019011a007c06488c112ea238445490e912d90c7e89f831f090d03fe07f841711fd1c964918079115514b645d889e882f223c392852f01fe253c4a288dd02ee22c44b588c3117e314c4a98519082e060445286f50a5a252a20bc8dd1186314c4a988bf097e05dc29189631256105a461c8dd02ee14a49e4947b1b62254c4a583ef11d21e6490548b18e4a223c4a280ff2582)) (q (ReplayFast.packedGroup 6 0x4de4aef894d076a329465484370b6f01dc50644a78a06044c154815f195e25143818941219e13dc37a873311da31d41cf8cab09961c14371858f0aea16dc37e8345141a329c37186f30166060c8638825244a129c54a8ca5076625342fb8e828b6f10b43228ca90862329a1cfc51f0d5a04849989049102a203c3ca887703061c441fe8ca6855355a40af873311da0aa42db8cd9100e2ecc2838e87154204644ac95cf22b21e0c8ad8cd3218e209c1cf8183244a1a94a3183fd1985201e40383351541201e2618ebe8b6f057cab4895912b60aa4476873309ee4a7c93e8bb3154257741a689e50666228a190c4cb0b1d0aa60af956918fd057e089870309ee1b8c0af8c75126624d41548b9306b6279419084cb100d0c860af811318ea0aa45c988ed1fee2a2c63d813902363a2c4fe832105960ccc5fb432186f63a7a154c11302be31d437188ed055227f427b927d1516050463b8809260631e2154c8ed02be044c63a8c7d05520c848eb85b1866a2a2a190c935126613dc37184cb0b1e1c0c1a6912113c90aa6476815f18fa05dc0898c7518f6406c41290c7066a45ac545415f91da1ccc089815f06420aa465585b1220a32b22d8c86d152a13640bb86e309ee151c2168a0d1612476c652878b08aa4ea465442a982261ccc476815f064221b454a84d9128a250437e83450dc61c0c38284ff09ee14cc2c785750552414c506894d194a577c0b4816d066e57e437685b10b6e0ed42598bff13ca32a441b85bb01ae0a5c73b494d8dc613fc29983b32bbd0aa60bb8cad05522094ab688ff888e329a436c1772bba21441a6878f101e4a6465584cb128a2504371870309ee2794403c58f22410c86476815f02ee1ccc27b880724fa134419095dd24421e6486391db05522a72190c73311da1b8c0af84f7100e49f482984d10a8e10b4436870305ea063c63584ff0a660d344f2833306ee0dec45189a114e60b2c7d28655064201a47b748a389ee23b40bb87330a3e1c0c08c814110a23afc43990db0f1613144518a0f142a4a5489048a389a213dc2a3842d0dc61c0c03993a9180a300c2c78c0a90db05dc45e88a310a21e2c9d493031299201e476815f02ee1ccc4038955220a254426582a9104a310c19a88bc900f1b8c403930301fd201e403833510da23b40af910511fe04e49ae8a9c91ff21b4788836f13ca196c4b5486d91da057c399910502ee196c28f833506ee0dec7db886d09960e7c15486ed104a3f9c337853e90db04e47694807866a23b4399815f02ee196c28f8a9f023221b4428834d0f1e2794407929913e1057e403896311fe057c4aa929f11f523fe4ab929f11fd057e4b1880702be2ec47fb8a9f06b62794399865b22b227c6668896ba2460e7a0afc963100e1ccc47684f7253e49f482984d11c06273408c9159175e0ddc32d839f0dc60ccc1bd83730dda2dcc4f2807305963a846db8e9b02be2c0a4b1c80702262e9c656835d12c5163e2c786c90de5258e4f28113128a250427b854b152a1ccc4b19159224632aa403c73311da147c08986f5100e2834229853f104a43bc3878607194d201e60f8ff711da1ccc37a84f712d61a9435689f12a8a201c4a849f18e661bd44768ff712d61ab4352865b073e04e454e81191cb125ae28f870d13e221ec4b589a0983f0cd447d873311da196c28f86f514c604644f88c1f0d4a0e7c5d74e03953e4a7c53148ed91da380c749c335149923b64768e0382262c7a1cfc6e309fe13dc2998ed10996450489f86f3271e0ccc02695710b1e04241cf85e091db2364476835913ca1b8c9818b1102a21ccc7018b27023a4dd272ccead16c30ddc74548ed9cb24a7c371930306b2279458881510e661bd44768e0318a22d8272cc6e326060d644f28b1102a21ccc46c8ad71c06050486d8b269c07132c32a80ff0dc61c0c28384f70a66448481d8e59228133361bb8fda92bf047459b47338dfa1ccc5964875aa421a3c2c7c5910b1e44fa399c7331c0621d2399c6fd0e662a8c19a887482bb0e0ca3b815d28e521d608986fd19611cce399887502261bf408c895f1962336c98186fd199a4a7c5da84f709a2151c50d842d24e2331272cc55b09fe13dc9c7913f002a04241ca92e89817115485a864e92bf21d432586570dfa333466f843b244a396441348758dfa3202426c00d011d129e289884c82271bf40898c8109ee044c25388750a9631f4288895f13fa46b463f495f812a21d22a5c1ad0a9521d643a811321862c4243ac1131725129e089887509ee1bd428384a716222a2cafa8c7c894f0d841a6834f16222e4c5458c7d0a3e050c8448c43263a129c0a5882518f6478c9c748758e060bd408986fd06c20d1443a8fc712be0d744f28fdb13fa0b347db829506423df25d6c28f1f35257e27b905306c206ca43ac4d109ee044c43a809518fd21d61b091ec857706dc78841138dfa0d841a281131fb61bf41b0834518160aec25cc35d03650aee0b4870305ea0aec37e84f7066e12ccad642bb89b21b8c381870509fe14cc379816328ee0aea21cd0e71ef1044e1a7834d0e0613dc25c81130872414c4f288750d92257c0d688ff11f644824afc4f7069a12e4089843910ea1c0c17a86fd06c20d14629895f038e5514ad6495f869a257a43ad141227e27cc1c185912bf255147ff4479829206b40d144398226) (ReplayFast.packedGroup 6 0x46c25f9271226a456c50c87d906da0cbca815271a4e2245608d84bf122949c663c811b097e44d48ad832f0fb2499ea8489dea2cb499c5508a9f0a3246b44d044f389e645924c9c11b097e264a933d26722ce3362933c11b097e499c50b8915859a2452933ce5d1885497e29192c90dfa1b1c4f9871d065e422a92bd2a10e1d49362a584f908f141761a8905ca4673bcc65f523183664ac28f2c777279d2dce8be91e516e548b68a88cd69a37111c2208d1aa42b44f493d4ccd86ae33328f1c447262530be19a8c2e9b1310c42198d30985f362459349a7934e30ba725c0092c2d153e22a854e9b13392c8f18d88a41b06bc1ab80e72695478e8f18523035e4ac465f8a150166382cb0c8d9b0666269a6c4d1e31c9632fc54e8baf1b12484c65b8a15088a01d490a80b3241a33226c4ce4b153a2ebc0a091e30a4632fc9168cc929fa285465b80b300ea0cb409c8c7b1c1a37c4b0c8d88a45b334c4048a14a42b3b2c50a520d88b23944b0c8dd89c97478c90681af1c9646d454e8cb7197e285405980751c1658646cd4e4ba3c6483466a9615085a32fc50a8e4b19a5483666a920d197e28545d7921522aa55cc66b52258dc648869f39464a42b2ebc7658cc8a41b05dc5d751fba942118a43cc607089621e28f1cb27153a3344621882722b60cb48f151f7885647be27a85030e41478eae78c7aa39706d478844dd8c5e1372082c183239604128e9c32d18f1473e9bb80e5034d472628990f8a33302c416091988f63044c8de46358c6a17943d85179828a45e28e0c2cd291e43e2696c113258d135e69685df09ad2f968a88be4a3774b443ee51b183723c428d7c42b01fd46561a884c306ce4654879519f86b631e28cac4df25b945de06680b11c8945ae326962aa17f42fc8804e4b8c0e21e218fce4b20d60c7a8a1c51b0c0e437637b90dd21f5100631886f70a36181c1f792290ff221c42004e4ba72e392ca589542a27f134c0d6814902e5194e03a91c902090e4e3298392a237467c6d05119808e56724afc1cd038e3a32154c2a912be293a88bc441257d43a66e58f55040a3f9a873ce451fd609347cd50dba1921c7a15ac36f0569433679483031d1529fe6258a7f22c62c0285ac61b252e455c026921121a942b6a59933f0e3d417e55d83292655412649e83e6a08b01542d1936ea077420ca074d8f805e363a7fdc2451f293fde1e088069f6b3edc77acef51f353e962d780649f33036c3b787c69f2f3e6ca718fb69f130e141c3842301fd3b562518ed49f0f1af42ba4bd9814608fa081c62f1792040c5ec4b7998562de457b902f14f137fe28a8dfe9edf072c79b4f419e6e1a3a35ec5250dfe1af43904f3b82be006c0058525271e123426490d48bff451c2ff4f378c9a03fca2c4f3582ee050485681849e2b3ed472182451f313bd61228e449c2b385477a8f15048a38fa78acf971deb094c1238e1e827704e4aa28ef48043003c010813a9deb44dc8d04ee38172280a764c015001204ea760c24301462492706c12102322a726fcc0e507d91016221838b0809090e0188df904863bd26fcc0311dc5090e1218ec897fb30f45fe49259bf22494764824f1c0937e676095391bf1300e7068c0298ef039c07f45b1867a16c419e837718ee2e4c0a88b111e2a31ec796c13926b13c561bb833d0a4a1b1426588c3271d31de19e8b1102ee3c543cc90c7293231da78ac1772416488488d8c829e1b30146634f0986aa2e4a246c52509193bbe090811915893876121824f1c45383e7778f429807300c70782551e69383e707824b1c393bf600d800d018d3bbe7c482491c5d3b7612a8e2e9da7002c9d94e179c2e3d0c1228f3a9da31c6c38b90289d7f1adc36185db2b013a9e2ce92fe9d4301040f24e9b85ea0bcc2b5801b047d13c627884fb0e393a1e15c80fd01e2378a715c2b9277609441278e569c073c941bc8fc0911f0c5c9e3487b911e481a3c9c87b0f26060a612cc2513d2111c4f14c2588a611246124ccda7a2330e27c854a98f31b8c08987388f6316043d84c6b8dc6044c97d4c1f8896181c2c74c0ba23225aa602c4492612048441290c72375300e7068f411f0e092471547ff81661e4c3ff927f26a92dce28f844b0166181c2c7935493e358c482f492b84aa24aa4b5c4d50dc647ea4b1c51f2499256e6dc916f2145256622c923e92af04848ed8955a08a4ca24a8c3771df5253632e9434926b160c01a838e8ffb19743fe48ed89aa0ce418986f2914715fc102901090db01540fb807e906f156ca22480783fe1cd23e4c09b03ee09246f346a38d6e1a8a3aace571ca219a4729473580521d52399c0311c0a3b8c1248ec88e23164c11085e08e0b03fc9c186588e07166413b87c88c8b091c0788b1d250a0b4a2fbc5132b42060a2c7c4eb09da588c20344ffa73e372a1cacdb9072a1182259c7030e0a44849c244a7999a3c52249c1c903960ac221cc78b0926583201dc03b108510de0049286873f10e46d742a982420464556415f801649d2089c15f02260aa4657873311da31d428f84f7073e32b48c38545194a32a46538a0d01664b845d3854b152a046403a9360873f044c15489450e0625040af8caf219e1b8c63a86fd068a1ccc476851f0e0a1bd427f84f70a660e7c65584cb0b1e1bcc2ba84a7022a0464a398a9507120cdc39a8bff0966))) (q (q (ReplayFast.packedGroup 6 0x31341a88bf7058e57623e7cc7d0242301c16383630fae431c0c180b319811cc67868c828c273cdc1c3932501fd171612a8dfa871b001c81182c307020e342e2923d19c5171625d9515104644248818612871b336c66e877b18f90e061988006864f17149b68082800f02bc161895d0702001c9098a99134202cc1938a8b0242169c54b432793422a64930842d2426576c19792bd071a2a5c28c838b0ffe1f744b0400792ba0e0416180af064e001c9308459085a13449098a11028632d47638cbc864f046c9098326870325741618381154a45445514651888a01dc9e74381858602bc398811b08ea0d841c086508e6347ac352832502360c9e1938cc68df71bdcaba46338242169e4aa8182871b29ec55f89ad0166146423a8ab9230a024c25e844500ee439456084591bb10e06197915110360d44003915b184e28f43ec9506864f0c9c0598914864f1bec51a43258236134428c845b0bb21bcc258960107c601bc1c4880d02a501662ec84d521c5001e25f811b0a56146423491eb0286206c36e83510df644ac3c087830e9a1fbc1bf8587071a1f3c88490c706460c9c1928187238a1a5c02c85a702f605e439880070e9618cc1c049159326060a309c6551905156627691a2815f156448a80af05862f748f883310c262fc4a358ca097bb02bc1618ce106a24674550496186a20d8a48ac0af058645941988ce10c27313463f40af92c2156438382c30c2624548f89039059a0d841af949717ba3eec7ed824104de09a413882591c923d747fc80af1f392f761668519233124564b082c3122a2f749418519235a337248ac3310c2725842ac82c312ba2454748920e815f02cc05786132871483e5528c4d15153a4623a8139059a046c74f8361250a3ab41a1826f04d209c412082591be23a4475c95ed1d3124561668519122a2a94363887f8a461c1c8cc835106820da439087d50dea21fa8f3c33123cd2586161896123cf27f46268a1c97bb31f46268cdc92c30cc44b089a092af05dc4ab49618586491450e495d8586257454f920f154925761618143233a4c741a88cdc8fb757ac5cc45598ab21f6c66f44e3897a138a3edc55905864544670455985861f6c2ac8ce3066248f22acc2c31546338c4ae89610ab11f6e8a887db24fe0b0c5ee9039859a479c5db4bdd97ba408e0d6922a97bb245455247db858628723baccc303410f2622584bd00ee16ec1c593cf0eea0f22397c6dd06a20b345be91dd218a1f543ed8bdd22121ddc397862f17aa112c81193cf01a601dc81c8bcaa203545ca7e486b8a3221aa2acc52b08d2050c25f86dd10361e0440b83510f9e0c9c2d391eb06461a5c3c185c7221214646268559220146661a8839d06d246643ea84ed10fd4a16039961f22f949161a8919c8f2702c43c9954a90d721ac922847ca4ff0b0c93f8cdf0586336c671851906a2470450d527fa4fe336480d88232212440c670527fa4fe406c4119109220614648d68a1ca4ff337493f8a16a50714641a891c0a4ff0b34abb5277851a3e6a938c1bd1e21253e090894ea47b3134640522b86625442907c351221d313609095d4903712fc62646fb8286206a2acc6fb0ab147ce88490c7238a44028cec11b097e58ba8c6c3a5085e200491e512b8a3245ec406c80d08f53c3e1ae8f0f26ee03fc6fc4f0f86ba22fc07384b5034d3c167418f0508ee3c3a890d22b0c3246326c6c73d0e7612d4adb4365807a3d4c06442c385860d9464ec3310a79326607f84d90dc614cc2ec86ed219e471c238873905e526a60b68f10927309fc88c82828e7300540a392e8887309fca70828286cb0b0c1b284d10dc60d8404a951d23d90d96161853d06ca10e416186e3065e589c985834d221e29e490790208ca304e41a28eac8a7b044c8ff443985860d94371930b069a40bc88789a886cb0b0c371930b069a025433a42c38ca214f41618365066210e437181130e6e195ca358c9d1d96326221cd1f317650d968f983310e710b0e328853d06620b0c6c691f30a66044c29181810dc61cdc32b888111f605dc1668c79069a0d943528439225624e26c6c33106c20d141668c790dc6044c39b82991f6d10e60bb84388587194429e8331058651ac4fe42c38662044c8f982c3113a2264440c6e309b22204291926121ae1cdc2999279224227cc38e8471066e058c1ed908a85871b8c1b0833102261cdc63c8345054a0abc15582991f6e3df473c8f9b05860b2402b809d1b1a03642aa876b0f7208da440d3e7233910e68ed84391101467629186c30e39281e32b80ff22411ce64ec946b140d14f632887390a7a49c48ce5275a2924b1a938c3312492337c25d947918fd14f639c8651066214f428c91ac8a7b12ec28c853d105e1f7c9389145069a0d9a938c9fd0caa286a39cccd924e249d493b82cd0e7149de4eb946b140949d61ae8c78a4e30cc4328519d8976146429e882320b21f868108bb28e73479c5d8470ba33a1c2a33ad10f1761195609093748ca345949388aa124e219441b081b320a613dc963952705323bec16689a086cb498421692c90c5e45141a685230dfa134437183650fc11946938835d0dc622fc07f8c790dc61cf432a865109a21b8c39c84f70a8e10b439e862f117a268488f82cd13e60db42dc8674a4e30d8493881b3023611d4745813906223c42938c35d18f2) (ReplayFast.packedGroup 6 0x1b242e886f28dbf10bc93446d78dae194e8a886528daf29bc9b58ba48ca74654536460d838e54c447b4605a29244722facbf122a22fba271c35f292e3f6a1cad15117ad0e363988bec82670cc4038838d034a0e545c68aa102662a621cacbb514c61b3426584c31886208c4129059218e1f4c8778bab0bea1f821c6d0c300e22ec20d2c00700e2430c5d7415ba1862f82099c5130257111c5434071800e0d84099807124c2148c8f8838d0d8a477c94b804d0256461c91a895b20d643542b1859b0c1a0d0c61d815f22620ba43ed80c9045e0a84140412ba3be4a5c026811506c247c427186c524c213440958339246a1bcc36b815b0c0a069436284d123be4a5c02692610a6a148c8f890df246a1bcc37086e50962551409a870705720b041ce901f0e3a140c20990d3072a077489880e7085608bc15590248c0b2a9467082cd085a331c05984030ca6333c22a8cba82b754f450e412ba3be04548f884e321be1814095815b034918368ef9297009a1b1486f926109a248d437986e51b220cbc61d8f8082b7477c930870709a20ae4160815b073a00740e58341125104ae8f884e30c0a437c93084d10c1a477c94b804d071204541b091f109c61b1486f9261085a134409592350de636441978c3b06c61c042cd87d722ae4a044c5412b869a477c0959297009a47c427186c521be49842688967246a1bcc25a8d910a0e4b2a306c2cd132a056a302d1df022a437c93084d1143a18140ad91df022a0692302c49d1119056e8ef9297009a1b1491a86f30dca1b8419794bb02b50e368f892490c1a498422c8523230e335c302852b153a31ec65b838d1991181650a8cbf0166148c8c395db065e1812306d24923e2335c3068a9d2bae31ea306ca150d8e183236dc351217d183666990f3059a137c43f4605819a269a038c133204601c226dc81b034101c609984db00e2138c6718aa32bae12744aa8c8080e304cc26d84d109c6181430685050a4249742168071154a2a6c54c9111016614a6352840280e34544290925d085a461c4b28969198e32ec66780b30a52100c1d280710d9a320a306c4e322a233845b98cc68c0b04cc27191511439138e1ae8c790d9a31244f944db800e335400384e309b5141622c80e7262e4962271c0952459136e0038a15197e147c4ae8cd2871b1b7470440b78d4a31641824071898a415421681190a4255ac89a84db02f605e43c187870dae1b7c36d90c70fee0c840c1895b016e1a94a31860d0c0a0ffc3a58071078904ce0038133071a24542718a15197e49ec411910923163112271c91519a10e36099838d09c645441a889611989138e8a88a1a871b203409941a586a2222c1b44133800e0d8409981a5071a138c94b83890a0a2872271c36109c606923edd2970706477c362852522d242d442d44e3871a33720d2d24919ad04ce2718133034a287428984cb19c6331c293d27b170e31141cb8825022a13b41c490ef2a321c32282ccc7072f02cc8c1927a834b138c66e8133919604cc04a8505034a144c1cb91ad19bd0e5e2828095072e332c9f1882f0fbe0cdc8d58c08872f144c8d641a59432284c50d843b2ada20bc3ef833724cd04ce04a85270a2604cc8d687db154104ce37188bf06ba02541b081bd09961b3423181332282122c27b84f90e7e42240d2813f274647342898949072d04ce08a813322c622f47874527812a132c4d08a191436050c2618c430a4e20944fe90c70fa643bc36685f51421264e3738a069197025466d851f142e33044ae8cd889c7001c66b8007142a138c04a88ca92c3443493d48cb997e02cc289927b104a431c0c48cd5183e334a097c0b30a3a132c93d8b87104a045486387d321de4d5427584ed202e0e2424586a50d9a1c346518119159d04a6094812f01c90e5e9b48361037a1b8c26588bf1e1e0a6c07f9123072e2af446582cd1de10e5e4a59163235a346408a8397091525760598c1f25a5255636695ee922b477c08a95d491171f548f987d6903713e40ba9196893b0d4424e480da2a2336a24ed52d092343d41b3849d0922470a3ffc0b729211fbe0fd8f7c871b1bf4371853508da132c29286c523be4a5c82b87210de60e0c8b78311209a05241c647db9886209c8ad95cf18fd1e8621280fe8ceb48bc82545f5888e181c6d29219238a0e2484c44e3800e3342209c70123be1b14265846d271e5514084913722ae4ccc379438daa8a044c37191390e6e132c23685350de64e3c373833902fa17d21c0c4bd085e104a161c6f718a102be08a90b8800f02bc1c680070fde0e04161867528d619d43d0926108b2484c0bb85190dba40840a28799218e062427180b313f9138e6498a0309c632523d0c6750a3205dc81087990f42431c44581892206326c0598a088ceb19d43ed9213024227345d585a717511f6e33a812106a21dec5ea89db0166060c86387d7066e0d8c1638b7c8ceb146423a89cb173202cc33a921324c22e5c3ed8459097a2e6c8728077066e2dc233ad15117450b0e1c087ef071a0b0c33a817706a6445433a946b18f919d6a4b86748f3b286c65c8cc520420b1c03b844523ca1e723f7c2c3071a2edc3ecccc70b5628723e7c6e50dc22a0a398d15117d50e361618519000e0e348f38331066e1f3c25d87d90e611f3e19b833123ce47c466e83510f9d169e05985a68fb3)) (q (ReplayFast.packedGroup 6 0x29f40d790f70a921bec6174305860a11e426dc335153d11e60038cac860b11e416e833514c606bc87b8c2f02720ccc5528aa315161ab409090d11d763a7c43b86ed0f9a3adc182820314e511e647d8909035a243448784db12220d3423c84f920a524460038c75000e493c4418cab21de1ab486844db922206b40a4852109b6526c1a6957d18ee473a488c0071281243e0038cb089b7147c0d6814909a6001c92789451282220c86390ef21a21a94851812909b524360038cb29213001c5d34907800e32ba47dc007152923de5c18dca9197429c61748bd8166303a451c1f51ea922667d482fd1e85170e6db80eb1cdd00e601c85c2911b4354143488b87fe3faa099c51902651c2e304870b0c0921fe6c08eaf01f237b2434c075088a4abc0a94861a26230ca42dc07500ee29ea406c4c70a424e24064815f13111ff603a807714e5139627281e48fc3169431c474980721d22091c03902451f6e2bc894c8fb30dd44a847d7813224aa3cec663286512ae2558c628f0f07fcacc4105870a04123bcc02d11451d2e1ff89348d471b84351426584ca241a23dc51908f51cfe0178c308e6315fc5c2472f985e2cda384c04924690fce22b83f28c93190c31e864901fe15d2374d2c90c7a190cac780ff21911b7e18889288813146c20446d78a364b32272c30f09c9194e0f98dd08247161c09146518afe501a309d3530e3d18362d087fc8c0b147c4c045f59bba4d2407889268b571484263828704fe141e051870889bb49ac3c044d7881e3882259c0ed1ae90e56917900e871b0d74057412f862204ba0d2cdd71bb104be18990a282570fbc36f41058ac215c43094103870a0e1c8d740af89664642038c6e30e621b3435c81a4800f001c03880af020604ac09795f90d8a1a94082838d21b20cdc1ca835302ee3bcc61382c710c10e56afc86a521b21b1429091870f3a27aa1c6c1050e4e57e436486b90d8a1a9482a845901fe10b4290918706620e341ca833706a244445e58b7d00ee0b1c76f4395872a2f52082c105066214f43ec438d8dae22640d2c6e3022653a2082d05508b210b4290918706620cdc29e8bd713ba2f345ef8b7f016601dc1638651020a1dcc08a87d318b6518209dd137131904be097813b02bb28540bb9232827704bc095813b066e2dda09dc351142a32fc8a882c72066461c5e487790ca104be0958a15197e16ac64e8be682570d8475e91290256430c5f2412b86c213448f684f723fe3af466b4103815e06940388103218604ac097960f0be904be29091a71226244437181132bf2448c39b412b825604bcb078bf30dae0cdc397412f82561c1c36b851f12ba0e52095d5f90dc614848d381130e6e414c0ae88fb2245040e0d280af00e20d8475e40af80e204bc09581030276144c05791df022a0e34244815b09ae1374aea891889bb122494b86c5066e41e41c184cb237214948b491df06c242d40b491a109e2140c28395f706be525c24e44d782b6477c08a95d517490e361b081b706c24804632413ba3be045409d848902b62ec41a784d7071912767898ec505fe3bfa1c6d1df022a42e428e8d2682774a5c1c184cb0d8a46e4292916923be0d840db8bb1071a056caa29391069e1e1485a8339234204ec37a859f06be0d0c7898ec51dfe0ba417f87db09ba327a1c6c361036e477c90094c506be0c447814103825e04ac038800719a2430c65f810317ce0d444b08a148207242448592c92b1e302c08141338a3a32fa095c071025e001c0958133071a127430240af815e477a302c15b23be0454aea8bb6871b056c8ef811521860e3226bc1772172137c99a438dabaa2fb20add2970706477c3628525099611b429986e325921bf48df83210de617b437491390d4615d4aa2833702c2413484541338266056c8618be706a20e32099d145069a04cc861838d997e144c5f1844723760d9a099c12b228a0d343028d3117c205dc43082c9066e30aa095c13302560e3424ed1df022a579a1c6d1df022a12248b18a6282570e340998513197e127426b812b19a5135e5f18be716ee111c1a891bb23b91276099838d197e144c5d7834f23ae12740958d33262610b46c484d71a3504ae289812b197d127656291e315850e3637e8363066245141a681330a2632fc197838d02ee144c8eb88691586477453b438d97c62ddc533844723ba442c90f413382663344861848923be04545f6849d14d104ce37e813306c7477c188917e826734c45f0902120b21f541989145069a0d8c164832f16f104be038812f0266430c1c6853d0dae14f43068bf306a225845ea460d8a7a45445db438d8a7a0e32099c12f00e2001c09990c30c1a194c2fa8513235a1b5e4ee915113b5194e3068513139a46b45f78513022646b4329896117a5194e371834d0e7e195c5ed93e3105e0cdc3ef91ab16f518364eb8be917d6147c4ae8bd08267430c30281330c1a14f436b460d89960d841c6890d121e1b8c696955d0e623982302d0c3173a299c9b58be08267430c5d881330a2618148d68a6a8c0b144c8b191ad02322e82099c99b26d6272a097c071000e04cc19890c3025e1c9c329838c825f430c1b081b9175e1d2c30289dd025e2f5a302c6cd099611b4a1886e312d6424c398832f2372024c034860d0c091d2e36684cb071a243448786e30e6246e430247318996) (q (ReplayFast.packedGroup 6 0x62eb0782410696062c003824122ee273a0c5c5210a9505ee00380b101722882080c0b702f63374080833502022a4c0c58acf032318d41bb90d6831704041918a9302ee147c0c88c2f1dde1ab40c5879510fa527c55f432381722afa0c8c10109a22a4c120852103221a946dc9391245e1aaa0c8c191135a1c2c566410182ee001c55a8c9108120c8cb0792611a1210b4515851903121e443bb84db1a26040406b8d0108aa33e49768cee89b728ac930842d24260cdc67791e918350c8e2048007192205dc68a851f0646342409086ad03161e5443e949f19f10c8e00383231a29102600380b919f10c8e0038a2b0162181467c860f081105ee003817b15260cd4648417b816e001c0bd8ac9066a343a0bdc90d02f630bc090833509a229bc1919613159d0c8e28f8a6f2c2a10b455f80b90c1e1b5c2c793ac82f743dca3d81af14dd02de05b817b09b61a9c1918177187245541ce46aba7264cb2353c007188205040bb818f18de30fc1ce811912262144617878b0f1e148482c915b13f6496c80e8c6729fa315a26dc0b709b61a9c3e6818f22661ffc3558f108fff0cfc64047cd816e05ec19186a79906136c05b817b02a21a9c3e68d35016e05ec26d86a7298a5772353c6a702a2338c3e6c33f0c691a9e08c814102ee244caee8851185e1e2c3c7852120b2456ca5f901d25e632eca7e8cce89b702dc0bd890d000e44cc35381150232046c64791df19110c8e08c86a682f70c8c0bd84da864705ec05b80070646322c68181210f990c8e19191df022a001c3e6cd0f0d4f05dc24391890f164712191c0071a1a44cc687430586020c8a0bdc0b702f61c1c1ce830527920cfc31a8a93133e05dc7798a8e8c6b232c294c52923bd121e1aa9334860b24340bb800708260c144ff8ef3190d0c160bb83052312583c3c591db1429104e86b818f03650c160bb80071de6329a0bdc0b702f60c1419a913315450c1605b817b066a2a920c8c9ad20aa116455f8ecb158105ee0bd8007191e44cc648417b800e05ec0038d15028a06441828a2a8323147c0bb800719f228ac76580b31a02062422c878b24ba415482c84f51a12064458480d324dd0c16003891082f705ec8998a2882f705dc00391331de633da05bc305016e05ec3538635173e30e419f8535127605442438525252e1b142cd84130e4118d618280b702f61a9c31a8c4a8d4f1c1c1ce833f0d4e121c2639613174a131cb0990f7067e1aaa243c151090d1aae78483731fb51a9e383839d0c6b0cfc0a8811911963ab4294d2970d8a44e4026859b1ee24cb20bdc17b09bb001c63a417b816e0c140bd8478891f123c4f08079143d123e03a80731819100eab78ca8874f1b1409c417b8232001c0a18a0d074e32ac0bd917a874f001c930842d0a464a5c3628ca7071202cc4348403194a53f4654417b800e1e0c86381830166329a05bc305016e05ec63e8305016e05ec5d88c4b142e04641d383331e2205447568437268e372c0398c06874f0b740a8837706660dbc9ae9377063604d401f950b180d0c961bd8f1082f70e9c0bd8ba31396147c1928ba112ba2e62192c15117320c948da91870a420ddc243cc2f02722c3a192c151172e01d41928c2f0753046c2d3417b874e2ed41d38bb70dee314461785210752121c4ec817b13a253f44e9840113a905ee44d889702f6274a243c6f718a230bc44d88970a42461c4e9817b13a10ea624383a90dee3144617852129fa147c5d9895d091e2f3a243c6f718a230bc290918707532eac5d488fd11f205ea1d3c151035e43dc7968c2e864b272c5cc8861101a480a05bc305016e11e20bdc4c502321bdc28f956b02ae0c940bc817b0f060ea41d390c721de258c0c1870f0d4e1aac3ff43258a56050c36e84dc816f001c05b8b95178a2f1c00386f718a22efc29081511cbd02de00380b713fe001c647851f190e257464684871912046c43585a70d4a0c946424487800e321c05981510a42461c6428861101a121a05bc007016e14a451480b7000e14a468384bf0232001c0ab8783218e060c0598cf68a53242437b8c51000e32aa247c6dd0dee10fc31890470c6a221424795f0816f14a40038a29028611d408c800719ee02cc0c1878f0f221f348ad87fb203a054c676806f00e630642ef949519fe10d4b0880b7080518d637b92a50e5213ac91388828a53242437b851f0a42001c2948915120e246451086dd0c0e10043878a2310e2115488486350e5124660038919143d1006219840092331bdc28f8007098a28840ab860724ad2456295800724ba461c22c8a1f02861b7451184c5074a13760ab84dd2ad514a6484851f000e14a4483870d92ba329a31ac62f206d14a637b851f0a4204640a880070cb649748c3842d08b2218440686350166060c6b6879500ea21f467385290e1918d637b8119000e33944b7897319e2131436e863502ad24260038d1512123424489c4bf28f124260038d15000e28ac003811902862424488cd130a3e257467c49098a42001c67c91871456261c6778783203918d628f87810f0644248778963130e1ca438786a70c690c161828909153e0cd41828479121324449e491f11211244626888fb2c26298a37dc357035e0df2182c30518960c14627800718822444a3d927d036213e42a48c7117022e4437d8b8a9223001c6208a8914be) (ReplayFast.packedGroup 6 0x34dc1468fed283e3e6a3f6c6891106008429b8d571ab21634a148f9b0fda02ec3b185fd27fa07cc0fb8f7d0b5e12ac37583da8fdb03ac2318e79083e214205ec0f907f602f23b3cf551b9600d41ff874b04aa24743f681f70ece3df43e68969852639e24b1c03511a6258c3b1875f0fce419c4b48fe70afa0ef41c749698cf23aac7f68f9b0136507a488cf5503a61cc44884967813600d407d89630f6a1d7c7f39067129a2596a0f8fec92c3391401a8fb7004214dc7aa8dc112c21ea43b2896308ce3f8a4b1c0fb11a603124b0c1d30e6207cc0fa8fe71efa16348b949559fd6160c7db8253006a008429b845f12a239e484887670ea240143268fec92a3010402d939d044e023a4a6c5a9044e43b24a4c0051b6124ee2f38f9a926b081c07b93fb1f3600a41e0857d283a411441f8f7d0eb6566c495c29f1cf1244e489844714651ed61de87b49253031483195c28f6b0fec2be80bc8d03196c6e580210a6e1a047f1868b0d063fb43da8927881a117a3dac5e51fce16846e587b51fc241ac7aa90e904aa231c2ab87a28f6b16842bc83c10f6a55e2340c0f907fa28b41fe80f90cb600a41e183bf1fce3f84340906b1fda3d542f282550b0a410248cc2410ef1220e04d80991105245629b84671fc603e41fe891394761134516491183ea3f9c486d43d1ef924267ba8fe091ef3f8c7f5869507f223da47ec597254d23e61e183bf1fce23de17b8fe091a70ff41fd8feb21c23f8244dc6871fcd225e31385f31f2d222e05a8b54910b02b47f5828707fe1e42441d2771cf121ae1fe83ff1fc60f547f048699cf221861498f7c90a30a4c7f687c91ef920ae4d88a4700ea2bba406c6eb00d108ce1fe82328fff0a9c73c422d9fd63e6c2f381f3048208b410f82131fce0a147be939f0b4628bc73c47cd813203ac05d423381f226f2118d07b20ce4c8c11882331cf200142aa85e903de31b47f647b9813e39e23c8d06b1fc11dde73c82351ef91db64198dca8ed73fb47be85e51c410be61468e78811350ec6e5405781ea03c47f18dcb0112119a010c02100ae2ca478881af035a0be47db876d0ed6066c7ed809501bd1dae73c876b136d1db617c8fb708b63f8c21789b68ed703c4076877685f30b7c06693db1c89015e0108b291656015c7db82f9059a26da17ccf11035e2c7a02bcb2b1e2206bc02b819b05363f6c4f280de80af3c440d78e79031e0be402b8fdb01bf2c7c1a88b2e80af0a6414582911fda3e6c7be809d00ae1dac06f8631165d1dae2f4876d0ed61d1c3dc9413046e07cc2a5c24105dd0be61ae8fdb204a363414a86571efa03fc2a5855f05f220aa3c7d5ab1fcd1df67f0888b1c89153e267854e8eef372cb0c8e448eeb05243ba4443888628e2353c1f3045608a410e82111fce372c7aa8f7d0afe4ff49bd8ee489c707dc7be402180421a9c59484e309a247fc385c53d0daf13dc19891ec8c0b283c03c89de89df268c553807714e9138e271860509dd1aae0a1904306cd1a9e0108f11165206c456b82e51f6e29344db842f1fc6116c21bc45916421e5c592442f81f603d407e8436882b2d645a6842f16bd06560fe81f503f63f9c47b8f5480431054010819522520aea31acadd15b60e2c570460586be55047ed44ef978e0d7c9ff8fda832b008420a84ef16522b5c5268523032a53f459789b71642462426280751ec106560ca8b2e8b8b0e2c5904195936e2cac0ca8b2489ff092472244db852a3df2010c4ff0042136c56b458f938e02d45ac4021882a356437e8b292b0a148c0c0833111021b149d588d3038e0084ad6454b91b202ba28cc9b901ae2cd227fc41527922ca2277d3e10829136e58f953506be3f6a20ac41516522c8c5958b2d0c0e3fac37184d12441129e28d8e7089332eec3038bc4882b10545968b230a362cbc738887123122b5a21bce7909fe391220acb2b165a181c591441388262c2c5aa860f16d5104e18d839d0c162d5a18dc60925e1057e33585790ef90436003851d0a3e33da080c3ef0c6210cc29584ef1006220c24c8410816f0c6c0c68045020202dc0a881191d5a04e40af82412162104c31a810c88273914292824120aa131c1ca8f551b8209541248feb1f361a24a909428881300c478544059dd637ec1278ec286973c2c2e28ec2831b063418dc045016e09049cd80b11dc5063605b810102a2011408c8ead0636057c12090b1031a391218dc15f0272090482a83951eaa42c46e08e4504aa09247f58f9b0d125372086c241000e28940de80b11d06451c6fd4045816e0904022831b0b620d0a022c10102a2011409c834b02322d82022c0b702020d2c08c815108da0c6c29284cb23be1b149c78333021210dc1b78377094e01146a3810d29be3dfa18dc0b704820d2209ac1fb1e65011674587d9063604d47668045049e382a1a5c0b7031709041a1410182020cd40c5419182ee2e22080c101153d062e23c8101816e0904080818b279206442d88a8f01724e6a0c8d3c903210c8e3058e5683170cd412080cd134a0d247224101820202dc0c5817706460d2c099817b17110d2eb0784128317040405b8241000e23ec0c5832321ae06b44e78b95177e02c409081830f221fec42c834b17860b140668bbb1c5e182c202946d05de2ee420a8bbc8697001c9098bb90b4e2eea191c24106960904066817b1c89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33413f80a3019201247f0873f1fc6213c7f6890d1fce19acad58ee51c9e25ba48ec2ad1cf1243633f8e7d08ce39e41dd8e4e909f372c1288201118e1e943e187a320f6198449d45eb8afe3f8c73c8fed0cc6103c2f49027109e20f42f581f3135257122f5c5a11c4217047be83bb04263d4a000c57f0b463b9441c883b20f61e940f7800120211436a0f800320210f861338f9b048200f46ab8d591eea3f842868fed0cf2244c1e883e10bd607cc3758a328bd7244c1dd8f751fc2247422385ea8a1b199c28683bb0bd607d44864a33a99e12da2f5d32f123a1e9422494248a1b00f428681f303ea023c02f8f7c8a1b4cbc3d1907b20ce56ec8528f7d1cf2086ca3f40cb9eaa3edc01e8601015a14dc2168a2f1fce080c2f590af01963e6c7cb809714663fb433d91fd08ce18a42cd83bb0a1917ae29b8a2f1fce080c2168601015a09041338f9b14663fb433d936908ce39e41dd83d5013a14367f0932f18b224743d1850d2612419c41282370fa617ac2034a33945e3f9c2bf820314660eec1ea941d1fc220ec3d2932e946728bc7f386650406117c870840d1fc2409ca89932e945f1a1493649dd9b963f84ad589dc945b19ec8fe49dd805e15f4727936d2839276e1dd8201005a196c33c85dd1fda2fd41338f9b27ea0b4c002940a933715fc100802d0f521eac3ad881f1c9e266a44bcf550afe372c7db8201005a119c33d8fed11fa3f84ad5941d107220ec41f907b0f4a1d6c0e98e4f1f2e277473c43f19eaa3edc2c6868507e2090444b43f18e123f842c585370d0a119c1dd842d040200b430080ad27fa316448e87a30f521434984907b20ce1d6c4128e4f0fa639e4203899507e23fb4a0f952913b63e6a514c1f3007a355c6ac8a171fce07e47be94cf1b151ee601e904f1f36092c2c285e7142e3f9c3dc83bb07aa3f844c381d31fda1eac40f87868f73285c7f3803d209e3e6c23386831fda16843dc947f011e39e402f8a2f1ef91ee601e904f1f36084c1748f7d019628bc3dc4a178d1649b23f0c1f3007a355c6ac95011f361f847f381fd1efa017c4a8d4cf011e0f74a6f47e18bce0f7c507846708be51fc02f865b0cfe103473c8f7d1fda2c7452487e08ed73fac7db85370aae3f8c336803d2a023e6c81e85e70ed60eec4a88fe70d2a15e44ef8c25041a3df24a8cfe31fd63dd41138fe1184a0fe434889e3087a1934611476b8a6e155c7f189130d2a23dc1138c1d089e278a2abcfb7007a3fac9fb8fe10b0654047cd903d0ed60eec1ef85571fce39e43358bf91efa017c7c28f108ed73fac233845f081a254473c950d0cb6089c507867f00be1daa507c03d288527ee1fc891c9227244c4f5c4491c0d23464688a3a8aaf3fac7f385791f6e19ac023809f019609847cd85e713be3df41568fed0d1e50742d08463107210342ab49df8b46170440f95bc93bb54a44edc29f1ef924eea948f7d125603c4169486985123df2424cf551b96355c6ac81f321d207dc3458f7d08c6119c2d786f109560ec4a2647878cba506a2c8d4231cf10f2e7aa8dcb1ab210b44248fe1009216440f990e903ee0bdc1eb83cb1efa52042d784ab0dd6423a2c8c0490b0a372c01688c70f521eac3ad8751103e24ec43485911fce0f0c33487870b823df42d089d890d3372c95383bb00fe014c02a886892771124229904f12761842424cf550b0a372c1df83f90e7e24743f581f710923df4ae189d9852a3fb24ebc6511ef9030e05d84490185252601487650eb6252405d49d580521f34a768e4e90db3d547228dcb0052165c1dd898d10da03e47f187ed07a615fc7f3498d9eaa372c120824910963e6c7f685f3051a50a477b8e790cb63f9c874857f0b42566c9b685c090db39144418f55005202ec3b1875f0bfa1d6483387791fce263473c829310da3df24c6c68728523e6c7aa8e452b3642940fb84db1fd924a66e5802907763d5412a89291f6e03dc10088c70f521d943ad80bb000a01fa494cf5504aa372c01483bb004214dc4948fe307a63f9c87487790f521d943e68e791a6e3fb432e937c92533d5412a85851b9600a46ab8d5901f20ff449480c51fda1d8c2fe901103e643a40fb85a91efa12ac375904c806b3e6c04d80351cf226547f686650b42507c3dd883d0b7900d601a90910ebe419c99149819f6e39147f180fb130209047da944b1e563f9c34987b5054e026473c498187f603ec01a898d018a154c2be875f1fce419c75593ed1f3525ae1dd886b0b061d2c129896b0fd626341c780ed10923f8c04d8e7913023e6a4e8c59904da36724d6c74b0fd621242c180210a6e0e3c3ed80991fda34dc73c49a7934e0904126944b1f363f9c1468e790132262a4d3c74b0fd621242c1838f2b86026c04c8fed0ffe3e6a4d2c73104061ea43d58765103e42444cdd41d1cf23fb44cac67b26d1263601a80fb07f64be4062498b81de1ed24c4c98903f221824c4c5e9213a074a4c3cd37052a39e47be81f9046a1e8c0e9438f806a4a741c7498187be0a9c7f387db1fd925ce103883d0eb2507403f8e4f1fda01544b7cc6d1cf125ae01a825307fe1d2c83080c490a339147db80f7006a3d546e0820103a6511c3d480052855161e13688831b960e241dd8fe307ce02f434395e90b0e52e43638fee8fdb220c01085370fda3f9c3bc87a30f52419c3b287cd1cf2) (ReplayFast.packedGroup 6 0x2d045a493191355041e05280cb1fc63d547db809700420f8406640cb9eaa3edc0528097004214dc0658e451b8200cc08383bb07be3f9c2bf89a4820f3d5401080a5012e032c7228dc11f6e14dc8708fe1122225843d2865b0d0a1f0c7f382031e220b441b080bd82da06f2052c0971b96029405e826d017639140838fe301f2143c1dd85871fc2211c11082091fce201c7be4107812e029405e859904da1a24a5c86270bde041ca6d917f245d041e05280970d1202f42cc826d004214dca5c88372b621c1c11087112bd207a442383bb05f61b1c0258fe11fde1ad475640bd814a372c04b80211eaa0f047f183d71c8a220c0838fe707e20eec4368fe10b1602f2083cdcb07823f8c1eb8e4501f2029404b88831eaa0f0c3da81071fc2165c4c643f18d0e244a1ebc0a50176025a1e0cdcb1eaa00b405280970d1202ec72283c1077621b47f0858b0fda0904124898d26a63e6c2ca858d051a3fbc7f390e91cf2566c3ab87a52b7e570417d932d20263ab21e0c0a5012e1a24010853708cd041e016942d0ef102ee13980cc814b372c04b80211f6e02941e08e4501763f8c28783d71fce0f9c103866f0706536c26490f107d60ecc08383f907e217cc77a41078a1e0eec07b82411292041a1ebcdcb014a0f0472280bb1fc6143c7db80f7012e16640e38021137a22541fd8431088e3f844df89c329b6013c1eb83f30bba19e42e594c303d24b64360826309ea0fd436f91408a1f41ac7f083fb077e2d0205dcdcb1f6e02941e08e45005203dc28780bb1fce081c1dd80970b3216444d98a2d1dea3fb42f985bd0c563f84a6d922f062a1e222c8c0f70052025c01085370482098c2c889d51f361d7c73c809b20ce26544b240bb9c8a025c7db86851e563e6c7da809b01761d7c83388308a1f372c7db83c11c8a03dc0148097014a16648358fe10a1e3f9cad5857d12e61d8c2c88a2d1fda16f633289348b23090413180bb01363e6a287ce45012e008429b86851e5611747cd8fb5013602ec3af9067283e3fb4845841f03e6083c3bb43f98b32071c7c3862a87e32c142188b068783029404b831b84f20332119caf108622bca083c7c705a502966e58fb71eaa080404b80210a6e02947228dc101ee26cc4de89b104660eec4288fe1020e3f8c4a484470f52270c39885dd1fcd041e1dd83d3020d08ce01089bd0a1e025c3008537137611042608fe30a76119c41286850c3e1f4c8778fe7138a0f0490c40a59eaa3edc6e580970042033412080a5077608cc7f1842f137a10c422389bf13860ec44ed904884673d547db853707e2041e7f3899b0ef102967db8dcb012e00840528fe3085e23e44dd40a59b9614dc1f888971fcd025e7f580971c8a041c7f183fd014a08cc18d821f008200844de844f01de269c73c8fe1297a0cc483c431b812e3fac72281071fc60ff47aa8255160a0a1405289bd01de0be2119cfeb012e39140838fe30466372a083c0a5012e39147f580210a6e041c50b8fe70af20fe47aa821f27ee3f841ff859107761d2c4d687eb0482093441f8d9d1f361674144871f1efa2d5c2d1831b0b790fe60108537014a041c50b8fe7012e39147f5825507f20eec43583d5135a3f821fcc537142e3f9c233865b0d063fb41fc81f30b2326a404943f98b4215e4a2a8f62820f0fe404b8e451b9600a40528feb0bd60eec2c88e7901d6224c4de83ff1fc20f4c7f3861103e6211c83c824104ae0c5418487cd1f363ab47e3875f020e1d02308c57901d600a4acd89b10eae08243b08f7d0f9a182c82245919b9602942c88fe70c2207fc4304611814a008429b8d371fda16447f38feb0af217ac1dd83f9012e39143c3883b0fca1d2c7f0859f009e1844120821d03d118462f583bb1fd616447f38579014a008429b8d371fda1e1c41c881d0b4219742f2861108c6103431c4611814a18441718bf48c230b7c05245eb814a025c7228feb004214dc34084668b230fe46e580a5012e39147f580211aae3564110868b122a0f4c1e68fe107fe26f457880731e22294c37595de87f3025c7228dcb014a3fac01083f90d0224521fcc0a5012e39147f583bb12521d9c7f0422d8cfe2532052cfb7012e39147f580a51fc610bc1fe89bc814b02946e58fb7012e39147f580210a6e08b414393f71fc225ac4aa8466845b02946e580971c8a3fac7db8253004214dc4d98b0501da0ffc4358e791fc2119c22f8f752739029604b8e451fd63edc129802901ee08cc4de89b31fc60ffc44282831fc20eec1e98fe70cd615e4103904513863df4150868e812f025c7f580210a6e033412d826b1f363d541e5939f007a08b40648365014a16447f1861107f23f9c0fc84db0bd50fe67f180211eea0f447f0842507f22d3c21e89bc8c2326c42248af08b2328a43dc43cb819a09ac7aa825b1f36090429b8dcb07963f8c42488c70f46419c2c880cd048209ac7aa88c70f46419c83d825b1f3634dc7f695bb10c116062c08610812f025c9cf803d1f6e3fac0108537019a032405180a504fe1dac3f08fe3085e19b44de89c3086249644df40979f6e3fac6e5884f1b56011c7cd903d004214dc0648097013e39e40788053163a26f43de90670ede1f0406d80d9081a10c40c78fe308c6196c16a83612361213e6e58feb1f6e3d541288201118e1eac40f87a90eb61fac01680210a6e)) (q (ReplayFast.packedGroup 6 0x27ec7f040a58cda3084a3f8441014a39e2015c09100423edc02e8feb07f2001c1fe802b1fc606547f685c307760f4c7f0822d1c8a03dc12b875d0e9508b60158fe3000e0fe402e81951fda2fd41308f9b0bce020c9b48e78810703c4a00402b80aa01741fc80070cda03f461683cf05b23fb43e285c30eb208b41dd807f010600ac5868c4287fb3fac7db83f9004201745fa80071eaa09fc46387a30f4a41ec3e195291fda0a9ca108e78832b19841e7405d83ea07ec0ca8f551b960bec2c989ef29a60c247f78ead1f8e1a5c02e83bb07b21d247f040919f6e3fac32d80911fce1a5434785a30af207f49dc85bf1cf220e483d90670eda18ec15385571f3627b472240919f6e3fac01080070bb20fe402e8bf50122372c31c867f1fc619cc722828307fa02943ff46739fc63edc7f5947f1cf223dc05240918bb201741fc865b079e3fb433f8fe301fa0b643e285fd0fce231c39f87911ea901766ac8d5703ea07ec0ca8f551b960cc402086f10dd6024402e90b68c773edc0fe8feb0042001c7aa825117ea09fc1538e7920ea400231ccfeb1f6e0fe45fa865b0042001c3488fed07be2adc73c80cb28fe010414343f98482094c1288e4528a23d520fbc041296100de0fb80371c8a00841fc82dd0042001c45e89e087f32fd405880b913c5095e02a83f883ef3fac7be80371c8a18ec31c81f703fe3d547f385930dda534c7f78ead1e220dec0de82ef0662090412b90791f361f8c7f0463b806e3df43398dcb0c7617bc175832d1d4119ce01080071c8a3fac0ff8fe70d163f8c07c83fd1e220dec510463b9efa3d540fb86399b963c441bd80bc8c231b8c6b192c68bef001c52c425b829206a201bc25b006d172e60b800715f100de2e58feb1f3600dc16e80cc806f3df401080ad05720bbc120826b1eaa00dc0fb8dcb0bdf02f47884037800e305c60a89e10a26114c8a585f7046a00dc3d189308bd74b2414c91448b97172c12dc25b0199172e2e585dd84d603322e5c32505be00847f58f9b1eaa001c1258c408b87164c83f45c188a2345a1dec3bd1fba0f0c6e243bd877a0efc6e345bd89b20ce22c3c5a30afe16fc9bd93f8873f161c1cf45919e963f6412a8e368b0f161c0fc81ff1b41161e7a78dc703ee3de2287c2a5015d13262e18e2687e70d648e943c187820fca083c1c7020d113619681e4885f14d492843c181fa03dc71d40e98782398a062c04128ad030606080030189018e074806321010fe6014807e87eb06b43ba43f39ace03ec6ec43f187c2359c0768d7287c303c407b8de080c7018c07443d7833606ea1e7d0752a510f060788d92875f16bc378880c871f017c01e895086ff0eec230431b8b0a1e9c46342d39eaa07dc26d422d87761f9c3ac874b1b623f841e98fe2843750f46e541d783ae4d349fc41d7806642520dfc2a71f35059e07693f0820f167479b40cb80b6023a061c3df0459029633680f520e60b4c83e93ee812f017c10d8a0e807f0aac3824035a82e1ffa010c097014a00d44e88035012e02ec72288831eaa00fc7f180cb0186041c7f3802104923e6c1468e7901de262c7f0859710963fb4828840f137d0086061803f1fc6008458284491365041e01f8fe301960eec7aa8035012e029405d8e4511061a1c2c68f7528523f847cd8249020d030e01f8fe301960eec7aa8097014a00d405d8e450066220c010824104ba030c7cd87630ebe17f440e81071fc23dd47f3857f27f207e47be82951fda1e744b441078b160fec1c740cb812e029401a80bb1c8a008487088d31fc22d0422683bd11362d5201fcf55012e029401a80bb1c8a0ae40108537085a1a242338463079e032c314803f138626f44d982491f360a34a14859521a62854984882910b2521c31791f6807f00d404b86891eaa032c31480a5004214dc23383d51fc202ec7228107049202d47cd94290b2a434c7f78cbf1e2211dc756803f02ce4f74aca4107819602940108537006a025c344846707aa3f841e78a171fce118c21680bb1c8a220c15c860116162c14083862f0ce6485442e41078c523fb4083842b2b4e13d428180d10c4d041e14689891f35032e05280210a6e00d404b868908ce0f547f0837f142e3f9c2bf8463081a0eec21680bb1c8a00cc0df8883048209747cd89871fda16842f489891cf242943dd87bf0bfa1f9c41a882103ae0e4431d86a926121be436c885310460bf41d7403580423edc0838fe7006a3f8c217866f137a270c21886930c9a26fa01ac0a50196010404b859907ae0f041dd80a501964fdc7f08097063639140838fe70afa3edc01085370482098c01a43c1812e032c2cc83c1014a01041ebc22303d10f06010853708ce025c065831b1c8a098c7cd809b0482041c7f380210a6e196c33d8fed283e1efc4108927204d041e0658fb7014a025c755944b1eea3e6c12082791fc239140838fe313020eec4b18966820f025c05280210a6e28ba065cfb7014a025c7aa80cb1fc6041c7228dc100660f047f08f7521c23f9c1dd866f0e62080c9be87a90f563fb43b2881f21223b944b743c19eaa00cc21780a507f603143b185fd1221041e7db80cb1fc610bc7aa80a5012e4e7c73c81071fce15fc337820307820eec066824104ce3e6c04e82d30f8a1f0441e9067108a17021e0cfb71fc63f9c33780a5012e00848708fe1077a) (ReplayFast.packedGroup 6 0x1841f1421b89961ae43794213829651f2106c385070e1e820b8c00d05e50596131858d0bb640aa06ccd491aa2093c69f402b808200aa068cdeb1c7211dc72140c5878236dc71380f91f5d025e8fd809709ea140c06840c38d6e184a04bc6270be247ea041cf4f1c7a09247ca407d9e963e3c1248e36809f1fa46fd403b8c42448201ac449181d000601d80010416000401a82a1000200d44958feb000200d401d82891f6e3fb43308021000e020c12082611c8a03b416a87c50f9601f47f09079009e562c18a83091fde3ab431f8fc681070a247db8021000e0a7c4238e791fc201f472280a3289e157411f407d8b06198412980ed200a41f416a4057a2ae01a201dc03500020a8401d8f551fd6015c7db80011fda19840f98fb704a2008400382d10f8a085c2fe88c71b9500f6483802080773d547f580571f6e094401a8001007a2fd4143803b1f6e0a847f68661181100ee7f58fb70b0a09441508fed0cc20084003803a807b00f47aa403b8d1e1a4414f8709012e39e47f08dcb01e200ea01ec03d1f6d015e01a8289000100de12a8e44806b00847f580011f3600d432d803700ae3edc336866b0cc23f8c7f38fed0186083c2e182ad1b960eec1e98e7900a63f8404e8b1d01e2160c01787bb0f7a1f9c3ac876f0e960e4403e8f3501b1015e01b80351f363fac00089d90cb6179c32e865f1fce3f8c2d78293158e1c4473c8e4507760f4c04e824d1fc208dc3db874a806f00d47cd8feb00023d5412580371f6e09fc3358fe704322fd4100821a806f000401b8feb042a3f9c01a865d13b100de1928f9b1fd63d5412580350042001c0008c41050a00dc60a89d90cba197c7f38fe3012e0f2a01bc021000e3e6c7f58f5504963104142800113b23fac01a80010cba197c7f38fe3012e212201ac001006e082c01b81f3006a3fac7cd85e70042001c0008f550496161402b8fb70112020c7f6408985a21f143e085fd20ce1432041c21703e6372c041891c80bf1f142fe869880af07cc010821305ce0bb46e589f7224e0c6a01bc0371f36015c7db903d0042001c0448fe7045a3edc6ac8d570002081c6e580c500be05940b840c5818a0002044c0011fd63e6c01a8057006e3edc81e8089065a24e2044c84717ea3f841069451289e3f9c2ad8207011108363a18e4482c7011c22640579fd63e6c0008f55049600dc7db827f17ea00f61008203007900de1928035800200dc0f980350412083c106903d1b96020c73c82ad1fd63f9c2bc8fb703e600840038fed0b423ecc16840379f3600840038feb000200d401b8fb7207a31041418057055a39e458e90670f820b4416a80f101ea372c3f08fe280af00840038001006e015c7db8d591aae289c78881bd017a058c0b78dcb216603c40328e7880af35646ab83af0d1d00f610d8fe6806f00d47f58f9b0bce00840038001052639e401b803d1c8a09343a194231fc21efc0278a270ea2562c05985811fdd00f613582ee806f3e6c01080071fd60b7c620824d1c8a513ca2f855b03e100d601080071f363fac7aa824b188209fc1428feb049600840038c411fd60b7c6858f11017a0f2a015d3430fe100a6120823e800300a41998000805317bc0148fe71fd600ac7db866b0af23df400081f3276a372a015cfeb00523f9c7be85a30042001c00081f3006e3914015821f1eaa09547b18c410f460a1483d803d0cba00d47f6403d84aa161a015c0011b96087401b8e4500523f9c01080071fd600040f98f5504aa3d8c62087ab05d20a143a882571cf20a9c7f6865d0fb602cc0154037805200840038feb000200dc10f803d209e3d547cd824b263d00de2ee8dcb1fce3df40f98f5500ae19743348fed1fc60a3c69b8f9b006e39e202bc057044e3e6c1478fed0bca0be40f984d71c4219447f18235881a0eec23242279b9607cc12580370d4e39e49d195aa80af0ba406640298042001c7f5800103e6177c11a8fb707b219847f680571c8a094c62082870506089c1538dcb1cf20f8401482cf0f861d84442958680af3fac11a8fb707b219b47f186611fda00042ef85db03e6015c1138dcb1b56020c9908e7881073edc01080071fd63e6c81e85e701050f6611a83d90001015e3848fe11f6e00840038feb000207cc7aa825103a631043d2827f0f860a9c73c82cf1e22015c0de43d99fd63edc0f983d9044a3d521ecc021000e09442c282d10f8a17f49fe81d31212372a12bcf630f521d6c3eb805d1fc508d61158000806f092c01b423187e213220cad0832a5103a611a8862814b03a4775405d80ba566a048cfd501f238da02ec3bb08cd00de11a87a3118d00ae4e18007144d000601b8feb1efa3edc0158fe70cd607f402e8001008206545fa80911c8a0a0c0b38e79054e032c7f683bb10d61832048cfb71fce07f45fa80911fd619ac02e8001185a15e42ab82611fc63e6c05285e70776277a0cac0371efa00ac7f3805d1f6e3fac000903d04a636ac72240019f6e07f47f5866b0042001c7aa825117ea0a1c00082d107761f14a3f8747200239e202ecfb71b9607f402a815f1fd500ae01b8f7d01223edc7f58021000e01740158dcb032a2e0c118832d182d08c633686611fc6030c7f6422d85a208c43e041958056372c7f58fb707f2024402e8bf51eaa0a1c0ca8fe307be0d920cac3f90cda30b405283bb07b2))) (q (q (ReplayFast.packedGroup 6 0x3c402981f30042001c0008f7d07d240ec2d1866503de02047f6403d9cf207cc7db80571b96030c7f680db041e05947f1866700790596000805f0be616340b282670c4d05967db80f100a600840038e451b82421c28187c5081a1d641e0845c81b73edc73c8fed000216346e580f100a600840038f7d283206542d287b31fc607bc3ad876f04820f048328f9b013a1192061cdcb1cf207cc0618f7d041e0a8402fcf551f6e03c401080071f363e5ca0082cf0aa6017a061c5a9000217b42c68fb71b9639e4078805303e6036c10680e9039605942ba80c30c4903a62d480010bda3edc01080071f3603a40c482411f2e18940e3824a831307bc2aa940081b73edc00085ed1b9603c402981f307e2036c89d81658042001c000824104ce098c0f782cf1c8a3d542a895530f89036e0f983cb03b1015e1928056813335646ab83ae812f03ac044c0bb1c89019604b800080bb000405d8e4504924fe43d4875b00b9015e16c8dcb0042001c0008fb700ae196c03280890402081c7aa8fe7157619e43428e451fda3f8c06280991cf20a7c7cd8ef50bd250bc9f640999576196c00380530132103c06d87690f820b540b28ef48113019402b865b1f6e0b646e58021000e000412a8e79055a3fb40c480f701fa39147f18abb019a1a147aa824104ce3f9c2bf80891f3506261568fed0cb63e94349829f0042279c289842d0a7e20943e990c71f6e00047cd93fb1c8a062455d80cd09d647d44f1425580ca015c32d8fb71b960084003800101e20f647f6825505ae1f143e085fd0eb21da41fe8fe713ba11347aa802d0ef2393c1e783e4889b098c42343fd80a600042c686851fc6103c1fe80db07760efc04c8fe1254e39121ecc0f100a6196c0108007000219ec33c8fe31fce0f0c1fe875b0f8e0b5a032c0570cb63edc6e58021000e00040f9806507b23fb422680f701fa39147f193a3019a1a147f0824104ce09e47f3857d1f3602247aa444d85b2019402b865b1b96135c2ab8fe687b3019415682d880cb07cc02b865b1f6e0b646e58021000e000473c80f104323f9c0328fed13ba0b5c3e285fd0eb2082c7aa802d0e62393c72283cf877623f2032ce791f6e03c410c844c80af3edc16c8dcb00ae3f9c103833300ca0ab47f6866513d203dc07e8e451fc6119c9d195a9257101961998fb71b96015c7f3820705b2008400380011cf203c40328fed0cca277416b85970f8a17f412a82ab8a1a000212acfb700023e6c1e793fb15763912032cfb701e2014c1038021000e16cc15082ab1f3602740328fb70042001c0008abb04aa39141ec840d0991155e7db82070042001c14f850f85ae1f1410585fd1eaa3e5c3bc450d8be63cac31389191ea9140e04c84c99f32421a0eccfb70042001c0008f9b013a036c3b487c1059e3bd40ec8f96889b3edc7f382070042001c150820b00cb3e5c7aa90a90ef1015e16c8d591aae015c0f983ae80af0b642d78dcb00ae1134264806509af086416c44c99f6e3fb47f18667000216342d78e79081e086461490510bc111362d7844d1cf20864032444d80ae3fb4000858d0b5e3edc010800701e208642f083c10eb61f1c167824107b22aec31385f3079f3edc01080071f363e5ca0840578002086402b42d985b20b9416c865b1efa372c01080071f6e07ec2268fed2a520f3c83d82410f820b5c07b939a889b3df46e582d91f6e13247f385a303f6196c02a8021000e000433d8fe301fa40ec73c844d03dd13260fd8021000e000433c86851fda0f847f1446f800202ec72288831b9603ac0ff805510661cd43d983bb0ede11961e580da85b30c9416c4235800202ec72280eb11060154a1387b30eb61dbcacd823501b50f2e206846485b30ccc7be8dcb0042001c7db81fb07960b647f6952907c21ecc7f1875b09923f9c332846f079d13267db81fb00aa00ba237c241019a0f660008fb51e56370216ccf7d06660f2c6e58fb703f60154010800700020f647f3844d26d23f8c07e866f07860b64a0483fc83df42140f7444d854e3e5c82f8ef487b33edc0fd80550042001c000858d07b2422c7f183bb01fa0f4c7b583fd800236c403f8e45005a2aec7aa43cb9b963edc0fd8021000e000473c80f107fa3f9c2c683cb1fda54a41f087b320f63f8c3ad87c107820b3c2f08425848220da1fecfb71b9603c40fd8021000e000480087b320f61d6c3e082cf07ca2aec1fcd0ab1f2d0f961208dcb1c8a3704acd88472b550f2e00085ed1cf23edc6e5858d211616a41f883cb05f3083426a85ed076210948fe93e907ca47bc17c86c528ba102a1f8c0f103f60084003800107821d6c3e382cf048244ea1f0c0fd03290f4e0008081848247f2017c46308ce039c1dd83d31fc200bc040815123950f662f6841f0b520f2e1f98658812f025c31441958cce06521e0c3bb07a6393c0178fe081d300840038f9b1dea03a21c8c4a510e90e1e80f80cc863723445214057a88200642d7858d0bc213540e485ed08de505402b42f9a19247ba173ce6d049239a2116c22d1acd00fe2d981c90cae00fa125c5992656092c2ba42d1800e2782135c657055e1c1212bc65701fe072c28742558bda071c2cc8704821f043c17941d983b24caa125c6bf0c2508de04994bd09aa010c1f1422d9b6a09246d042279c3238f46b38c5f1c71087e02081ea80c3) (ReplayFast.packedGroup 6 0x60c3d1817b286d0b3e09784d108b6176419788ed068e12c41f183eb1e720b7c34a420f8c52104c792405d897a0172106cb2f163e0764106820f149a47c48bc8ad6841b0bbc107815124c2148c3838b2309a208341a182cf164e315494b86c523be013408a9545246a1bcc37286e101be407c96d8490859f2c9422a8b110fea2c82106c20f041a1c1c1678b2285df083406f83670faa27e459542cf868203341ce80b5058238bc19782ee841b2cbc10782cf041a26e44cc91f122f20652106c2cf041e498422c921321ae2c8c1068a4f105a2cc459a960f06624b943978b13100620142e387d11bfe4ca436e8355028a0c12106c20f16460b3c526960f23e20da49308459242608341988b2707160f0c03b835106be3fcc77092df29b60cdc7598ffd1eba0c0c57443c38702035c56b43c1897a01dc02e4369a4c21164909842d14a22d0c8f88adb06a648ec3ea8369058e0cdc57742cf963e0764107926108b22c94107921316460f0459083430c3e037c1b382cf0faa176c17488012a3e1a3a1e0c15124261c1c1a0832f019a0e7404982ab064b02d46b642f981ce0fd216cc45912b213442ec816d21e10b5e268850480a7146c02942d5962a1dec5a242d3896635b2107cb2f041e2c7a167c15106710aae0a8807310550a5637b8b2c84e72d641618b1684db3a2c84d8f2884d7104c31494ee84bb2f140038ae684ab0c4c4f9424ba92e50fa11cc537008908d62dd8d84807f145c01f41658c0e04740b240538d5a014c85d422f800e2caa110c4df090d08560038b22841f4544596420d800e2c92104c0070a3e1c32100c971000e23920fdcbbf000e2b820f7c00715ad076650681bf800e26da0cac9cf000e26ba0c4ca1f000e26ea0b2c51b2652264440784e910ee1c3a07cccb3194e100c9148ca881d31ac470240dd8586100450a40db82ee2e9a061d133178502ee1d18410813b3bb46fe80f71b2902669bb8df8812f050c08d93bf22f5022600382c9059a26c2040c007165d01fe86e89c680f7181c2534065a1de129a02fc44b0c161d3a02ec5151dcd014e4098dfe807f146c65f403d81ea03ec6b0402f81f2377a010cb35137210d45994005800e2bf4abb8afa8003015c002802f05de00f47f68005000200841468f9b1b9609cc1368e451eaa1f24430403d800a0a6c010c00500ae372c01080071cf2014c7f1805f1fce0f0c01e8fed081e198c02e403d807a0a547be81ff007d017e0298fe31b96001473c803d00ae0084003805f1fda103c5128a2320a2554202fcdcb000a39e401e802f00ae00840038001227609b416989e080a7372c0028001004239e401e802f00ae001c17789e104da2122017c005000200bc02b8021000e02ec72280b1263d00f604b8000805f001401782931efa372c0028001005e0a347cd81f300ae008405d8e4511060a6c7f6817b1bcd00be00280571b9600840038e79005e3df410a8fe700a63fb401e8fe30cc60f0c207805d99d6414467e403d80a600140178f7d042a3f9c1048f550afe39e4000803d1f3609740324053800a00bc26d403d800a07cc02e8dca805f07cc0178fe7000a372c01e8fe3007f0f0c0008735011100f673c846f000900be6e58e7900a607cc002805704423d54016803d1fc600bc7f6840f28321ecc3ad876f00f603740a88f11031e06da017c005175a00141108f550002163402b8021005e3914139884a807b00141108f55000207cc02b8dcb004202ec11a8e451fda2eb4017c00704924c7a002c0571b963edc00280f101fa00bc73c4005800a3edc02b8dcb0042001c01e803f1efa0ab47f6805f1fce081c3328c1680bf00f4002803f1f4a3df201fc0570042001c0028dcb1f6e07ec4f0403d800a3edc02b8dcb0042001c0008e7900a600f403f8fe7040e305c3328fed0bda0a842d9805f0b322aec01f8e451dea1964206850280ff001404c803d9b9639e402980051f6e015c010800700023df40fd8c17007a3f9c80086650b461ecc7f681ef0eb609041f28abb23fa3d542cb802d2b5601fa01ecdcb1f6e3df40fd80570042001c0028e79123e248402980010b1a036c2f685a9211603a415283f105f21c12002cfb700ae372c01e800501fa00be7f18f110372039c2314005807a00bc14f802f000a3f8c7db80811fce19bc0f98dcb0042001c287402f800202040028fe31f6e3f9c33780570042001c6e583c319d60f9c2cb81f31efa08bc1f08fed07a6310401782631f35020610c80010b1a00147f1803d03e63edc02b8dcb0042001c7be83e11fda0f4c62081bf005f0154010800700020b3c0f787c50f8215442aa85fd20ce1a649eb8f5504f23912002c03d1f6e015c010800701020ab47f680051fce19945134005807a020414f8081041e00f41568fed03e63edc6e58021000e3e6c7cb93f3059e00143e28759005d020601e81f31f6e372c0008f7d00aa02047f3822f0b463cac010800703de09046fb8ef48103372c7be805500020fa401e81f31f6e015c010800701023fb42d281ef048241941128f96810317b42d4841f0cb2229c135403d807a3f9c7db8dcb1cf203c40f98021000e00040408fed0cca277416b85970f8a1f042fe906705563e6c2f4809d047102060408dcb1cf20a842d980010bda3edc078805303e6017c2cc81d9081a00fc32c4081807a3f9c7db8dcb1cf2)) (q (ReplayFast.packedGroup 6 0x6ca086c07f068200ac37e8523027d01fe0ec807f025e053400b810d12b905364878016825f0bbc00b407f80fe241c00b40d7a3e20d1203fc07f0a7a00aa03fc14d002e001c03f833b025e564406b407f802e001c4a0807e829b00ac0a68113237a062c0a6c32d048200ac1a3921324bd025e120834680ff00ac2a280ff012e095200bc02b00fe005c635407f8056005c03f92490a5e148c089818121ae06cc46c888080ff0d1400bc07f21ae005c03f8b23005613449128b2d242e2caa06bc02b20a6095491f84f70cfe4b1a03fc37700fe063c17840178056151407f807f031e192c268825523fe4ad427b8e7b002d01fe03f814d240e128401586fd068214bc291887b276e12942a692b1019a543c3838341073a00ac37e852329b21a0c06b871c829b1344015807f247e0954371905309ee1cdc33f92250c5e43dc836850b164605345738ae5135e181c0ae863520050576303923f085a16e42a783df0bbe2b7c56883ef059619c442a885710021f4c9b3840701d636620a6c917005501fe015807f0a461bf41a0813f84aa4b24363913b0e3901fe09f807f06ee2b6203fc02b04aa1b8c268929f11c2237c04b807f02ba151a03fc6e300fe22fc230407f91be238403f413f95ae0d84015825516462cb409f81d90dc605340aec4f7225d05362688547085a16e459582cd0c0e19dc8be413f812a00aa06bc31d1805025e8678313060e1b9a03fc5d5071900ae29b8179165e068c015403fa31a1fe2015c9b700563a4c04b402b812e09ac87b8c2f247e10b401f802b00fe035c0c8815d027e05040a6807525362c420a6c2c3162904fe5728adb02ca2b5206bc07f012e09ac87b8c2f21ae2d5c107833b04e501fe04b826b21ee30bc01f8959027e050406b807f168601d494d832d1631035e04b802b007e09ac87b8c2f12b2035c0a890d7041904fe04b802b007e09ac87b8c2f097e256406b90530a16435c5738adb15be18d403a952321ca1fcc05a85c715a64a6419d814c81af2d0456e8797169d01fe3cb8b20807f025c29b80d7007e04fc11c8097005626f44d7899913864f2493e89c50a16181c03f403f834600fa13ac53701af0cb405b403f8056064437b803f01ae48fc2a7842d055601ec4389109078e45c456f40d7827e025c0d88a4c807f064409f82390056025c5298add16aa51ec0d88c2f007e48fc2a7842d169e035c31892b710aa21c438990bb160a1ab419d8b16832309ac86b8b2c827f09d4135923f0a9e10b409f81910dee0c1403d8871078e284a182c13f061d064609f826b21ae286a09fc305012e09ac87b8c2f023609d428e8239005602cc0c1879510fa04fc03d8191176504fe1828537008a025c13590d704ea0c1411c833b019a18a409f839c861f08e450c430584d648fc216854f21ae09d459686f7055601ec43883c716490aae11c8b2a84eb14dc59180450056025c11c8b2304d6435c2a790f7026630bc08d82ab07760cec13a8548855728f46948d2317aa18c40bb84f284eb284408d86f70f264a2c5e9426b86ee025a11cc09706ee46d2015c1a3165e00ac0d1c53702f30574022413fa91645d2015c0970056585409f920d08c104fe015815d0a56025c0d790f7185e11a426896132016333409f89b5138a26fc4dd899925320e9436e8143097a457a09fc09702ba06bc87b84d12016333401581790a56414c27c8c2f08d2584c10682391496295452886ad074a1b7425e8dff06ae202c0d1813f102d08e625f814d023a4a6440a874d164201d48b6414d897e14ac2348b1516320e2c0a6420d8a5611a452d8b6516962d7425f814d828601d436e849e81bb0aac415807714a100ae0bc815d012e06bc26896132c2a46d422a8ccd005626d44e289bf138603744cc402b841a057404b81af20a613e41b781a3021e053425a833306ea43dcb0a8ccd02721f640158d9b01ee382c13a950b15d500ae1ef802b1e423b34ad9820315d1083604b81af236a0eec0bc84d12c260334135854882f3134404b961316ae1bdc0ae8b17035e43dc6178ccd18a2294a0aec32d012f08340038cb3012e05e486b81b32c1e0c14106809704720bbc003815d032a27fc50a895703110576182820d012e08e4177800702ba0c3c090928917290c3e05980070306169c3c5930517710c160bc809721ae0bc619881b28473083429b8045012e05e429183312461025e1068179047247c40038341025e31040bd8cab012e23ea0bcc345041a001c0bc812f1a120cc4106800702f22ad467c8a2b0166025a0bcc20d0a6e05e402242cfa24a53fc34a41798662083400382cf02f20bc45598a651552450c55842f1841a0b3c00382f1025e07ec8998d0685e30834167800727fe40bc5d341799d7a001c0d991b502ba05e453289a325122aa20aec15d03f50b3e167820d000e2a54106810d000e0bc40978cbf1a0e28544ae8d0485e308341788097000e02cc50642f1841a0bbe0038ca6859f08340868007025e0b3c17789a3155202cc1978aa71552268c2228aad097a0e2c0498a7500ee439455584591ad64b3c6e942ef825e001c2688179197e285467482ef065e304a177c4c502861b7429580071db21e043c190c70a0a4d5467d84e7231d05e6086831302360bec003832f0126123c1888307061e35f46bb8d870d2e1624439815302f21e0c17890c70ea6) (q (ReplayFast.packedGroup 6 0xbac196833f024202bc4658bfa85d704f4575414f865a0ccc09e82dd029e0bac19a8a7885d70cfc057833502410b7609e8239066608246034239827a0ccc575414f866a0ccc523413d865a08e419f82dd066a0bac0908c2f02720d0c86b837306f606bc1a484d124c2148c1ab8347027a2e4c784902e827b046c0f98359027a1e0c2e3847d0d4a257c38f87210c42186437f82f51d1a07ac004800d0022053c89b915706562c0a1acc9cd297e31821a3caa1151626845318e0d05960d1a1abc1f3129e2edc6708a1d154a05dc8cd82cb00e612fc81886a51af657f406991ef012640d46674349965e26dc5888b2b149a2b5c165811d068f0d5474e434384720cfc19a812105d60b741a18345815e02da090c46d09961494362929723be1af4369812085d708e419f81f305d6187c38f86ed0d861adc21c8f6f0d1d0486390871f271e5514026901f09f64354084812086870cd459489b7165629342618edb22ba55521a0c07b016d0b769f0823984720b7413ac3f304e90cee29b818c861f007400780c908150b7616e823907e60c3c1a08b2d066a0cb452689b715ae0cec617852120aa461c21b4341866a0cb41a08373136e2cbc56b8b2b06aa0b2c7dd4341a1ee30bc596833b949a4564588423986760cb46358239016d0cee594823984120cd452689b7165a130c76d915d2a2907d6026833a826b07d411c95b502690cae1d983b508c107d611c8da903ea36ca11ccdbb2b6a3d0a106c4c30282558c9c0420987e6055e03d8157176a338c905879b22b6082464095cf066a2a8a104cc3d06562a8a0abc32d066a06140bb820d02ae0822106d133190508268998aa4830b01ec531936b172504fe37b84c3027d055e8c08c4282ab0054426414b88a62f4a094c82722b62094863882320b205dc08d814124b605540c240af866a0cb46178139015e406c41290c7220a551c54540af80f6298c08d8e5880f708e403d84d9015e05240ab80071282251465986e3025232ac23683310296056c155820900e23f8caf286f2815f055c00389410e4e02bc11c812919564a5c8ef8389022a4b5c65341298472055c003820d18ea301465340af841a01ec26c8157000e08e40578d15192219546848cf90a26149a057c239041a08240828157000e32c463a80af24f6329a057c157000e1954655807b09b205242898823104a442486390ef2a9e1a9440d924f069a06a409480af0915082611c8157000e32c41048cae8473055c0ec420d866201ea08fc4d90dd21b8cac782390de5045e08b811e830f111c21d8cf082af0cd403d41218dca486a03dc07b098657cc090407b80f623ea0a5c44f087a3294b018ca88243083426e807b80f6310c413915b0986055c090807b1886209c8ad820d06663b6c5fb412180f6310c413915b098608340ab89fc80f708348cf807b154204844d08341041a14dc265818702962a8c29285290d8a0d0c9c7414b954a1b7428986f70296208c412910921de1ca44e4870e830f26842ec85db152e024c3fe805706ee366a0a5d27b153101ee0908aa506ae26848e4882521de431c1068513099601ec551852523be1b149c7811502960d140c3407b80f62a621a2c17509d613b40d4888701ce2a6a1a1c377118504861a08c2f0242083409c8e8b06ee232a1a0c20d15150cee835888c841b0cb4003833b041a310c413915b1db6076219ec6fd06c50cee19688fa863b0dec6e0431383f2161a10bc217071d086610c83ae80730c0401c4311802e3faa015c2e50055011606b8044861f005c37d41238602048a0fdcc2f03f5086e370821a860f12bc255430581ae0d22161c0d706850aae06b8344820b15cc08242738dfe1a8a135c0172b09095606b8d588473172464c413b802e04ea107c2cb0791062e239873882cb005c7ed410d83fa4ee2072c0e701fe039206bc017021a2ca408680d7067a005c23c410d8662062c08680d7249205920c5c10d000e05e65269195165d043606b833d021a2c7a097c4891a09043619880d7067a0d046208a9518862094863810d23be0454a378ca6821b035c19e812e81af035c00b8cdb021a035c0bc8ce283030d4c0c54179866205e400380d7030105e606b832d196104c6477800712f9035e06b813102f2005c19d8c4a82630904196834681af043406b8081021a0cb465940d78dee43cc09886cd065a2c7c50680d7152a130c621882722b63b64106c32f17fd04c6198832d02622a52100d3bb1c563b7470141a39c1e387470b41919782001c5714179802e11e40bc418b8faa21bc82c910909c2137c3954181a32a296a0aec5f715610436086800702ba05e600b8b2882bb0cc4086815d02cb001c56b8b8d14990576371810d000e025445f8b2b165a2c9421d956d105e1f7ca84832f15d5053680d8cbe821b0cc4196810c827f144482d410d802e32b454a810d0dc604c436684cb0de504360868a9482632c7c097d1671955043619786f118760c1c1898b1f128232c44a28c4322c6471c412811b195e1f4c8778cab0916329c1c484470c0e486206bc131015f0e241cb8ca680ff113c2248ce48057192c1ac84930c9646f41ac930b015e13dc1c84017802e00ac635832d002f005c297807f0a4600ac0868113025e035c0c092c7000e04fc32b888112ee240476588a6827f044c003897504022202097d0d72492) (ReplayFast.packedGroup 6 0x3b4c2cb837506de0ccc0f882b70cb20b7429890288347068c066c1210199014609086290e321c6c38b8201099a014424285f30bda072493183750569072609086290e361c6438b8201099a12142f981c90345080609086290e361c640e480d71e7617fca6381a38242055c1ba81a283931c0caa141bb992e02c44454199837606640e48435087a34920e4c31b037728fc0dd843b087e28e20ddca3f146e114c68f41999a5e23442248d2082b3005c89640e5a46e03920a9c61f02ad04de99e815682633b3478082ff1e5102360468129800e2362046c08d128104963448284820b0b6c0ab410381920a1207fc92311d1033e0e581c708164d140ab40c784fe11ac0ab408d811a0dd409081570396071c06781a2811b24cc063808d0242055c0e581c71f2d031e09081570396071c1b88f96811b02340908157038e0724170891b03a24f2c7a5408d839607340908157038e3e2c7a2808d03a20b8448d408d838e073498340858242055c0e581c7001e007417280c72689008e9d881e5008e0a0a00fc1211f6a055a00cc1210402055a008c08500220494098401182060ebc0088019003e06640468023024a03fc1c1845920aa04144b6897528d20baa082c00711c6239c22288ea820704940a94085803e008c0928103025222a40428105113904a600f8105003e066409281290a6e0ebc0dd84168253040c0928537075e004400c801f033202340118085020a06eca6b89048207049408188b5003e06644c280230a6e0ebc0088019011a08d4a6b41038252144429b83af0022006400f8199011a008c09285710ae615845208649085a040c4f280d3069a0f5c452921f104641642e98137000e0d8a094c01f01fe04a40ac88b52b1e22ca0acc1290a6e007c1d7801100320664046802301fe0e0c0ac92972b1e519c6b4898482b30ebc0088019003e06640468023024a15c42b98561132e260c32494d702060f5c4f2412982b2001c094847518a904a629b83af0022006400f8199011a008c1c18129115622b450a839d071604746ea88a10e4a0cbc296412982b2001c09488e6841b576c0ab41298252007c1068105121508360118537075e004400c801f033202340928383041a01d41c58d97046b04140dd420d82b2001c00f88e3033303fc1c1805882b304a400f8125026f041448141298046130c0928383010a22a44bf929712f625d4a4e812911c1021626183530f3e4584444872d0c5e3e24081842d01a6125c2a04023824a0ebc011401f824a0ebc00f80239182001c45c401f824a054c09b820d022a23c411a947111aa008c00c8011003e021425f88e1075e066409881bd04ea209c8ad823f119a05040ac832f119d08fe0088573232a3c3c47a4199847e04940a98137041a0454478823528e2235406b80230032004400f808511c20e5c1d783b503660c4429181990e4223d437a86da8623239c478856d0ac20c4447943b591ce23c41c1856d0ac2435c47986230c0e3c64791423f824a054c09b820d022a23c411a947111aa15b42b086c711e608fc47383118c46181c188423f824a054c09b820d11e2045411a947111aa1b1c11f4363a9ae238a11fc125075e06f447888f30ada15841da88e6846b04940a983af070611d42658c530916315413a88e70d4a209430394f2841b04541c18007023604644bd8c35126d054e44a8007115104de09283af01fe0e0c00880230ad2158400c823f0116083447888cf00e6054c8ad882704ea314ca7a813711c6178411a42758262263c26184530a75083600c8011075e08fc0458125000e2484039820c847f04941d780ff0022006411f806f011a13542ef8275085a1154098898f229908fe092823f000e3c7c106c3630262263c03d820d12050d8e09283af01fe0e0c008802318a653d409b896d28d2360a11fc125075e03fc1c180110046007c00c823f037a314ca7a808511c601d40a1899d11cd08fe1d780ff07060044011801f003208fc62994f5026e0214473924711c508fe09288f10262263c2618e5d21f104960908011003e031c0ab8561047e04941e382e106c5049609281210ada1584313423f8032008c090801f0022514a092c121003e055c1d780ff0ada0b9432681051f1211640da823f02490d8e0f4836306f21cca1e3c12102ae00442b082831806035c0f643af866a0eba1e1c12106090ebe1d78944876b188c90b43af800e23721b1c157050a0d8c79842839c2a0a0c0ab439d915a2854457925311550e5e4708895059a23c2142c2852786055a0c0c18123a90ceead98ecc82af0e5c5808007188202bc1f9815723be045419d833514fd0e5e625833b9602001c620832d07e60cec5804391835e43da19dc39d0e0e0cea1c7ccf3000e2d4a0c3c43b030e111c1c2c007169d0da65ba800715a10d9e0668f308487249412180a321610d8e147828d020500de7f580371ea90d6e05b8b1a830b0bec0c24359802e011459443579656111c591434982ee4ab49ab432b8656244c518844314850d1e2919265256211821a1c0af13690cfe4de807b14710cae4f585c11a3a111469242eb80ea37ba169ce7305a603c407b8de485bb357c6ad84771a8109d61c2838307c508e630c901f22ae5562104c5d92671052e224814a82e305c424d414f841202da09ec35b23a5048611c82750666053c0a882dd027a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc470080ed1cc9014629a80e1033a0fdc02842ef9fea3d6417f8fc8842714d435782f3003605f49a88212832b005c090831480a314240288d5305fe35720a5c017024206541c78195088e13cc0a5833f05de274a19fc43d07090bbe0ca8017067d052e177842d002e04840a5903706b20caa0a5c195088e13cc219814b13a5065622384f305de10b4090850d09f611242189037032910c627d84310892111c00389be89f7111c00384fb0a1a111c2798007002e112c21a8cd916b64824571450d888e001c00b850d0a3e11145a3451f888e005c286800713811436090844908820622223c121002e10cc2868447144a112c66c44478892111c513450d99e623fc67a443382420d660a982aa85df0484219864d06b2143417783568a1b0d6400b8121071d0d662868359086619342868447018510ce28684330a1e145e09082aa8a1f054c06144338242061c00b838f008a10cc5ad450d8cae192c00b81988a070cec0d144ff81ee37b227dc017138113ce27d800709e6060459744f389e613ee1a783610556001c06b801702b62ca48878b2689e745e4003801716d113b62f984108347035c27681a318e913b606b84dd800e2c42200c4dd16210ff67438de301d638a21f8c5f900510c566568007165106ee1528282831b0c54184923682ef38d46f883011cb5057674f8fa906023f0a097c12f159a0fcc0ae412f8e4e030e59580c30376144c0578121025e05dc0c683f1159a4e0441290c7293234aa1f8c355187a44cc0c991e11595063619a80c2825f030c0dd807b1765030e117812f16760ff40c6822f16760ff468883f100f6030a1fec22f025e323459d83f107fa01ec5e1817720320d543cc90c712a6476c68243fd845e0ff4097c22f16760fc42768bc309e610040bb8c3d06aa44540978ab089e708bc59d84ed17860fc4279938d111113ce1f8822f1a221bdc27690fb178513b61178b3b00f61002120c241232509b6120826c89d7090444744e984822f62011c24100450d9e12093c0839309040e441f584820d9a0abc1f502ad0c3e1878156824304840ab44e78482517a272c2412891137e120944e89b70904a9944d7848255920b1c24102c5133612090b0872b09041ca413b8276055a264c5ab02ad0f261e48156807700ec0ab44bf9272055a21cc43902ad12ce120909e8963090475044af848242b2255c241201d12961208ea689430904993449f848240a215fc241057d126e12094c6892f090446444938482251a1cbc39702ad124612089f4891b09044964489848258ca243c241234912161208ece88ff090473f447d848248ba23cd1f502ad11be12093c688d7090497f4465848217ea1b7c36f02ad1176120933e889f0904a59444d84824d4a221c2410add10fe1209262887709049d8443784824d02217c241108d02ae12080aa883f18640ab427784ee055a13cc27902ad076e0ed815683db09040f6427184e2055a134c26902ad09ee13d815684c309840ab426f84de055a133c26702ad098e1318156847b08f40ab425984b2055a11dc23b02ad079e12081e683d309040f441e58482079220bc61702ad0ba6174815685bf0b7c0ab4413848218a2208c2410c550a1e143815685030a040ab440f8c42055a0eec1dd02ad103630e815683c307840ab427d84fa055a182c24106090b0e12082c2881714ac36e8143229e4072008c521098e005c8ef86c5252e1af420581590e3e013438090d500221212205c0170b361b3c6dc440396c6001c6824401845e06ec65743fd816e2cea1f8cd13000e2db20ddc12102ae33640dd8121002e4e6a1f6c2e107ad0fae284907707ed0dd6090815709160dd21f4cf771b863f4c7eb87af1fb10f960908157048602b41f0c3d71b810f7e4d08a7300ee2a5a1ecd4a123f6066478343d78242251c423888f091a090c0ab83d70016011c38f94c7185e03441bd8f0481a33c547d680d1048a3a5c23b8f9087af0484272437587a630ba121c0d706ee0dd41eb837506ee035c090815707b2090c6a28d43019a2494768847e87b304840ab8e9b05e63bf423f424386ea0ddc09081570b620f6477482ff05fa3be4740871904850f6609081570b620dd41bb824f2b660ddc090815704861c5c38d80cd08fe34f469d902884870484121815687af04840ab93b1278223244f843d39f5a03441298ea91fbe11dc7f4423994962a44549807b14c100460088238805700440154099802202621c3c011070d0f3e008842e8797004493a438d80220e3209dc011027501c60088070879300443e7403b802200ea1e3c01121b50ed60088ebe875f00448ab439d80224b2a1cbc01115050e0e008920486e300447ff436f8022560a1b1c0112ae10d4e00883ec8697004493c431b8022193a188c011226d0bae008911e85bb004442f42db802215d2012c01100490ade58b807b17310ad60bb878c84ff04845ec4275824237040ab426d9192008a11fc013055508d627f8f54803304841a581568027004c1bb81210032055c0188dab0242055c1ba8efb04a6382a100cd6d04a636ea009c37700263c920e4c4cb0ce9068e09081570b620c1200cc0cd06ea0062028cd4b1a9a142200cc0190027048431480d700a230bc0098703245e0ddc38c826c8027014461780d7024218a438c871b0e2e20dc0d185f3298e189c9f08013014e) (ReplayFast.packedGroup 6 0x68c0158401024204cc21d82ed017104ce015840103460b940638401005604840d180b8805710041728401026600ac0a7833707ad053e20087b1029d04ce0d18401031e04cc143418f880204840d185f304fe37020a7c401029e2c42099c2e503560482015c401066600ac2008121031e04cc0e482bd05ca068c0da8eea83932fec5b88bfd14e106ae051849b03e9063e0c78401034652920c7c18f066610020c7c401024258dc0d5818f03460b940998dc1080204841eb846f03ca0724200802b06b60d1415b823918ba2ba2114c68b0d0a0a1a099d5690801016602c85d908ae135487880430f0a0e8207ac45920aa134488082d90bb20ec487880592b7208dc11494db1e720a1a05cd03d26563ed2015c4dd034627fc090802b139603d41c881af140626d4b1b8a15236a02e4500838b026628243078e3f29fe38e2099ca15140628041c581210172068ca6a8e3881eb00ac4e58a0500f626d2015c4dd13fe00ac50493e10056282426e89ff049e28149e4899f1406282c1aa8121034602343c289b5185e04cc05c80f4849f00ac50484dd13fe068c0468785068502be7cb846b1f6900ae26e89ff0f6226d405b89b509ba27fc05791330056282a124c4e72365057e0fe815e8183093c06041d78492075a0b1c16302410ba6014812084fb4d1413e41cd839a1a7416d411f8dfa1ba496386e30de619e438f80d70bb6090c08f955a841b005c264405d8b8a2c9a01fc4350716017407b80f1007e40fa03bc12b037e001c1068a5714a622dc528807722a2296a106c12b037e083482e82ce85ab03740498dbb05be58dc19242cf800e2c82106c1bf0256083416782e9065e0b52174c2c7000e0d845778af301ba017457a42d585d206fc00b82c105720c3c163812b000e0d8457782d504ee05640a983b485d30d4435581be859f06fc106812b000e2d0465f8b4f074a131423482cf058e2bc41978b17023a102a167c00720ba2d02106c36112b20b5c0d9412ba2a2116c90981bf000e005c5ab916b16ba10d47f140cf89a2005c54086c7041a056438f96370d12033a03bc4bd0716134422280170a5e148c54094d521ae056422c86a50d6e1b0c6ff829f10221b943fb80772a460f1452a83a302da34e4aef407780ee04ac52a833715e504ae40887fb101620041c5851529f603ac09542ab8b32164c346415989a2005c0ac871f23721bfc1c1429f870603b6188872280bb0e04076805c85370b7c3448036850f3cc414340dd8412001c06e42779696001c6764209891e13ba07ac11b069103ceb1b8036814f16646e0403d88b219340538200805f00bc6ec80f5007a35c2017c0f3005d039e6068445181d029e22c864d051a029c93086910d2617cc2c68410814f029c14680e7053e0a8c32684590a8a005c32d812112b208240d990550d220b3c85583310242092c7d58121049609dc12590ca84f73f847f18e4510ce372a13bce371fa63d2c0608fd4814f0a34053864d08b21a44138c49b04c50806214842709464c5a0e9c07b15d906460c880d7094a12240208487041608941008fc104e2035c25284890082121c0c8820b044a080423e8fbf03a63ef2138c0d7094a122402084870322082c1128dbb040309c41008dda84e3035c23e82711cae03dc7c190091fee400a138c2531ca6393412982478f5e386a0e9c7af1ee5065671182471cad00f6743803c83231c64182415b844612c209fc33d02b5046606b808d02420aac08c91450496005c09091d882330d2c1af40fd866e1a9409080fd03a6065207ec6a50346035c00b8121027e03f40c88aaf2336340c3628d0d2bba0d3463c804481fb0464138812f0dda03f401d8f211e4a19ac0828efa823304fc09080fd0d4a068c06b811904ee0e9c745413f82422b641388b3b002e2ce452786ed01fa1a9401d80d7011a068c7908f2521fe19ac32e872f1df63c9c35c86c50d920a6c09f831b0a32399a13bc1a311620464621952504b904fe00b8a4f16722cfc09f8b3c84e30ba401d80d7011a04841da82aa83a71b1415541958346005c00384f315c6291487f81fa81fb048400b8337036d03ee2de86f2818303ec019858b07f6074c42187a9000e1d9406040f581ea03bc6b240f381e60ff2017cde301fa00ba0bec19502f908fe0d180d71aaa353c17f8d5e82df11dc65f411181ae044417940ff91323a7a01dc433007503860288169026100ee01d823e80a303fc7a480e11fa100ee0b7805104ee035c04681a302421c6401d821384960d7c7fe8f5d05fe3f3201dc40f132600ea0cac1951eb60c047a3419586060bf47e5417d9d463a3c17f8eb082df014413b80d7011a068c09086af27560bcc89c82f500360444a5a86a10e3605bc125835f029505be299803b0cae0faa0a5cffd1eba0c0c75940bda19a3b32028c517032a052c13b827b04e2048438c87170e36107c028807b0a6a035c04681a3002e06f405e86af05e644e417a801b001a05f434f850902de0f3c1fb841b033b3d9480383031d6902f600b81bd0346067405e8169136e369c0bb80f702b906767e88f4902d203861818ea480a3103c06b808d071a143c20f81530e361c5c38c8195029609dc13d8271024201ec00b805101ce038423389b700f6037c2fa83d507ba2a14ad191c1163d014606b821300f6037c0d1801708c60bbc02880e1936e)) (q (ReplayFast.packedGroup 6 0x8602c80cf05be0b94171826b02560cc40f4829b230e116c2ec8f4d0a4258dc5c7826500410a6e10480931b4107a621784df09ca07a4255804b04fe08246bf8dc51ace0c5c1188b511b9109fe22d9556825709ac02c80cf05be0b941718007025609fc7aa8331085e12ac03b427f801e58dc4e38b59016a09fc7088689085e1394198955701ba359a13fc0b50c1e3d4426f8e3e8257001c0678277001e2dbc00380cf04ee0b9417182b9037e04ac5ab833105a909de930868921d509d6aab827a84d7016406782e5066249c202cc2df05c6079c02c825c84cb05ec708425d819e0b7cb1b829b1fc500d617282e3006a27820a6c0b71671016617182df019e00ac0f3808d00b201feb1b93cd09da00da02cc0cf05be0b8c3c28f5503a2016400389b1000e10b493082e315ee0ae4224836d0fba44f40a64059885a498406782e505c630544f08449087a33c402c807e84af0b7cb1b824d819e00dc16f423784964f62118c00702f608246b3422586d20d3c1aa8c1a841b092c2c841d381ce001c57d95770829039e07389e0839758dc16f41c983a630520e3c09304123762074cf671e6607fc6d44035806a3052018c03101d106ee0bb824d201a06ae7e783011d7105567c68e9906023e8a07dc08d075e03ea081c4d92b4a0bcc17a93ab02aa1b8490840cf85be0b941614045808a28ac00389c6814f446c10281f91b5d0296147828480e3011c16c400f87e601c400e800f0c2213dc08990530d960e341064071803a003c0e584f7258e08dc0e584f7258e42f40d5801d002e0724038846f054a10e2038c1cb035613dc96390bd002e01c40dd402f805e150c2fa4071839614840d58103003a07242ce84f7217a142c1f986a5001e01c400b80470192027c76989ef066e02b41a6835d038e029c0528007019e2a54154834909323a22052c0a5136d07260d581cb09ee4b1c85e80170391072e0d5801d001e005c0e580c7044a08c411bc6bb0d96281a118c2a518f1089682983f30dc61cf4963835d041b0bc408941cb803a0c5c696801d062e167482981ab07e6003c00b81cb0506538419b81c68397167412b4185830a0f7a081c017020506ae00e800f00e213440d541c7871a06ca0d5c34b244904be1188a14814f06ac05384dd23d63222081c523295d033e5e1812f205e100a042c007149900764f9826b001e01c42688017019e021411285cf0bae0dc41e582a500390216067808513e6071c08181ca838f033c04289f30396021403884d109ee151c0e384f720a60dcc25c41cb80e2005c85e92c72116170c0e4c2a5018d071ea8789e4819f021430884f70206414c1bd80cf0365061630287fd1801040e1988112819f13442a3807111761182042c9f3001e0d8c308807113e617542e6800f06e20f2c15285df09a209ac9128017018e0a0c06783091325003e03884d1002e023400786c704d5007691280c6801f072c0e3800f003a489408140718a7a005c106808500e2061413581c8830b1b1c0c2407180e24a7c4488007114d0836268811f065a061604a81c880e3061404a80710e0e1b8c29e94a7039313440e486d7258d0726321863d041a072433f82f1247d072600b81c913e5083631e86430dc6134400b86790cfa4f9c20889f3061e1aec1cb40cfa9c244644f940718a7a08dc10680710a8a033c198832d04ba341c59e8cff04ee2acc08d889e846f0834038854509a24a7c2108237019e32c211bc08d005634b408f82a90c5e341c67f82772c4a33da106cc69230d072618b82eb003a003c0e58102830b0d8426891ff012a1c2a038c6e30a420c84911895b011a01c202dc05b0049011602289a1066a0762022c0450346054461e8185136d011600b8727008a27020e2c6850419070e268801702420ccc1bd8287039210bc24983748383116c1bd9106836b17e4347415f985e32aa02ac05502bd053e07b8ff6814f1374546401f8382070c0e28f6c8027007c090827f0026007c09080cd014e0de41f693cc803f004c00f80a706ee053a00fc0cd014e035c00f40a7819a04842f981b5082610441e182e5014e04820dac01306ee06d4066812106660f820dac01306ee09948f78237036a06bc06682e5051a0ada132c5f30242165443282e50be604842ca8411057a099413a42378be6048417384110b32004c066823685cf004c199837b07c906d60da801305ce005c066812105da17cc0908599057a1042173c121019a005c795831c84eb033413a41b580260cd40da42b7851e47ec1278e50846f0ddc18e40138242004c18282b70be6048400984110b320334202812104fe004e15b82e7002603340908f2b05de0df417f828d046e0a3c1ec42ff851a004c0908237240e0d1c251828f08550bbe090828b1b810b9e15b85f305d20b9c005861b05b2033409082ed85ca3702173c33304850b6609081ed065207a215bc121019a0ada15ec33307ad0ade3588e0a84ff0b94209410f8de2043c25b424f885a0664828832a84730b9c6f04237882617c48f7859510c90496092827c8393048419984ea8357137458941338be60ba2015c401005604840d181ab02660cccb1b84d1050e11f423784db06e906ae20082e5034610040909637017237041998d9e831f0794a9f81e6829f048405cc0b91f2d04ce1728400805704cc015840105ca04840d18f968267) (ReplayFast.packedGroup 6 0xc046f440658552001c2798a45023a07ea02ecb2b00ba2c7c1668065105e1f7c045834d01be451459685112359022e02e836b163d019693d8b2280bb0fcc0328ad7011601745948b2f06ae017a032c05d165203bc596812101162cac3048335149a130c09e8b2f16464e94032882481df022c5958121065a2c441998aeb07ae07440098b230c163da2045c121065a0ccc077800501ce02e41368dc1014642ac04540ef80ba2ca419a8a4d02861764590894b136d0176007805c81cf090c00e40dd802600da02fd31309c2088202ec05d164a04849e28b23002626dc597805f01ba2c8407390f7066630bc1e08aea81cf0e940d781b115ae29340a0835529f103760e091b480bf017459281212c6e4f145918013136e005c5978b2b058a0374305863124963954596828f065a0b84242828480bb0484b1b8b23002626dc00b805d01ea115402f8b2a80bb039c0909637278a2c8c00989b71642017422280ef018611644ac8333186e06c40c240ef86462c8a073c1212c6e004c0e190f681bb26dc0908013164658dca6440db81b62c7a033c06707b610741dc40cfa0f2177c83440a9802e2bdc0e4910f15e9029e15c8e2b019e065472b8e4501ae064423e80a9014e39340f685931ca6056c10582471ad9033e15c8253048a3fac7d081a303224034067804b061606aa067c2531fd6035c23e900303da07942c9900902b6082c6ed814f1f05029e0d1804b014d02a60d180d703ca1244053c30b02ed029600382c715e22bec5778af515e6146c01f40838376055203cc46700f100d618c801d0d8a04e419a82c3023214d419b94d102d61bb4046834b0dde1c641a080df006a2bac09a9483053a020c9d78280806b0c6400e86c502720cd41618119011a0d2c1a08535066e534438c86b70d861bb404880c302d205ac76486ef002e09bc01a81a704b2042c84692b92b5e0cac7cf8df31eca3d7c3aa81a503ad02460028f4081170fc43474083802a11cc08494de80ff082ca6840559df63c947908ed700aa366a03cc32b1e3901ae60a800715ed00ce002854a805b495423d402185920b2c506401d860a145a002c033000a16640104005800a01ac146828b019e0b7c1728021005a157401480a904b646c2002c03300f20084002859d0039013e0bd804e80f3033c1728005012a0aea035c2df019e58dc873406181ba08244d08189000e01e4415405988ca1c8a019c1cb0065013e4dc80b5166500e60dc804e806709343448687019e0b7c17282e3279a0a341448fe71c8a3d547f18e791efa03bc0fc82d1136100b6007800580b2001401681ad1986069a016c0050072116c171802d05be10bc010859300661664b1b806b019e0b9411880df00c2020c4dc8b33167a02d403f408385c60b9416f80cf000a00e422d9637005a10bc0108593006608c425580771b962d3442d89c680c30a2414893d88073008401685930b3a001402c82e505c6134492e82ab0de613e414c84b5031900ce02080930116116c2678060805b008417182570d1200b48388092805b008412b85970d121a1c16f9637019e0b9417183e7005a3e4c0418033014e08c41de822d0522037c048818880670b94171812b000e039a016c02104ae165c344868707ce016400282d700d6033c17282e305720a241cf812b03a6001c0e34005800a00e402c8535014a033c010855d05be00b401b84e92ba100b60678f5505f60b7c17186870cfa3f9c7f6803303d200b2052c00505ca0b8c19c40058072016403580cf05be0b9417182b9000a0cc4a55802a80730b8c16f80cf004216642ce80390149001600281c8807305442178331031e136c01c40a5814a0b940de418d8ac60ce40c681e30739029617182e505be033c01080590b32158c052833903c602641458408814b0b7c067802100b216642ae8149014a05fc01490e6834f05240d082972439029602384a1087e3f1202cc059019e0b948d84059834e008406782df05ca02942cc82ab2c6e0a3c02c40a5819e0b7cb1b80a50d0e00da052c021034e0b8c16f9637014a033c2cb923f20e241bc13a40a5819e029434641a78d161a2421681a70042156c06782df05ca0b8c0e781d5085e124c106802b031e12c40f2800903e20fa411282271efa3f9c0ff8d7f060236f2113cfe51b9207fc7bd420d866206cc1258f0283ab58dc10641cf8042167412e41a785ca0d7a03fce3f0c1e089a035c021019e156c2af8563070615741e340399fd63f1c7f78fe100723ab202cc35f046d00d60a48293052201ac0f885b50352069c28095de806739149e68f55051a0a24019857f1cf207547be402180b20954010803503d20cc402c4035839e01fc02c82e305ca247c01a82491832278460a82df04ca0cc453a42658a22050c90f93370a722094606806f0fa613542ec91d1182223146074249819e0b9417186c721d618541988689075e48440e341cf80fe008402c82650662073c17d80cf05be0b8c13593cd2ba200b632d86870cfa3fb47f385a10afe09242df8dcb107600b4a97426b800e0b94171828f0516279457e81bd21f9099602c83310042016412a81e9819e073c16f82e30cb6355c0f48093077617647f3826503f221a49e6426588fe4c444eb8e7883d3073c8748dcb0432138a03fc021039e016406782df04ee01fa095c2e505c60ae457882d51361))) (q (q (ReplayFast.packedGroup 6 0x14600a8fea809f0054938403b802a370201acebd027100c600a8d56805f00547f14029802a3f9a00ec32d065e00ca00dc01521cd000600a8000802f008400ac01b003a048400b835d0029006e00e81210035007e111821e803b0b0c19980e6802f035c63c8015802a03d400d801700f62c7a00bc0d7002e053200dc0150346035c00b81b7003604e40328e8a8037007400b8015036e006c00f91df012e00ec07e826903b61dfc94680288037005c00a81b70346006c8ef81410179006e00b8015036e3b340f984cb08ea068c06b801b1e364a5c04b803b01fa0e4c792813107fe425c705401f802e00540db870301ae087400f80298416088c02a401d802e00540db801d099600540d180d70d8a149494b939120f204c2011c537001e02da00fc04b1e7d003600b800d24c258dc0118125011a05642428337086e1e14007801e804758dc0468017001a056436185230d6e0a7c2e492610a5e024434487150046036424f4023801a02340ac86b70d86005c291829f0b920244257800b04e10036002800c803f00ac00c8017003e001c03b858f14ba2d9c6f5401f809e0aa46f5400d801a005cb1b8dc0801b006400b839508fa056c006848d09b610ec1b3846f00621a3c01183d3054e04ba006d63709a20e5410e85db066e00a400685990d1e077c37984b51daa082c0ad808d002e0a0c15382a500da0b7409c847d072a006400b83d3142a00bc8f6400d89a2176c1ca821d00521bcc10581f308fa00ac00c808d002e135c0f6846b075e00342f18841006a17cc78a813d01a2007c2bd8a15197e02d40458e191c620b0434b897900a217b472040518b4a20643a24035836a0a0a014c395002e1b5422e859d094a10440058029050500c610e80328033005c01a8031024258dc0098018806300c4090833303cd00d60908035072a005c06680dc806b06c40188121002e04e401a81e700a20b840574051806204840f6800b00a2016c099805880b700c409081ed00161b541744059802e148c02c4051806204840f381ed001611ac23e8c2f002e0b84090813307a5011600b852301d900c601a859902420ccc0b181c3092e00c201ac013002e03cc0904021814e3eda00dc48309024e440984015802a006c06b93aa80370cdc19a801b00a2016c00a8337006a534426c80d703ee0cd400d814902e6007457f8d6f011a0d2c00b80c3008a037c01082d303363eea02dc015066e1bb401a801d0d6e035c2ce81e7007602341b7403580ce00543768335066e00d40b4816d003a1b1436186b7002e06e406b808d03460e3406f809d00d21b440548291034603a46d6805b05fa07e475b40358a0600d400a4069802e06e401d80d7011a037c04e836f0346030c07f80210151019e00a86ed066a0cdc06b808d00d21c6436186b7010605a40488066810700540348719066e0cd40198925002a01a438c8337066a00cc0d18ec1099a0cea034c335012d019e01981a3057e03fa02dcdad05fa3a541028d7880a3005c035807b15d5006e00a82c30231005600e8015228a035c19b801b20f24a5c121801704be05c4028803b04d213c402d806700d201e606f824a80d3068c7fe8fcd06023aca033c33709b2035c08a816902c23cf4764921d29be092c085865302122bb200ac0d7066e006c00a84d9002e019c0b4816b0c6e012c76a93d300f1019e19b801b04be035c0b8805104d2005412181a3002e057403480c306be019c04481c880d3035c00d833702e209cc26c808d0dc64b243798593140d019e01080c280a335bc0d180d70876136c041401b866e090c161823f002a0cdc12184d90346035c00b803b09e2006c03480e10292014403382f50abe15ac37080fb1e5e47e41ed8199033903860d180d702d244e40984069866e090c2f580ee80cf0cdc12184d901ae156c2b2933301f5006e0d180e1007613c411f8015066e090c26c81a301ae005c17a91390abe159c2b586e101f6043c03485e107620f441e68135033a01ac0c385ca802b0cdc12184d901ae02340d180172372047c08182c301de00ec00d85350292037c1a0805b00ce00140d0816902da477c02880a905e604d400a81f082070cdc6b780d7011a136408f91b904860b0c01d814f003609a4278805b008a052403381a102da0b4a077c35f0496068c06b82132272052a04ec0170139019e00280d7011a0a8c157868f236e1a4437584fd00ce12da00dc017066e090c06b808d09b2047c0a780df0076016c90e81690035037e06f809d80f60c5202dc4f918e5006e19b870701ae023426c811f048601140a7805b029200ec27891b90346477c0be82f502221abc17981030abe15ac37081a9003600340b680fb242212dc1cc80c900ce21fc04e80ef06063fc472388671fe903be7ab8e1310ce3d6204ecda30606373a02dc14902a2035c04681a31ade41e40b88269013a48dc077816d00821eb402d835281df05540bb812301ee03ba091cdcd1b9e048c6df41779c8e0c0471941559b0213fc74e409d82d205ac04e414f81ae023426c811f066e090c02281a3002e06e4125835f02063c4c24e8eff1ade09a4180809d02d63a120a0c09701f904f671e8ffb1f6104ae92195bc823b454c65840bb8c5e02ea085c00709e62b5a084c0d7016e0d041258193174d03d6003801702f22ca2077cfb906023e9a045ce251c5a) (ReplayFast.packedGroup 6 0xa60098ba6804f004c1af4023802632ca010c0131961007e0098cae803324bc00f80190cf21164b15801520aa53fc0994019803e176c22c801f0cf208049cf84f508460edcb158687011e010400c401f800a4c6a00cc03d01e9005e0098b25000e32a200ac2cf00263292006c11b0f16060a005c013012d000e00185d1011a1724002800b001a03ec07a85f305b604bc2ec802b0cb6016c01080ab005e00ec07080c101ce449408c86b900320362006c003003e002c00280150042004c00385d905ee02b40158c0d181e005c268800d004618cc6094023a0aa14846dc86850a0e043a00bc0130a3a001c03581c90882130415a8368802b004c00185c90bb2007c00580050a7a023400b802315de2bc457e802700d6445c01b8823002a44248818afa804f14f457e8af10bb22bbc2e485d100560234006813b037e2bec2228053005e071457a40238016000c00280218062016404f82190145005e00980030bb22cc400f8aed0b6e000c00f85d906ca019200ac00502a6048411e810a8007002c00280370026005400f800b000a196c010805b00520384101806b002e020c00180890c9a19ec017940d000e08ca010c005263600540a98601003e002c29e865b00d2038402d80290046080c5788afd15f62bcc00b8435094e146c1f7911301fd00560058014803f176c0f9800b000a00ac046865b01c2016c014801500da105c2068337002e020c00180890c8e3cdc10d813901fa03640e68019860601c2001c57f0e8a20e441d90670f4a507c0019238802f15fc13380ab0e620c4c3d580a3103e0a843a28088802b00a4070857f000a016c32d80c70d1e0a8415380a3021a015a005c01f0042005c002800b002a1a3c32d80190212011c0f5869520f215dc0848031013e016c02880830052039c2f380270146085c156806500ae081c0788d8e804f168c0fe812a8033098415082a700b600a405580a302ce015a00ac0190016176c06791190c6e1bb400a40198016005c002808d099600642ed85d10b92044483c8637047a122c35c82da80330234265801f0016005c002868f0d2a086c3268091020e07740f0859f09163b5400c816b27a6117a00fc00b002e0234268801f0a42461c18f85db03ba086c1b7401f8026002c00b80050a7a009c5c180410d1e1a5422d801f03ba0d9404980cb02120fd4152824b0115009ea6d84d10a5e002c002808d04fe009c79e81391da63b2402580c9004a04240a3803d008a12dc01a85ad0315009ea6d84d10a5e002c00b80050a7a023401381f30bb6076c0ee868f0d2a4c6c1b786470c8201a423886e10de6082c0e6869b009e039416993a10142150c80a404f8cb6013a013c4d10a5e002c00b8005004e12d42548045022204243478e4b29be042402a865b00a2020c02d806500ce191402b40458016005c046823d04c20ebc2e88034804f536c13f84d10016005c002802b011a009c11e823b04c200d42e885c9008a0b6c238806905a60294151924d00c100d6002868f054e026a013c10f02221bca005c017081a009ca69800a804f005c01a840d003e02fa005c01702a600d404683c9004e134403f86f32ac2159c2068419000a4c6c131801f29b609fc29794c30012002c1dc84b7060e031433d82b30562067c03140c5802614bc015923f2bbe01840d9407f802e10340138035003e536c13f82790d0a04c201ac013004e134400b8263081a001429090f720aa461c9cb831f248219ec4ad8337006a01fc159819b0561029629780c505a61164031406180261344002850500d2018406b80bd014a0aa205fc01729b6009c2688279011a0f240a980050a7a196c0f985db03b60cdc379813904160c3402780e501370b4c034404f8026092c1af80f301de03a4068857d2769009e00b802129860104013907904c609e4002865b00b602ac04180e700ca026c07b801902a2013c33c8685011200bca0f83fb017d013e03280290246081c1934021866e013a00bc005002e113c005849b0041005e00280211b56005a09ac05b01ee02aa099c0e700ca0efc017404f8026013a00cc33900270064009403780da016c01b80e0802b01c407380d902de00543be4131802a09ea097c0150451049600a822c824700543c74121802a04da08fc0150469046600a8156818b0054062407d802a01f2088c015097d043e00a8438821700541e34109802a0a0a081c0150f0903fe00a847881fb0054ad640fb802a0a1a07ac01504f903ce00a8fd681df00547bb40ed802a39d2074c0151fa5039e00a8fe081c300547aa40c7802a031a06ec0151fa9036600a8eac81af00546bf40d1802a370a066c0151acd030e00a8e6a817b00546db40b9802a39da057c0151c3d02ae00a8e44814700547be4071802a3fba02bc0151cf100de12880508043005405c4013806e004c010801503ea0482010c0150026048401b903d004213a42ae8070806f00dc009812100ae006c170816280af005409080ab051a0a3c002824f23f63f8a01bc01500260484ae880370146090402b40a9802a08e201cc0150071029e00a8f06813f00546ac409d802a4f3204bcbff000e2baa045c0151fb5022600a8fec810700547cd406d802a0fe46e0406983b20066196801880cf016c00a87ef00cb00546e5405b802a3eda02cc01511463eda02ac015013e032402382a7018d)) (q (ReplayFast.packedGroup 5 0x13c02680170032007c22880dc809b00a40a28727009e012c1d294f9006900fe0268017074a00fc0308034807f00c40248051035a00d40248051009a005c025837f000a3bec87b803f00b10186393804b0052013c6fa404d806201240288035009a0be4020804b251200a2026c04900a21c9c1a8804d004e0592026c03100920be402840438086013489f405f8062012c166804900a2065c925802923e2007202ac1ad014d0126018804b00c201540148023005e14dc0278013028a017c98a86dd00a640b422980590092040c00f40558a6e0152030c53700aa00a429b80130082051419885130096327408986e3003e4aec8e480171046195c82c91a90e750176622803480b32c9c003815e80af003c011405580f60104009c01300aa00bc02b8103193a00748a8802280ab00c402c805100aa465404a802280b300a402880590302008a02cc051171a00c40a2834f0026327409f801f003a144486086070069004e0038051164e12ec0098c470051004e0038b270026443c02840138026025402bc05100ab012c003805c803f08bc00f40218a3a008201fc515007d012639380548023040c008404787760e6a00ac3e3002900ee2ec80148073021c00a4035842a00d2018c085006100a60f78028804702040114037806e001c46b402f825200ba019c03b000e236a016d103028649ca015c45b00290086059802d29f5007659680070041006e22a8014800358dc00e804701560194000802b009600cc00d80eb016a08ac10880c318be02e200ec0ab00ca011c01c801d0151011e01c802b051a027201cc02b043a00ca00ec0eb0095006e02580eb051a03b2000c065000258dc0554001809603ac000802b051a015a000c0012c6e006a000c047082600ac2f5804b00c200040158039003a11f403181248073011c01580610092000400e829708fa01f403380590071019e046801080c702a4075811f015d01862cb802b008e50a2024c0470002165ca6d802b28520272023c005005500060158001008e1a24343893c808f104c212844d08860e1a000d45d08da23f40248597005612b41d980050826110c0008311096500aeb1b802a8003148c000402b809604d405e80cd058202c405a802a807b133c00a4019807a0062012d13f024e04b40124019808e006400280c6808f011c00c8005007a0422023c459125e13d4023925901c60322009c01300f100e6009803880b3004c06f405580260472029c01301b501460098314809f004c125404b80260762022c01301f100ce00980328083004c58f403b8026250a01bc013127d00d60098ca68063004c54a402f80262502015c0131665) (q (ReplayFast.packedGroup 4 0xc16580090082046c216800f0002196c01a820f279e006c3b88773008a431c2ac40158082012c01a887900050006025800900e6002c000800d801e14dc19780b680030024039800b00de0004082800300820b3402d4005852a1b6a001c005098e1484025801f0032005c01a802f001241540158075098a004400e851b001a010405990e52142000a006c02f000a004400e801f20aa00ac00484c5009601d4007802d0045001600f8019002e00d4025843507de003c011800902a2016403b804107520084059803d00560e24002800d100200ec34980bb00290026024805100ae00fc0248051006a010c013802b0036007c00b800900be0102004c0310092014401a803f0086009c015801f0036005c0238029035a0524393802f09a605fc019834d0132002401c8025068100ce018804900a200d428e804b016600fc02180270056007c00d8017008e00a40d6814907de1b74019803725521acc4fc8495075a0eac06980d50f161fe40d09611080e05d41c485830c0604048d186f9022a045ca308058808f012c0a28809032e0102021c04900a2012c2258435003e006400b40278e4e010c013804f01b9010e018804900aa014201fc03100920144025803f009a06b43168059006a0e2c2228f170086011a026c03f00920144393804b004e) (ReplayFast.packedGroup 2 0x10026012c0008051008201ec029805c8003000c00780230096000400382cd0012498400240098096000c000800f0046002400d90c5002d0026025800300020b34007802320ba0022000c04b005e010400a801d0022498400680590016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31056 : (runProg 6 (evenMask 217) (s31056,get4 s31056 0) p31056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R (R Z7822 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1001,(R Z4829 u72 72),Z1001,Z1001⟩,⟨Z1964,(R (R Z5364 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2734,(R Z6926 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z165,Z3881,Z165,Z165⟩,⟨Z1144,(R Z4958 u102 102),Z1144,Z1144⟩,⟨Z2199,(R (R Z5606 u29 29) u93 93),Z2199,Z2199⟩,⟨Z2873,(R Z7176 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z377 u16 16),Z4214,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1317,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1317,Z1317⟩,⟨(R u109 Z2324 109),Z5773,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4600,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5209,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z6756,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,Z7552,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R (R Z4860 u72 72) u102 102),Z1028,Z1028⟩,⟨Z2041,Z5386,Z2041,Z2041⟩,⟨Z2778,Z6967,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),(R Z4000 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1187 87),(R (R Z5008 u29 29) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2226 107),Z5649,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z7239 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z478,Z4276,Z478,Z478⟩,⟨(R u27 Z1371 27),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2356 109),(R Z5819 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z772,(R (R (R Z4740 u29 29) u72 72) u93 93),Z772,Z772⟩,⟨(R Z1782 u102 102),Z5243,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6784 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R (R Z7629 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z4885 u72 72),Z1095,Z1095⟩,⟨Z2060,(R (R Z5454 u29 29) u93 93),Z2060,Z2060⟩,⟨(R u87 Z2817 87),(R Z7006 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z271,Z4084,Z271,Z271⟩,⟨Z1215,Z5041,Z1215,Z1215⟩,⟨(R u43 Z2247 43),(R (R (R Z5727 u29 29) u93 93) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,(R Z7295 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4514 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1563,(R (R Z5157 u78 78) u102 102),Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6230 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4763 u72 72) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z5272,Z1853,Z1853⟩,⟨Z2651,Z6834,Z2651,Z2651⟩,⟨Z3545,(R (R Z7684 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5487 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2844,(R Z7056 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),(R Z4152 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1232 87),(R Z5067 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2301 45),(R (R Z5749 u29 29) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7327 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4547 u29 29) u93 93),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1625,(R Z5178 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩,⟨⟨Z928,(R Z4789 u72 72),Z928,Z928⟩,⟨Z1883,Z5298,Z1883,Z1883⟩,⟨Z2677,(R Z6892 u30 30),Z2677,Z2677⟩,⟨Z3620,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z7845 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1016,(R Z4836 u72 72),Z1016,Z1016⟩,⟨Z1968,(R (R Z5369 u29 29) u93 93),Z1968,Z1968⟩,⟨Z2749,(R Z6930 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z187,Z3885,Z187,Z187⟩,⟨(R u87 Z1175 87),Z4965,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2204,Z5611,Z2204,Z2204⟩,⟨Z2882,(R Z7184 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),Z4230,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1335 92),(R Z5096 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2328 109),Z5778,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R (R Z7365 u16 16) u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4644 u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,Z5215,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,(R (R Z7577 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1032 92),(R Z4866 u72 72),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2047,Z5399,Z2047,Z2047⟩,⟨(R Z2784 u102 102),Z6976,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4012 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1191 87),(R Z5013 u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2233 107),(R (R Z5710 u29 29) u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2956,(R Z7261 u30 30),Z2956,Z2956⟩⟩,⟨⟨Z489,Z4348,Z489,Z489⟩,⟨(R u92 Z1450 92),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5833 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R Z4746 u72 72),Z776,Z776⟩,⟨(R u43 Z1793 43),(R (R Z5259 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,(R (R Z7642 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z4906 u78 78),Z1101,Z1101⟩,⟨Z2064,(R (R Z5458 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2821,(R (R Z7015 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4108,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1219,Z5050,Z1219,Z1219⟩,⟨(R u107 Z2270 107),(R (R Z5732 u29 29) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2986 124),(R Z7303 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4522 u29 29) u93 93) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5161 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2483,(R Z6314 u30 30),Z2483,Z2483⟩,⟨Z3324,(R (R Z7443 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4769 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,Z5279,Z1863,Z1863⟩,⟨(R u124 Z2659 124),(R Z6854 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3553,Z7706,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,Z4932,Z1132,Z1132⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5495,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7073 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z348 u72 72),(R Z4166 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1240,(R Z5075 u78 78),Z1240,Z1240⟩,⟨(R u45 Z2309 45),Z5755,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),(R Z7332 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4551 u29 29) u93 93),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5186 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R (R Z7485 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z932,(R Z4795 u72 72),Z932,Z932⟩,⟨Z1887,Z5303,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6905,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3637,(R Z7792 u30 30),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1020 92),(R (R (R (R Z4851 u29 29) u72 72) u93 93) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2017,Z5375,Z2017,Z2017⟩,⟨Z2757,(R Z6937 u30 30),Z2757,Z2757⟩⟩,⟨⟨Z191,(R (R Z3978 u72 72) u78 78),Z191,Z191⟩,⟨(R u87 Z1179 87),Z4989,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2213 43),Z5616,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4238,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1345 92),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2332 45),Z5784,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3183 u30 30),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,Z5221,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6767 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R Z7598 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z4871 u72 72),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2051,Z5434,Z2051,Z2051⟩,⟨Z2795,(R Z6983 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z261,(R Z4036 u72 72),Z261,Z261⟩,⟨(R u87 Z1196 87),Z5017,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2238 107),(R (R Z5715 u29 29) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u60 60),Z7270,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,Z4368,Z501,Z501⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5148 u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5853,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,Z7406,Z3237,Z3237⟩⟩,⟨⟨Z822,(R (R Z4752 u72 72) u78 78),Z822,Z822⟩,⟨(R u107 Z1815 107),(R (R Z5263 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3501,(R Z7655 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1108,(R Z4912 u78 78),Z1108,Z1108⟩,⟨Z2068,(R (R Z5463 u29 29) u93 93),Z2068,Z2068⟩,⟨(R u87 Z2828 87),(R (R Z7026 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4132 u78 78),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1223 u23 23),(R Z5057 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5738 u29 29) u93 93),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2990,(R Z7308 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z565,(R (R Z4530 u29 29) u93 93),Z565,Z565⟩,⟨(R u27 Z1579 27),(R (R Z5166 u78 78) u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2490 49),(R Z6458 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z7457 u30 30),Z3328,Z3328⟩⟩,⟨⟨Z894,(R Z4775 u72 72),Z894,Z894⟩,⟨Z1873,(R Z5287 u102 102),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R (R Z6862 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3575,(R (R Z7732 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3873,Z150,Z150⟩,⟨Z1136,Z4939,Z1136,Z1136⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5504,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2863,Z7112,Z2863,Z2863⟩⟩,⟨⟨Z359,(R Z4176 u78 78),Z359,Z359⟩,⟨(R Z1279 u29 29),(R (R Z5080 u78 78) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2313 109),(R Z5761 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7337 u16 16),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4558 u102 102),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1656 92),Z5195,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2518 113),Z6736,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7507,Z3392,Z3392⟩⟩,⟨⟨(R Z986 u91 91),(R Z4804 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1899 45),Z5309,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3652,Z7801,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1024 92),(R (R (R Z4855 u29 29) u72 72) u93 93),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2022,Z5380,Z2022,Z2022⟩,⟨Z2769,(R Z6950 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),(R Z3982 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1183 87),(R (R (R Z5004 u29 29) u93 93) u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2222 43),(R Z5628 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2916,(R (R Z7226 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z471,Z4250,Z471,Z471⟩,⟨(R u92 Z1349 92),(R Z5120 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2336 45),(R Z5792 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3202,(R Z7379 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z756,(R (R Z4733 u72 72) u78 78),Z756,Z756⟩,⟨(R Z1778 u102 102),(R Z5239 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2555 113),(R Z6775 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R Z7603 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4878 u72 72) u102 102),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2056,Z5438,Z2056,Z2056⟩,⟨(R Z2810 u23 23),(R Z7002 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z267,(R Z4052 u78 78),Z267,Z267⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨Z2242,(R (R Z5723 u29 29) u93 93),Z2242,Z2242⟩,⟨(R u124 Z2975 124),(R (R Z7289 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4442,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 (R Z1460 u91 91) 92),(R Z5152 u78 78),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R Z2456 u64 64),Z6002,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u128 128),Z7419,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4758 u72 72) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1833,Z5268,Z1833,Z1833⟩,⟨Z2628,Z6824,Z2628,Z2628⟩,⟨Z3519,Z7665,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1123,(R Z4917 u78 78),Z1123,Z1123⟩,⟨Z2083,(R Z5481 u102 102),Z2083,Z2083⟩,⟨Z2834,(R (R Z7035 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z321 u23 23),(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1227,(R Z5063 u78 78),Z1227,Z1227⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5743 u29 29) u93 93),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u43 Z3011 43),(R Z7320 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4538 u29 29) u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1607 87),(R (R Z5171 u78 78) u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7462,Z3353,Z3353⟩⟩,⟨⟨Z920,(R Z4780 u72 72),Z920,Z920⟩,⟨Z1879,Z5292,Z1879,Z1879⟩,⟨(R u124 Z2671 124),(R (R Z6873 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3616,(R Z7772 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,⟨Z1140,Z4947,Z1140,Z1140⟩,⟨Z2176,(R (R Z5601 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2867,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z366,(R (R Z4209 u29 29) u93 93),Z366,Z366⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5084 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2317 109),(R Z5767 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),(R Z7341 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4567,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1665,Z5203,Z1665,Z1665⟩,⟨(R u49 Z2523 49),Z6750,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,(R Z7534 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z993,(R Z4811 u72 72),Z993,Z993⟩,⟨Z1955,(R Z5344 u102 102),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z6920 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3671,(R (R Z7814 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R (R Z7829 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1002,(R (R Z4830 u72 72) u102 102),Z1002,Z1002⟩,⟨Z1965,(R (R Z5366 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2737,(R Z6927 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z166,Z3882,Z166,Z166⟩,⟨Z1145,Z4959,Z1145,Z1145⟩,⟨Z2201,(R (R Z5607 u29 29) u93 93),Z2201,Z2201⟩,⟨Z2876,(R (R Z7179 u16 16) u30 30),Z2876,Z2876⟩⟩,⟨⟨(R Z378 u16 16),Z4216,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,(R Z5093 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2325 109),Z5774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4616,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5211 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z6757,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R (R Z7563 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1029 92),(R Z4861 u72 72),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2043,(R Z5390 u102 102),Z2043,Z2043⟩,⟨(R Z2781 u102 102),(R (R Z6970 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4006 u29 29) u72 72) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1188 87),(R (R Z5010 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2228 107),Z5652,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z7240,Z2942,Z2942⟩⟩,⟨⟨Z483,Z4280,Z483,Z483⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u109 Z2358 109),(R Z5821 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),(R Z7393 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z773,(R Z4741 u72 72),Z773,Z773⟩,⟨Z1784,Z5245,Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z6785,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R (R Z7632 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z4894 u72 72),Z1096,Z1096⟩,⟨Z2061,(R (R Z5455 u29 29) u93 93),Z2061,Z2061⟩,⟨Z2818,(R Z7007 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z272,Z4088,Z272,Z272⟩,⟨Z1216,Z5043,Z1216,Z1216⟩,⟨(R u43 Z2249 43),(R (R (R Z5728 u29 29) u93 93) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2983 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4515 u29 29) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5158 u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2476,(R Z6234 u16 16),Z2476,Z2476⟩,⟨Z3318,(R (R Z7433 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4764 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5273,Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R Z6848 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3546,(R (R Z7687 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R Z4926 u29 29) u93 93),Z1128,Z1128⟩,⟨(R (R Z2099 u72 72) u102 102),Z5488,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2846,(R (R Z7059 u16 16) u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),(R Z4156 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1234 87),(R Z5068 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 Z2306 45),(R (R Z5752 u29 29) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7328 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4548 u29 29) u93 93),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5179 u78 78),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2510 113),(R Z6715 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7475,Z3375,Z3375⟩⟩,⟨⟨Z929,(R (R Z4791 u72 72) u102 102),Z929,Z929⟩,⟨Z1884,Z5299,Z1884,Z1884⟩,⟨Z2681,Z6895,Z2681,Z2681⟩,⟨Z3632,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R (R Z7850 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u92 Z1017 92),(R Z4837 u72 72),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1969,(R (R Z5371 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2750,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u72 72),Z3886,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1176 87),(R (R Z4980 u29 29) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2205,Z5612,Z2205,Z2205⟩,⟨Z2885,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1338,(R Z5098 u78 78),Z1338,Z1338⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4646 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,Z5216,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z6764 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R Z7579 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1033 92),(R Z4867 u72 72),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2048,Z5403,Z2048,Z2048⟩,⟨(R Z2785 u102 102),Z6978,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),Z5014,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2234 107),(R (R Z5711 u29 29) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2964,(R Z7263 u30 30),Z2964,Z2964⟩⟩,⟨⟨Z495,Z4354,Z495,Z495⟩,⟨(R u92 Z1451 92),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5834 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),Z7399,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z809,(R Z4747 u72 72),Z809,Z809⟩,⟨(R u43 Z1801 43),(R (R (R Z5260 u29 29) u93 93) u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),Z6794,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,(R Z7652 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z4908 u78 78),Z1102,Z1102⟩,⟨Z2065,(R (R Z5459 u29 29) u93 93),Z2065,Z2065⟩,⟨(R u87 Z2822 87),Z7016,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4120,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1220,Z5052,Z1220,Z1220⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5734 u29 29) u93 93),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2987 124),(R Z7304 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4524 u29 29) u93 93) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1571 u78 78),(R Z5163 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2484 u128 128),Z6326,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3325,(R Z7453 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z5283,Z1866,Z1866⟩,⟨Z2660,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2660,Z2660⟩,⟨Z3557,Z7710,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z4933,Z1133,Z1133⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5498,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R Z7086 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z354,(R Z4168 u78 78),Z354,Z354⟩,⟨Z1242,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1242,Z1242⟩,⟨(R u45 Z2310 45),Z5757,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7334 u16 16) u30 30),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4552 u29 29) u93 93),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5188 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),Z6725,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R Z7488 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z933,(R Z4797 u72 72),Z933,Z933⟩,⟨Z1888,Z5305,Z1888,Z1888⟩,⟨(R u49 Z2700 49),(R Z6908 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3639,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R (R (R Z4852 u29 29) u72 72) u93 93),Z1021,Z1021⟩,⟨Z2018,Z5376,Z2018,Z2018⟩,⟨Z2759,Z6938,Z2759,Z2759⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3979 u72 72) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1180 87),Z4990,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2214 43),(R Z5617 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),(R Z7206 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z455,Z4240,Z455,Z455⟩,⟨(R u92 Z1346 92),(R Z5117 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2333 45),Z5785,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7375 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4704,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1756,(R (R Z5236 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R Z7599 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4872 u72 72),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2052,(R Z5435 u102 102),Z2052,Z2052⟩,⟨Z2801,Z6984,Z2801,Z2801⟩⟩,⟨⟨Z262,(R Z4044 u72 72),Z262,Z262⟩,⟨(R u87 Z1197 87),Z5019,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2239 107),(R (R Z5716 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2971,(R (R Z7271 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z505,(R (R Z4426 u29 29) u93 93),Z505,Z505⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5149 u78 78) u102 102),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5859,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3248,(R (R Z7410 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4753 u72 72) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5264 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,(R Z7656 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z4913 u78 78) u102 102),Z1111,Z1111⟩,⟨Z2069,(R Z5473 u102 102),Z2069,Z2069⟩,⟨Z2830,(R (R Z7030 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z300,(R Z4138 u78 78),Z300,Z300⟩,⟨(R Z1224 u23 23),(R Z5058 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2275 107),(R (R Z5739 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2991,(R (R Z7311 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4532 u29 29) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1582,(R (R Z5167 u78 78) u102 102),Z1582,Z1582⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z7459 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z906,(R (R Z4776 u72 72) u102 102),Z906,Z906⟩,⟨Z1875,(R Z5288 u102 102),Z1875,Z1875⟩,⟨Z2666,Z6863,Z2666,Z2666⟩,⟨Z3613,(R Z7769 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z1137,(R (R Z4941 u29 29) u93 93),Z1137,Z1137⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5505,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z360,(R Z4184 u78 78),Z360,Z360⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5081 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 Z2314 109),(R Z5763 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7338 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z613,(R Z4559 u102 102),Z613,Z613⟩,⟨(R u92 Z1657 92),(R (R Z5197 u29 29) u93 93),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2520 113),(R Z6739 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R (R Z7511 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z989,(R (R Z4805 u72 72) u102 102),Z989,Z989⟩,⟨(R u109 Z1930 109),Z5312,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z6917 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3653,(R (R Z7802 u64 64) u128 128),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R (R Z4857 u29 29) u72 72) u93 93),Z1025,Z1025⟩,⟨Z2023,Z5381,Z2023,Z2023⟩,⟨Z2771,(R (R Z6958 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),(R Z3983 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R (R Z5005 u29 29) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2223 43),(R Z5630 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z7229 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,(R (R Z4270 u29 29) u93 93),Z472,Z472⟩,⟨Z1350,(R Z5122 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2337 45),Z5803,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3204,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z758,(R Z4734 u72 72),Z758,Z758⟩,⟨(R Z1779 u102 102),Z5240,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R (R Z4879 u72 72) u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2057,Z5439,Z2057,Z2057⟩,⟨(R Z2813 u23 23),(R Z7003 u30 30),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z268,Z4060,Z268,Z268⟩,⟨Z1212,(R Z5031 u102 102),Z1212,Z1212⟩,⟨(R u43 Z2243 43),(R (R Z5724 u29 29) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2976 124),(R (R Z7292 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4452,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1556,(R Z5153 u78 78),Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R Z6038 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4759 u72 72) u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1837,(R Z5269 u102 102),Z1837,Z1837⟩,⟨Z2647,(R (R Z6828 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3521,(R (R Z7666 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,(R Z4919 u78 78),Z1124,Z1124⟩,⟨Z2092,(R Z5482 u102 102),Z2092,Z2092⟩,⟨Z2840,(R (R Z7036 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z323 u23 23),(R (R (R Z4147 u29 29) u78 78) u93 93),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1228 87),(R Z5064 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 Z2298 45),(R (R Z5745 u29 29) u93 93),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7321 u16 16),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4540 u29 29) u93 93),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1608,(R Z5173 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩,⟨⟨Z921,(R Z4782 u72 72),Z921,Z921⟩,⟨Z1880,Z5294,Z1880,Z1880⟩,⟨(R u124 Z2672 124),(R (R Z6880 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3617,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z3878,Z162,Z162⟩,⟨Z1141,Z4951,Z1141,Z1141⟩,⟨Z2177,(R (R Z5602 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2869,Z7152,Z2869,Z2869⟩⟩,⟨⟨Z369,(R (R Z4210 u29 29) u93 93),Z369,Z369⟩,⟨Z1307,(R Z5086 u78 78),Z1307,Z1307⟩,⟨(R u109 Z2320 109),Z5768,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4568,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1668 92),Z5204,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2524 49),Z6752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7537 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z995,(R Z4812 u72 72),Z995,Z995⟩,⟨Z1956,Z5347,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3672,(R (R Z7816 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R (R Z7839 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1005,(R Z4833 u72 72),Z1005,Z1005⟩,⟨Z1966,(R (R Z5367 u29 29) u93 93),Z1966,Z1966⟩,⟨Z2742,(R Z6928 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z167,Z3883,Z167,Z167⟩,⟨Z1146,Z4962,Z1146,Z1146⟩,⟨Z2202,Z5608,Z2202,Z2202⟩,⟨Z2878,(R Z7180 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z379 u16 16),Z4220,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5094 u78 78) u102 102),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2326 109),Z5775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5213,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z6759,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R Z7569 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1030 92),(R Z4863 u72 72),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2044,(R Z5393 u102 102),Z2044,Z2044⟩,⟨Z2782,Z6971,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4008 u29 29) u72 72) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1189 87),(R (R Z5011 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2229 107),(R (R Z5708 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R (R Z7247 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z484,(R Z4340 u102 102),Z484,Z484⟩,⟨(R (R u27 Z1384 27) u28 28),(R (R (R Z5141 u29 29) u78 78) u93 93),(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u109 Z2361 109),(R Z5828 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3210 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z774,(R (R Z4743 u72 72) u102 102),Z774,Z774⟩,⟨(R u43 Z1789 43),Z5246,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7634 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z4904 u78 78),Z1098,Z1098⟩,⟨Z2062,(R (R (R Z5456 u29 29) u93 93) u102 102),Z2062,Z2062⟩,⟨Z2819,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z273,(R Z4092 u102 102),Z273,Z273⟩,⟨Z1217,Z5046,Z1217,Z1217⟩,⟨(R u43 Z2251 43),(R (R (R Z5730 u29 29) u93 93) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2984 124),(R Z7299 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4516 u29 29) u93 93),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5159 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2479,(R Z6236 u16 16),Z2479,Z2479⟩,⟨Z3320,(R Z7435 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4766 u72 72) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,Z5275,Z1859,Z1859⟩,⟨(R Z2653 u60 60),(R Z6849 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3547,(R Z7703 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z4927,Z1130,Z1130⟩,⟨(R Z2100 u72 72),Z5492,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2847,(R Z7062 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4158 u78 78) u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),(R Z5069 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2307 45),(R Z5753 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7330 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4549 u29 29) u93 93),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5181 u78 78),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z6719,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,(R (R Z7478 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z930,(R Z4793 u72 72),Z930,Z930⟩,⟨Z1885,Z5301,Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3633,(R Z7789 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R (R Z7851 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1018,(R (R (R Z4849 u29 29) u72 72) u93 93),Z1018,Z1018⟩,⟨Z1996,Z5373,Z1996,Z1996⟩,⟨Z2751,Z6933,Z2751,Z2751⟩⟩,⟨⟨(R Z189 u72 72),(R Z3974 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1177 87),Z4981,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2206,Z5613,Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R Z7193 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5100 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2330 45),Z5781,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7367 u16 16) u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4648 u102 102),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1749,Z5218,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6765 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R (R Z7587 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R (R Z4868 u72 72) u102 102),Z1034,Z1034⟩,⟨Z2049,Z5408,Z2049,Z2049⟩,⟨(R Z2786 u102 102),Z6980,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z247,(R (R Z4020 u72 72) u102 102),Z247,Z247⟩,⟨(R u87 Z1193 87),Z5015,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2235 107),(R (R Z5712 u29 29) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4356,Z499,Z499⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5839,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7402 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z810,(R Z4750 u72 72),Z810,Z810⟩,⟨(R u43 Z1802 43),(R (R Z5261 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,(R Z7653 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z4910 u29 29) u78 78) u93 93),Z1105,Z1105⟩,⟨Z2066,(R (R Z5460 u29 29) u93 93),Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R (R Z7021 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4124 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1221,Z5053,Z1221,Z1221⟩,⟨(R u107 Z2272 107),(R (R Z5736 u29 29) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2988 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4526 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z5164 u78 78),Z1572,Z1572⟩,⟨(R Z2485 u128 128),Z6328,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3326,(R Z7455 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4773 u29 29) u72 72) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z5284,Z1869,Z1869⟩,⟨(R u124 Z2662 124),Z6856,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3566,(R (R Z7711 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1134,Z4935,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5499,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R Z7098 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z356,(R Z4170 u78 78),Z356,Z356⟩,⟨Z1245,(R Z5078 u78 78),Z1245,Z1245⟩,⟨(R u45 Z2311 45),Z5759,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7335 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z608 92),Z4556,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5189 u78 78),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨Z934,(R Z4800 u72 72),Z934,Z934⟩,⟨Z1889,Z5306,Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6909,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,(R (R (R Z4853 u29 29) u72 72) u93 93),Z1022,Z1022⟩,⟨Z2020,Z5377,Z2020,Z2020⟩,⟨Z2762,Z6942,Z2762,Z2762⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3980 u72 72) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1181 87),(R (R Z5002 u29 29) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2216 43),(R Z5625 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),Z7210,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨(R u92 Z1347 92),(R Z5118 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2334 45),Z5788,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z748 u16 16),Z4718,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,Z5237,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6771 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7600 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1065 u23 23),(R Z4875 u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2053,Z5436,Z2053,Z2053⟩,⟨Z2804,(R (R Z6991 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z263,(R Z4048 u72 72),Z263,Z263⟩,⟨(R u87 Z1198 87),Z5020,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2240 107),(R (R (R Z5717 u29 29) u93 93) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2972 u60 60),(R (R Z7282 u64 64) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4428 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5150 u78 78),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5868,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,Z7411,Z3252,Z3252⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4755 u72 72) u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z5266 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6809 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z7658 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z4914 u78 78),Z1114,Z1114⟩,⟨Z2080,Z5475,Z2080,Z2080⟩,⟨(R u87 Z2831 87),Z7031,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z304,(R Z4140 u78 78),Z304,Z304⟩,⟨(R Z1225 u23 23),(R Z5060 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5741 u29 29) u93 93),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2997,(R Z7316 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4534 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z5168 u78 78) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2495 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z907,(R Z4777 u72 72),Z907,Z907⟩,⟨Z1876,(R Z5290 u102 102),Z1876,Z1876⟩,⟨(R u124 Z2668 124),(R (R Z6868 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3614,(R Z7770 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨Z1138,Z4942,Z1138,Z1138⟩,⟨Z2155,(R (R Z5598 u29 29) u93 93),Z2155,Z2155⟩,⟨(R Z2865 u64 64),(R Z7138 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z363,(R Z4188 u78 78),Z363,Z363⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5082 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 Z2315 109),(R Z5764 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z7339 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z618,(R Z4560 u102 102),Z618,Z618⟩,⟨(R u92 Z1662 92),Z5198,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2521 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,Z7517,Z3394,Z3394⟩⟩,⟨⟨Z990,(R Z4807 u72 72),Z990,Z990⟩,⟨(R u109 Z1931 109),(R (R Z5316 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z6918 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,Z7806,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1026 92),(R (R (R Z4858 u29 29) u72 72) u93 93),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2029,(R Z5382 u102 102),Z2029,Z2029⟩,⟨Z2773,Z6959,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),(R Z3984 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),(R (R Z5006 u29 29) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2224 43),Z5634,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7230,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R (R Z4272 u29 29) u93 93),Z475,Z475⟩,⟨Z1351,(R Z5126 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2338 45),Z5807,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z764,(R Z4736 u72 72),Z764,Z764⟩,⟨(R Z1780 u102 102),Z5241,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2557 113),Z6779,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R Z7611 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),(R (R Z4881 u72 72) u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2058,Z5441,Z2058,Z2058⟩,⟨Z2815,(R Z7004 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z269,(R (R Z4078 u29 29) u93 93),Z269,Z269⟩,⟨Z1213,(R Z5032 u102 102),Z1213,Z1213⟩,⟨(R u43 Z2244 43),(R (R (R Z5725 u29 29) u93 93) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,(R Z7293 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z511 u78 78),Z4468,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1558,(R Z5155 u78 78),Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6040 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R Z7425 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R (R Z4760 u72 72) u78 78) u102 102),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1849,Z5270,Z1849,Z1849⟩,⟨(R Z2649 u60 60),(R Z6830 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3524,(R (R Z7672 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R Z4920 u78 78),Z1125,Z1125⟩,⟨(R Z2096 u102 102),(R Z5484 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2841,(R Z7053 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z325 u23 23),(R (R (R Z4148 u29 29) u78 78) u93 93),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1229 87),(R (R Z5065 u78 78) u102 102),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2299 45),(R (R Z5746 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7323 u16 16) u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z592,(R (R Z4545 u29 29) u93 93),Z592,Z592⟩,⟨(R u87 Z1618 87),(R Z5176 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),Z6666,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,(R (R Z7467 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z922,(R Z4783 u72 72),Z922,Z922⟩,⟨Z1881,Z5296,Z1881,Z1881⟩,⟨Z2673,(R Z6885 u16 16),Z2673,Z2673⟩,⟨Z3618,(R Z7777 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,⟨Z1142,Z4953,Z1142,Z1142⟩,⟨Z2178,(R (R Z5603 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2870,(R (R Z7162 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z372,(R (R Z4211 u29 29) u93 93),Z372,Z372⟩,⟨Z1315,(R Z5087 u78 78),Z1315,Z1315⟩,⟨(R u109 Z2322 109),Z5770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3134 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4572,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1675 u128 128),Z5206,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2525 49),Z6753,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z996,(R (R (R Z4827 u29 29) u72 72) u93 93),Z996,Z996⟩,⟨Z1959,Z5351,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z6924 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3675,(R (R Z7817 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z7842 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1008,(R Z4834 u72 72),Z1008,Z1008⟩,⟨Z1967,(R (R Z5368 u29 29) u93 93),Z1967,Z1967⟩,⟨Z2748,(R Z6929 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z182,Z3884,Z182,Z182⟩,⟨Z1147,Z4964,Z1147,Z1147⟩,⟨Z2203,(R Z5609 u102 102),Z2203,Z2203⟩,⟨Z2879,(R Z7181 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),(R Z4224 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1334 92),(R Z5095 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2327 109),Z5777,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3158,(R (R Z7364 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4628 u102 102),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5214 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6762,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,Z7574,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1031,(R Z4864 u72 72),Z1031,Z1031⟩,⟨Z2046,(R Z5395 u102 102),Z2046,Z2046⟩,⟨(R Z2783 u102 102),(R Z6973 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4010 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),Z5012,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2230 107),(R (R (R Z5709 u29 29) u93 93) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2953,(R Z7257 u30 30),Z2953,Z2953⟩⟩,⟨⟨Z488,Z4346,Z488,Z488⟩,⟨(R (R u27 Z1385 27) u28 28),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5831 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z775,(R Z4745 u72 72),Z775,Z775⟩,⟨(R u43 Z1792 43),(R (R Z5258 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2591 49),Z6791,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3491,Z7635,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,(R Z4905 u78 78),Z1099,Z1099⟩,⟨Z2063,(R (R Z5457 u29 29) u93 93),Z2063,Z2063⟩,⟨(R u87 Z2820 87),Z7014,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4100,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1218,Z5047,Z1218,Z1218⟩,⟨(R u107 Z2269 107),(R (R (R Z5731 u29 29) u93 93) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2985 124),(R Z7300 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4520 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5160 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4767 u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,Z5276,Z1862,Z1862⟩,⟨(R Z2654 u60 60),(R Z6851 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3550,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z4931,Z1131,Z1131⟩,⟨(R (R Z2101 u72 72) u102 102),Z5493,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2850,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4160 u78 78) u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1238,(R Z5071 u78 78),Z1238,Z1238⟩,⟨(R u45 Z2308 45),Z5754,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z602,(R (R Z4550 u29 29) u93 93),Z602,Z602⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5182 u78 78),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6722 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3380,(R (R Z7482 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z931,(R Z4794 u72 72),Z931,Z931⟩,⟨Z1886,Z5302,Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R Z6901 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3635,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R (R Z4850 u29 29) u72 72) u93 93),Z1019,Z1019⟩,⟨Z2006,(R Z5374 u102 102),Z2006,Z2006⟩,⟨Z2754,Z6934,Z2754,Z2754⟩⟩,⟨⟨(R Z190 u72 72),(R Z3976 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1178 87),(R Z4983 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2212 43),Z5615,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),Z7194,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4236,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1344 92),(R Z5101 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7368 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1754,Z5220,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6766 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7597 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R Z4870 u72 72),Z1038,Z1038⟩,⟨Z2050,(R (R Z5432 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2787,(R (R Z6981 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z249,(R Z4032 u72 72),Z249,Z249⟩,⟨(R u87 Z1194 87),Z5016,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2237 107),(R (R Z5713 u29 29) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u60 60),Z7266,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z500,Z4366,Z500,Z500⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5843,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3236 u64 64),Z7405,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z813,(R (R Z4751 u72 72) u78 78),Z813,Z813⟩,⟨Z1807,(R (R Z5262 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z6797 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R Z7654 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z4911 u78 78),Z1107,Z1107⟩,⟨Z2067,(R (R Z5462 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2827,Z7023,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4128 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1222 u23 23),Z5056,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2273 107),(R (R Z5737 u29 29) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,(R Z7307 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4528 u29 29) u93 93),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1578 27),(R (R Z5165 u78 78) u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2486 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3327,(R Z7456 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z883,(R Z4774 u72 72),Z883,Z883⟩,⟨Z1870,(R Z5285 u102 102),Z1870,Z1870⟩,⟨(R u124 Z2663 124),Z6861,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3572,(R (R Z7729 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1135,Z4936,Z1135,Z1135⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5502,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R Z7109 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z357,(R Z4172 u78 78),Z357,Z357⟩,⟨(R Z1253 u72 72),(R Z5079 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z2312 45),Z5760,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7336 u16 16),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4557 u102 102),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1652 92),(R Z5192 u78 78),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2517 113),(R Z6732 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3388,(R Z7503 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4802 u29 29) u72 72) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z5308,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z6910,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3651,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1023 92),(R (R (R Z4854 u29 29) u72 72) u93 93),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2021,Z5378,Z2021,Z2021⟩,⟨Z2764,(R (R Z6945 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z194,(R Z3981 u72 72),Z194,Z194⟩,⟨(R u87 Z1182 87),(R (R Z5003 u29 29) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2221 43),(R Z5626 u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z7218 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4248,Z466,Z466⟩,⟨(R u92 Z1348 92),(R (R Z5119 u78 78) u102 102),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2335 45),(R Z5791 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3193,(R Z7377 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,Z5238,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z6772 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7601 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1067 u29 29),(R (R Z4876 u72 72) u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2054,Z5437,Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R Z7001 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z265,(R Z4050 u78 78),Z265,Z265⟩,⟨(R u87 Z1199 87),Z5023,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2241 107),(R (R Z5719 u29 29) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),(R (R Z7286 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4432,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5151 u78 78),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2435,Z5953,Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R Z7414 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R (R Z4757 u29 29) u72 72) u78 78) u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5267 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6820 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3517,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,(R Z4915 u78 78),Z1122,Z1122⟩,⟨Z2081,Z5480,Z2081,Z2081⟩,⟨(R u87 Z2833 87),(R (R Z7033 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z309,(R (R (R Z4145 u29 29) u78 78) u93 93),Z309,Z309⟩,⟨(R Z1226 u23 23),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2277 107),(R (R Z5742 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4536 u29 29) u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u87 Z1606 87),(R (R Z5170 u78 78) u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2496 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩,⟨⟨Z908,(R Z4779 u72 72),Z908,Z908⟩,⟨Z1877,(R Z5291 u102 102),Z1877,Z1877⟩,⟨(R u124 Z2669 124),Z6869,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3615,(R Z7771 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z160,Z160⟩,⟨Z1139,Z4946,Z1139,Z1139⟩,⟨Z2175,(R (R (R Z5600 u29 29) u93 93) u102 102),Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R Z7140 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z365,Z4190,Z365,Z365⟩,⟨(R Z1304 u91 91),(R Z5083 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2316 109),(R Z5766 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),(R Z7340 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4562,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1663 92),Z5202,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨Z2522,Z6749,Z2522,Z2522⟩,⟨Z3395,(R Z7531 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z992,(R Z4809 u72 72),Z992,Z992⟩,⟨(R Z1939 u102 102),(R (R Z5341 u29 29) u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R Z6919 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,(R (R Z7811 u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z4859 u72 72),Z1027,Z1027⟩,⟨Z2032,Z5384,Z2032,Z2032⟩,⟨Z2775,(R Z6962 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),(R Z3988 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),(R (R Z5007 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2225 43),Z5646,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z477,Z4274,Z477,Z477⟩,⟨Z1353,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1353,Z1353⟩,⟨(R u45 Z2339 45),(R Z5818 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),(R Z7388 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z767,(R Z4738 u72 72),Z767,Z767⟩,⟨Z1781,Z5242,Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z6781,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R (R Z7622 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u93 93),(R Z4884 u72 72),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2059,Z5442,Z2059,Z2059⟩,⟨Z2816,(R Z7005 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z270,(R (R Z4080 u29 29) u93 93),Z270,Z270⟩,⟨Z1214,(R Z5035 u102 102),Z1214,Z1214⟩,⟨(R u43 Z2246 43),(R (R (R Z5726 u29 29) u93 93) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2979,(R Z7294 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z512,(R (R Z4513 u29 29) u93 93),Z512,Z512⟩,⟨Z1560,(R Z5156 u78 78),Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6066 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z7429,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4761 u72 72) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5271,Z1850,Z1850⟩,⟨(R Z2650 u60 60),Z6831,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3525,(R (R Z7681 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,Z4922,Z1126,Z1126⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5486 u102 102),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2843,(R Z7054 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z326 u23 23),(R Z4150 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1231 87),(R Z5066 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2300 45),(R (R Z5748 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7325 u16 16),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z593,(R (R Z4546 u29 29) u93 93),Z593,Z593⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5177 u78 78),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,Z7468,Z3372,Z3372⟩⟩,⟨⟨Z925,(R (R (R Z4788 u29 29) u72 72) u93 93),Z925,Z925⟩,⟨Z1882,Z5297,Z1882,Z1882⟩,⟨(R u124 Z2674 124),Z6889,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3619,(R Z7778 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z1143,(R (R Z4955 u29 29) u93 93),Z1143,Z1143⟩,⟨Z2195,(R (R Z5604 u29 29) u93 93),Z2195,Z2195⟩,⟨Z2872,(R Z7175 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4212 u29 29) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1316,(R Z5089 u78 78),Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z5772,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),(R Z7345 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4584,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5207,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6755 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,(R (R Z7545 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z999,(R Z4828 u72 72),Z999,Z999⟩,⟨Z1962,(R (R Z5363 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2731,(R Z6925 u16 16),Z2731,Z2731⟩,⟨Z3677,Z7819,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31056 ok31056)
