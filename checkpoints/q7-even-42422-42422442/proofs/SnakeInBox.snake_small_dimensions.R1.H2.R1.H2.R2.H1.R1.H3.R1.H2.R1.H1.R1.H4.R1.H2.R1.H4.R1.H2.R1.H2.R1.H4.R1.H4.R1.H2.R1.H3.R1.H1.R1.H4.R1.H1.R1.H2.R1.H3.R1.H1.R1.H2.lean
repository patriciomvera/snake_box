import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 8265069192104676802624) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 8781587024572645507120) (lf 131405666967695) (lf 131405666967695)) (lf 8892402629997261095088)) (node (node (lf 84122371432581) (lf 7600959357463881646096) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176731336846) (lf 747672308961034248) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 974919) (lf 3522833)) (node (node (lf 12013723795) (lf 109961766567966) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 11140562982) (lf 66524279021593) (lf 66524279021593)) (lf 1925349) (lf 3359055)) (node (node (lf 104464276209814) (lf 12214435894) (lf 104464276209814) (lf 104464276209814)) (node (lf 117111478853765) (lf 134155988795496) (lf 117111478853765) (lf 117111478853765)) (lf 1080992019110232232) (lf 89619861962768))) (node (node (node (lf 1335443) (lf 1008908582051905594) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 8855446074954330406990) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 8707908139066776682552) (lf 53331750412305) (lf 53331750412305)) (lf 2023667)) (node (node (lf 1400971) (lf 7600815246673852039192) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 1153029265873731592) (lf 12953460909) (lf 12953460909)) (lf 6510288981) (lf 3227941)) (node (node (lf 10268893331) (lf 94569274638376) (lf 10268893331) (lf 10268893331)) (node (lf 104466155454618) (lf 130853293113386) (lf 104466155454618) (lf 104466155454618)) (lf 7852597349) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 116561118134336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 936838887815741476) (lf 40136939708425) (lf 40136939708425)) (lf 110016382146554406048989228) (lf 107212585238552))) (node (node (node (lf 11074183301) (lf 1008922875703066708) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 950352990869733412) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 8707800059272789360708) (lf 132506252353743) (lf 132506252353743)) (lf 1999084)) (node (node (lf 9961593089371192508422) (lf 10201530392) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089973376418857106) (lf 8707601871202370748430) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1008925627771322520) (lf 3162419)) (node (node (lf 101715094462601) (lf 7600923341861002149928) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 104465550524466) (lf 12819325111) (lf 12819325111)) (lf 16443547845) (lf 3309933)) (node (node (lf 1384489) (lf 123159127523406) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 1098969576328626214) (lf 119311039013001) (lf 119311039013001)) (lf 1958119) (lf 878301994170105896))) (node (node (node (lf 7305658333200028598407) (lf 774698305845559312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 91268592222216) (lf 16040583345) (lf 16040583345)) (lf 1990867) (lf 3162371)) (node (node (lf 44531361898505) (lf 954846691940007960) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418983) (lf 91270471270436) (lf 135801968418983) (lf 135801968418983)) (lf 1843297) (lf 3473729)) (node (node (lf 1269907) (lf 123156845821996) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 15838576700) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959) (lf 3424633)) (node (node (lf 31339370061833) (lf 8855446061760190873654) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 7010591507102250238000) (lf 15772246155) (lf 15772246155)) (lf 13577312604388730732592) (lf 12483584058)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769597188259894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 1008916274136842312) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416656526) (lf 1153049059767681072) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443662515)) (node (node (lf 110511187435657) (lf 927820693310636048) (lf 110511187435657) (lf 110511187435657)) (node (lf 62125695672361) (lf 8560054936911655288840) (lf 62125695672361) (lf 62125695672361)) (lf 1777875) (lf 3375385)) (node (node (lf 1243006692703223812) (lf 10604183582) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105565532897432) (lf 129753513033766) (lf 105565532897432) (lf 105565532897432)) (lf 1925351) (lf 3490127)) (node (node (lf 303139) (lf 12214796342) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 17181868148) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315742763) (lf 107212048367632))) (node (node (node (lf 2483101701) (lf 107215269593152) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 14161330214) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 936853181466918972) (lf 44535388905489) (lf 44535388905489)) (lf 16577781943)) (node (node (lf 1187979) (lf 7600833261072361553944) (lf 1187979) (lf 1187979)) (node (lf 16174686353) (lf 90169483231246) (lf 16174686353) (lf 16174686353)) (lf 6510288969) (lf 3162407)) (node (node (lf 10671546515) (lf 109962437656616) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 101166881374256) (lf 35738222026797) (lf 35738222026797)) (lf 7315693637) (lf 3473761)) (node (node (lf 8412490009117514285188) (lf 13422395464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 7674728330355460833316) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957) (lf 13087522846))) (node (node (node (lf 1006706695) (lf 123158389522528) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 1062965521945559082) (lf 11879686309) (lf 11879686309)) (node (lf 123709085524113) (lf 1153049061915164752) (lf 123709085524113) (lf 123709085524113)) (lf 17248936127)) (node (node (lf 9731956871) (lf 7600878297068635340824) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 1153022669206519822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 614427) (lf 3359031)) (node (node (lf 828746454143238280) (lf 7600959370658021179432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 130853829984306) (lf 12819292319) (lf 12819292319)) (lf 7449944167) (lf 3342703)) (node (node (lf 57727112241189) (lf 131955623329876) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1153018273038991402) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856946257) (lf 107213658619944))) (node (node (node (lf 22541666230281) (lf 105562780467216) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040419495) (lf 101164197019656) (lf 16040419495) (lf 16040419495)) (lf 102762974726248130400632900) (lf 3326211)) (node (node (lf 10035389090457605750792) (lf 7379454321087469649950) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651826838) (lf 101166076067876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 12550660251) (lf 8264961094718503436332) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 114361960628286) (lf 1597507) (lf 1597507)) (lf 62129453998121) (lf 3539321)) (node (node (lf 97318121824421) (lf 8855337977568157040698) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052440094493458500) (lf 1153022671488221232) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 141303419363561) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 900827140072210486) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 8265096218100487585864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523156041) (lf 1071957873766400056) (lf 44535523156041) (lf 44535523156041)) (lf 66528306159701)) (node (node (lf 7379382255801213173892) (lf 8855364976076177129488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416572945) (lf 8560081958509419560968) (lf 35737416572945) (lf 35737416572945)) (lf 1728711) (lf 3522841)) (node (node (lf 10268876933) (lf 837756397210255390) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 97867943788586) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3391829)) (node (node (lf 1351843) (lf 113262180548666) (lf 1351843) (lf 1351843)) (node (lf 5302181895) (lf 7231889378995314442276) (lf 5302181895) (lf 5302181895)) (lf 15906726059) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 1008916280780783688) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 14161477688) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 1071964470836232252) (lf 62128917192777) (lf 62128917192777)) (lf 13872496543863466033208)) (node (node (lf 11611021445) (lf 102264782405656) (lf 11611021445) (lf 11611021445)) (node (lf 11289668611578869858322) (lf 101164599672846) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 5973286937) (lf 3162411)) (node (node (lf 12282159239) (lf 123156577386536) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 114361021104176) (lf 35738356244535) (lf 35738356244535)) (lf 6778560549) (lf 3195235)) (node (node (lf 10846928731713944436742) (lf 131954818023496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485877768) (lf 8707800041680603316260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1957999) (lf 878307491057238046))) (node (node (node (lf 4765048839) (lf 7379382255796850196496) (lf 4765048839) (lf 4765048839)) (node (lf 11879669927) (lf 140751649833016) (lf 11879669927) (lf 11879669927)) (lf 1008921229322158224) (lf 140753999085758)) (node (node (lf 13892722831) (lf 900803493458673688) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1071934784022216718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1663131) (lf 3178813)) (node (node (lf 972878684850667656) (lf 8265096200508301541416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 127555697705016) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3482023)) (node (node (lf 57728185999399) (lf 7379535399074901999670) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1044928579018129450) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856716849) (lf 11544059948))) (node (node (node (lf 79791760605864921497911300) (lf 116557896908816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819161231) (lf 129751499767816) (lf 12819161231) (lf 12819161231)) (lf 134704470204565) (lf 3178761)) (node (node (lf 14026940559) (lf 6862963501421172195358) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558553) (lf 114360215797796) (lf 35737953558553) (lf 35737953558553)) (lf 17181712600) (lf 3342661)) (node (node (lf 1261716) (lf 94566053675052) (lf 1261716) (lf 1261716)) (node (lf 1630403) (lf 17181474884) (lf 1630403) (lf 1630403)) (lf 128108608430249) (lf 3383707)) (node (node (lf 128104984289447) (lf 8265069188806141919290) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1062946276330930224) (lf 1695823) (lf 1695823)) (lf 132507191877809) (lf 1335372)))) (node (node (node (node (lf 1597575) (lf 1008906383028650038) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 1080977167783411788) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412361) (lf 8560226100085774745656) (lf 53331750412361) (lf 53331750412361)) (lf 16443547861)) (node (node (lf 1138699) (lf 7379409281792660979736) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333661736) (lf 1062924286098374664) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1630359) (lf 3490079)) (node (node (lf 1237015) (lf 900806794946347038) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 107763548586026) (lf 33539064487963) (lf 33539064487963)) (lf 1990819) (lf 3490135)) (node (node (lf 10773096719422698307588) (lf 12483231802) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512007) (lf 792723698397610020) (lf 13490512007) (lf 13490512007)) (lf 1071986469458493610) (lf 900827138058944536))) (node (node (node (lf 13221568645) (lf 116561319460940) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 16376291444) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553901283135817486237712) (lf 1062977062656868412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248985325)) (node (node (lf 1171471) (lf 113259898847256) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 129751902421006) (lf 133602945163411) (lf 133602945163411)) (lf 14564368537) (lf 3326251)) (node (node (lf 10330573011789929414664) (lf 8264961092519480180776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575611) (lf 134152230699056) (lf 12953575611) (lf 12953575611)) (lf 15638241445) (lf 3342697)) (node (node (lf 12282290311) (lf 15033172044) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 765703200144965670) (lf 128106595147913) (lf 128106595147913)) (lf 16175194319) (lf 954870333990141982))) (node (node (node (lf 13355786375) (lf 8855148803294062952464) (lf 13355786375) (lf 13355786375)) (node (lf 12819243175) (lf 78074452492296) (lf 12819243175) (lf 12819243175)) (lf 1080987069898621072) (lf 2105537)) (node (node (lf 13892837519) (lf 8855364980474223640600) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091751) (lf 96766955749396) (lf 105015777091751) (lf 105015777091751)) (lf 6241820749) (lf 3350935)) (node (node (lf 2080595979) (lf 105564659515436) (lf 2080595979) (lf 2080595979)) (node (lf 35738222010417) (lf 12751192124) (lf 35738222010417) (lf 35738222010417)) (lf 15638257831) (lf 3309941)) (node (node (lf 57727649128485) (lf 900819989085880374) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996939) (lf 8707746001783609655338) (lf 5167996939) (lf 5167996939)) (lf 62129454063665) (lf 94568939356204))) (node (node (node (lf 110510650499207) (lf 7379517363785671557136) (lf 110510650499207) (lf 110510650499207)) (node (lf 855780697633505422) (lf 738665109706276872) (lf 855780697633505422) (lf 855780697633505422)) (lf 1098995421161226388) (lf 3293455)) (node (node (lf 936845489248256136) (lf 774706005379743774) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524279136281) (lf 17181212708) (lf 66524279136281) (lf 66524279136281)) (lf 942183) (lf 3457353)) (node (node (lf 10551960982613777399822) (lf 1080958476622889004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 134154378182736) (lf 46734412128261) (lf 46734412128261)) (lf 1080992019110461640) (lf 10939924496)) (node (node (lf 101716705222821) (lf 900825483691229248) (lf 101716705222821) (lf 101716705222821)) (node (lf 100948774286038799349235726) (lf 7674728336952530599984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419347153) (lf 15033720928))))) (node (node (node (node (node (lf 90117) (lf 16107724912) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 1008911877701107776) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717199) (lf 1153035865627951152) (lf 131405532717199) (lf 131405532717199)) (lf 1990771)) (node (node (lf 92918464454789) (lf 8265042144118633463824) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176328683662) (lf 765686707470549000) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 581655) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 10603823134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 107763280150566) (lf 101717107875993) (lf 101717107875993)) (lf 1990885) (lf 3408207)) (node (node (lf 104464276209806) (lf 116560447045686) (lf 104464276209806) (lf 104464276209806)) (node (lf 954873085387358340) (lf 17181769832) (lf 954873085387358340) (lf 954873085387358340)) (lf 1080992018976014504) (lf 107212048007184))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 8855446078252865290324) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 1153049060304551992) (lf 62127843434513) (lf 62127843434513)) (lf 16577880247)) (node (node (lf 1663115) (lf 94568200896536) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 8707800026287440527368) (lf 11879686289) (lf 11879686289)) (lf 5973385289) (lf 3260709)) (node (node (lf 10671562903) (lf 100066832859176) (lf 10671562903) (lf 10671562903)) (node (lf 104466155389082) (lf 134151828045866) (lf 104466155389082) (lf 104466155389082)) (lf 7047258181) (lf 3375457)) (node (node (lf 95119098552453) (lf 123158187999296) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 1044925280483246116) (lf 57729796874311) (lf 57729796874311)) (lf 13429720636300764741676) (lf 774708756708950046))) (node (node (node (lf 13221666949) (lf 1008922877850550356) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 950356289404665892) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 8707908145663846449220) (lf 123709085573265) (lf 123709085573265)) (lf 17181868268)) (node (node (lf 87420906365067) (lf 6863008534118911098904) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 747675607495917582) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 761939) (lf 3195187)) (node (node (lf 101715094446217) (lf 7822284270745919422504) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 114361155321906) (lf 12819325111) (lf 12819325111)) (lf 16443547813) (lf 3342701)) (node (node (lf 26940786663461) (lf 131955220676686) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 792726996932493354) (lf 128107132035209) (lf 128107132035209)) (lf 1958095) (lf 837761900606865448))) (node (node (node (lf 1122313) (lf 774698308798349328) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 93467615510536) (lf 16040468623) (lf 16040468623)) (lf 1728659) (lf 3195139)) (node (node (lf 44533509398543) (lf 1008889887468552216) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010591510958326464662) (lf 93469494558756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600517712) (lf 3506497)) (node (node (lf 1269899) (lf 131952938975276) (lf 1269899) (lf 1269899)) (node (lf 140750441922744) (lf 15972810812) (lf 140750441922744) (lf 140750441922744)) (lf 1908841) (lf 3449251)) (node (node (lf 57728186064937) (lf 1008906380142968886) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053955576127045770) (lf 7674674293757002055728) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507192107241) (lf 13087752250)))) (node (node (node (node (lf 1106053) (lf 878304194132918326) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 1080973869248512072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1071971074416623758) (lf 8781713125362212110384) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577880243)) (node (node (lf 110512261177481) (lf 1008885487811264528) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605713) (lf 8707628889501600137224) (lf 35737416605713) (lf 35737416605713)) (lf 1777863) (lf 3424537)) (node (node (lf 1243039678052057092) (lf 819741998700740638) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717040758936) (lf 130853024677926) (lf 101717040758936) (lf 101717040758936)) (lf 1990887) (lf 3539279)) (node (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 747687702123823140) (lf 1630279) (lf 1630279)) (lf 7449960491) (lf 878288798956634136))) (node (node (node (lf 4630585349) (lf 109964249628744) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 14161362986) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1071961172301299772) (lf 62128917192781) (lf 62128917192781)) (lf 66528306077753)) (node (node (lf 11611021451) (lf 8855211858086892765208) (lf 11611021451) (lf 11611021451)) (node (lf 132503030800529) (lf 93468018163726) (lf 132503030800529) (lf 132503030800529)) (lf 8120967257) (lf 3211559)) (node (node (lf 12282159251) (lf 11274911784) (lf 12282159251) (lf 12282159251)) (node (lf 173726931304492) (lf 11811651632) (lf 173726931304492) (lf 173726931304492)) (lf 7315693605) (lf 3490145)) (node (node (lf 1026913085091496068) (lf 113263120072776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 8560172045895129923620) (lf 57729259970569) (lf 57729259970569)) (lf 16175177901) (lf 819744752982736926))) (node (node (node (lf 2617319431) (lf 131954482544752) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 116010288382000) (lf 15906250925) (lf 15906250925)) (node (lf 132505178546321) (lf 8781713142954398154832) (lf 132505178546321) (lf 132505178546321)) (lf 17181884654)) (node (node (lf 113809185431687) (lf 8264961083723387158552) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855654) (lf 882783596854083598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825608356753915930) (lf 3408183)) (node (node (lf 972861642219094152) (lf 92367030419496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564855) (lf 12348522552) (lf 1564855) (lf 1564855)) (lf 7047274567) (lf 3408241)) (node (node (lf 31339370061863) (lf 131956428636256) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 7674674290458467172394) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946225) (lf 954870334661230632))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819193999) (lf 9127297032) (lf 12819193999) (lf 12819193999)) (lf 102762089264516544363790356) (lf 3350935)) (node (node (lf 1225023082331250696) (lf 7600815249972386922526) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 9076653868811560468630) (lf 11006345252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 12550627475) (lf 819749698234925100) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 127556100358206) (lf 565315) (lf 565315)) (lf 66527500509225) (lf 3187075)) (node (node (lf 101716168335525) (lf 900822188109135930) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124497688531386436) (lf 882802288551755824) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507192074449) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 100066497495094) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 954873080219074632) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1098979471933276216) (lf 53331750412365) (lf 53331750412365)) (lf 66528306045013)) (node (node (lf 7379454313395251101828) (lf 8855446040869469945872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446953) (lf 882780298319200264) (lf 62126769446953) (lf 62126769446953)) (lf 2023635) (lf 3359007)) (node (node (lf 14295441557) (lf 7600896314765679738910) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 101166478721066) (lf 34638710399027) (lf 34638710399027)) (lf 1925315) (lf 3473749)) (node (node (lf 1368227) (lf 116560715481146) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 7674611236765148987428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943819) (lf 13087473688))) (node (node (node (lf 1122437) (lf 1080973874818842696) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 1728572) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 1044949469739221052) (lf 53331750363153) (lf 53331750363153)) (lf 13872496543862660726840)) (node (node (lf 1417361) (lf 105563317338136) (lf 1417361) (lf 1417361)) (node (lf 11289920813158002606098) (lf 9529950222) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 8120901657) (lf 3195179)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 127555160834096) (lf 35738356244511) (lf 35738356244511)) (lf 15906709733) (lf 3178857)) (node (node (lf 10847144904496058220550) (lf 13422755912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 8707908128071660404772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13503521126143666995278) (lf 900827138461597726))) (node (node (node (lf 9597689991) (lf 6346391609265000529936) (lf 9597689991) (lf 9597689991)) (node (lf 12819243179) (lf 116012436029500) (lf 12819243179) (lf 12819243179)) (lf 1080978823360086160) (lf 16510730430)) (node (node (lf 10671480971) (lf 8265042148516679974936) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091763) (lf 1153049057485979662) (lf 105015777091763) (lf 105015777091763)) (lf 14094516378) (lf 3195197)) (node (node (lf 972878684850651272) (lf 8855446054063609479208) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356260921) (lf 129754720993336) (lf 35738356260921) (lf 35738356260921)) (lf 16040927463) (lf 3506545)) (node (node (lf 57727112241161) (lf 7822257256844736544822) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1062942977796046890) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 11543273516))) (node (node (node (lf 79791760605869320014209030) (lf 123154966773776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040583335) (lf 134149546344456) (lf 16040583335) (lf 16040583335)) (lf 1098997070630109380) (lf 3211529)) (node (node (lf 11879456905) (lf 7379472335485979164702) (lf 11879456905) (lf 11879456905)) (node (lf 66524816023607) (lf 127554355527716) (lf 66524816023607) (lf 66524816023607)) (lf 17181712592) (lf 3211591)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 127557308317776) (lf 1663171) (lf 1663171)) (lf 132506789388457) (lf 878285499884830736)) (node (node (lf 101716168335497) (lf 8855364999165921312826) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806735) (lf 1071953475719888944) (lf 61028331806735) (lf 61028331806735)) (lf 141303419347177) (lf 1597516)))) (node (node (node (node (lf 1204363) (lf 1008913531129298998) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 1080987063388209228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434569) (lf 8707800052675719594040) (lf 62127843434569) (lf 62127843434569)) (lf 134706416615636)) (node (node (lf 2885804043) (lf 711652309108768792) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914660876304) (lf 1071931485487333384) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 2023575) (lf 3522847)) (node (node (lf 2080579607) (lf 1008893184392658974) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232307) (lf 114360618450986) (lf 67624059232307) (lf 67624059232307)) (lf 1597603) (lf 3539287)) (node (node (lf 10773348923201055662114) (lf 109964048269376) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893165191) (lf 8707655926492527198244) (lf 13893165191) (lf 13893165191)) (lf 1941613) (lf 107212584878104))) (node (node (node (lf 1220741) (lf 123158389325900) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 2097235) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085573321) (lf 1099005860212703292) (lf 123709085573321) (lf 123709085573321)) (lf 17181868268)) (node (node (lf 17043571204103) (lf 116558433779736) (lf 17043571204103) (lf 17043571204103)) (node (lf 837769598262853778) (lf 6272631653468280750094) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101272265) (lf 3178801)) (node (node (lf 10330573028832560988180) (lf 7600896320263237877800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575607) (lf 17181311024) (lf 12953575607) (lf 12953575607)) (lf 16443613413) (lf 3178861)) (node (node (lf 15503646887) (lf 16107044940) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 936839987327369254) (lf 128107132035269) (lf 128107132035269)) (lf 1974511) (lf 1008913529518686238))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (node (lf 11879637135) (lf 639585917903945736) (lf 11879637135) (lf 11879637135)) (lf 696403) (lf 17248952545)) (node (node (lf 7600770206283894702214) (lf 927825094175735832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107859607) (lf 9932603412) (lf 101717107859607) (lf 101717107859607)) (lf 794719) (lf 3375425)) (node (node (lf 3959676955) (lf 109962706092076) (lf 3959676955) (lf 3959676955)) (node (lf 11806208975238779568176) (lf 13153894460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577847527) (lf 3252619)) (node (node (lf 31338833158153) (lf 1008906378532192310) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 8560226092389193351210) (lf 7181295691) (lf 7181295691)) (lf 13577312605488510992464) (lf 107213927415852))) (node (node (node (lf 92919001325703) (lf 7379535378184181071888) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731369638) (lf 7231862342004387381256) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 729159) (lf 3375377)) (node (node (lf 3422724115) (lf 100066161770526) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 93469628776486) (lf 35737953443865) (lf 35737953443865)) (lf 942187) (lf 3375437)) (node (node (lf 10551960982613777367054) (lf 102266795671606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 17181573200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992019110461608) (lf 13087408144)) (node (node (lf 97318121808009) (lf 927847081589702720) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465358) (lf 8560172052492199690288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057660081) (lf 15033983072))))) (node (node (node (node (node (lf 90119) (lf 1335416) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 927851479636213832) (lf 101716705222793) (lf 101716705222793)) (node (lf 1071971074416656582) (lf 8707908134668730171440) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852679219)) (node (node (lf 110512261111941) (lf 8855337954478412857360) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450033) (lf 7231889363602151653384) (lf 1450033) (lf 1450033)) (lf 974871) (lf 3277077)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (node (lf 864792845495894168) (lf 114360350015526) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876163) (lf 3440975)) (node (node (lf 104464276177038) (lf 123157516910646) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026930679425286276) (lf 130857722298476) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449976939) (lf 1008913528579162128))) (node (node (node (lf 7158066364012550996100) (lf 102265521111098) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 1008922872817385556) (lf 15772115115) (lf 15772115115)) (node (lf 53331750395977) (lf 1153051259327840312) (lf 53331750395977) (lf 53331750395977)) (lf 2023655)) (node (node (lf 13624270987) (lf 6862963498122637312024) (lf 13624270987) (lf 13624270987)) (node (lf 12953460905) (lf 8707908112678497615880) (lf 12953460905) (lf 12953460905)) (lf 8120901717) (lf 3309861)) (node (node (lf 10268893319) (lf 102265856147496) (lf 10268893319) (lf 10268893319)) (node (lf 102816283967642) (lf 17181261866) (lf 102816283967642) (lf 102816283967642)) (lf 7047258149) (lf 3408225)) (node (node (lf 774711505958748292) (lf 131954281152576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259986953) (lf 1062939679261163556) (lf 57729259986953) (lf 57729259986953)) (lf 16175177963) (lf 878296495940796446))) (node (node (node (lf 13221798021) (lf 116561319755860) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 116009483075620) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595473) (lf 8707908152260916215888) (lf 132505178595473) (lf 132505178595473)) (lf 17249001711)) (node (node (lf 113809185431691) (lf 7084369463003828371480) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 765690006005432334) (lf 1499191) (lf 1499191)) (lf 761931) (lf 3227955)) (node (node (lf 119309428007061) (lf 8265006128515753967656) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564859) (lf 127555295051826) (lf 1564859) (lf 1564859)) (lf 15369543845) (lf 3162479)) (node (node (lf 31338833174565) (lf 13825409102) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 7674638261661448142890) (lf 128107668906121) (lf 128107668906121)) (lf 1974385) (lf 864783498371137576))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819194023) (lf 96766150443016) (lf 12819194023) (lf 12819194023)) (lf 1744981) (lf 3252619)) (node (node (lf 44533509398537) (lf 6862945487022662680606) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 96768029491236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 1532059) (lf 11543707692) (lf 1532059) (lf 1532059)) (node (lf 140750441922736) (lf 16375513148) (lf 140750441922736) (lf 140750441922736)) (lf 66528037642313) (lf 3473785)) (node (node (lf 57727649128457) (lf 7600959380553625829434) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 8560118009296671146032) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363565) (lf 12885426211)))) (node (node (node (node (lf 1138821) (lf 864791194952532022) (lf 1138821) (lf 1138821)) (node (lf 8560081976655523119240) (lf 8265069196502723313736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1071970524325265550) (lf 936846584397135922) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1108019665060905138)) (node (node (lf 110512261243017) (lf 1080943082922934288) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446957) (lf 792708305234821128) (lf 62126769446957) (lf 62126769446957)) (lf 2023641) (lf 3473689)) (node (node (lf 10268876947) (lf 8264961087021922041886) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495894168) (lf 17181229094) (lf 864792845495894168) (lf 864792845495894168)) (lf 1892547) (lf 3244369)) (node (node (lf 352291) (lf 109963645616186) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 6494019616045590200356) (lf 5302198343) (lf 5302198343)) (lf 16040960235) (lf 878294296514854936))) (node (node (node (lf 2483200005) (lf 954873085252239432) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 14161412144) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750395921) (lf 936856480001851452) (lf 53331750395921) (lf 53331750395921)) (lf 13872496543863466164312)) (node (node (lf 1417355) (lf 774702706844860440) (lf 1417355) (lf 1417355)) (node (lf 8855301943827363070096) (lf 96766553096206) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6510288921) (lf 3227943)) (node (node (lf 10671546503) (lf 113260972589096) (lf 10671546503) (lf 10671546503)) (node (lf 173727132655660) (lf 104465416306736) (lf 173727132655660) (lf 173727132655660)) (lf 7852564549) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 116561655005256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8707745998485074772004) (lf 57729796874249) (lf 57729796874249)) (lf 15906676909) (lf 878301993499017246))) (node (node (node (lf 4764803079) (lf 6346364587667236257808) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 950373882396278832) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353681) (lf 1153051260938453072) (lf 132506252353681) (lf 132506252353681)) (lf 17181884606)) (node (node (lf 10671497359) (lf 8855256894083166552088) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 936826793187835918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3424567)) (node (node (lf 972878684850667668) (lf 7822347321140702724136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 104465953177656) (lf 12819292319) (lf 12819292319)) (lf 7047274535) (lf 3441009)) (node (node (lf 26940786663433) (lf 15033368672) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 882798990016872490) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856913489) (lf 1008913530189774888))) (node (node (node (lf 40134926016521) (lf 9664299024) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583339) (lf 114358336749576) (lf 16040583339) (lf 16040583339)) (lf 102762974726248130400632852) (lf 3514795)) (node (node (lf 9731956873) (lf 94568603549726) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 104464611000356) (lf 1515577) (lf 1515577)) (lf 140752589619408) (lf 3260741)) (node (node (lf 12550627467) (lf 8855274919476792344620) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 114362363281476) (lf 581699) (lf 581699)) (lf 108807456308923179341512744) (lf 3219847)) (node (node (lf 92919941079177) (lf 1080966172667117626) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802504266) (lf 936845484885508144) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507192074417) (lf 13423108168)))) (node (node (node (node (lf 1138823) (lf 107214598144054) (lf 1138823) (lf 1138823)) (node (lf 10994520700901422022666) (lf 8855446071655795523656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434573) (lf 7674701319752812838968) (lf 62127843434573) (lf 62127843434573)) (lf 1675403390463279188)) (node (node (lf 7379454317793767399558) (lf 6346391613663047041048) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695639569) (lf 936823494652952584) (lf 62125695639569) (lf 62125695639569)) (lf 1728663) (lf 3440927)) (node (node (lf 14295408773) (lf 837756400163045406) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 11408998442) (lf 34638710399019) (lf 34638710399019)) (lf 1925283) (lf 3359063)) (node (node (lf 1400995) (lf 123157785346106) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 8560054952304818077732) (lf 13893181639) (lf 13893181639)) (lf 16040943787) (lf 819744752580083736))) (node (node (node (lf 10000343173) (lf 109964249989192) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 14161674320) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843385361) (lf 1062963868517138492) (lf 62127843385361) (lf 62127843385361)) (lf 13872496542763149099064)) (node (node (lf 1417349) (lf 109961363914776) (lf 1417349) (lf 1417349)) (node (lf 11289920815357025861650) (lf 114358739402766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 15101272277) (lf 3244331)) (node (node (lf 31337759285257) (lf 11275272232) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 129754184122416) (lf 35738356211743) (lf 35738356211743)) (lf 16443580645) (lf 3211625)) (node (node (lf 12282306727) (lf 13825065036) (lf 12282306727) (lf 12282306727)) (node (lf 110514274869385) (lf 8781695104366632828964) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347) (lf 89620801486878))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (node (lf 11879669903) (lf 129756532932668) (lf 11879669903) (lf 11879669903)) (lf 1080987069898670224) (lf 2105585)) (node (node (lf 13892706443) (lf 900803496411463704) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 91269397528596) (lf 101717107957927) (lf 101717107957927)) (lf 6510321749) (lf 3244349)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 130854232637496) (lf 35738356260913) (lf 35738356260913)) (lf 16577798375) (lf 3195253)) (node (node (lf 31339370061861) (lf 8264979114614571089974) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 7674728333653995716650) (lf 5302231115) (lf 5302231115)) (lf 62129722695729) (lf 13087637548))) (node (node (node (lf 79791760605869320014209028) (lf 131951059927056) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040386703) (lf 17180983304) (lf 16040386703) (lf 16040386703)) (lf 972894631594852500) (lf 3293449)) (node (node (lf 14026940553) (lf 7600833264370896437278) (lf 14026940553) (lf 14026940553)) (node (lf 31339772715033) (lf 129753378816036) (lf 31339772715033) (lf 31339772715033)) (lf 876645) (lf 3408201)) (node (node (lf 10551960965571011592206) (lf 954857687056285740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 129756331606096) (lf 1613893) (lf 1613893)) (lf 128108474212521) (lf 734173610343907344)) (node (node (lf 128105521160359) (lf 8265096210403906191418) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197523471) (lf 1098975073886765104) (lf 61028197523471) (lf 61028197523471)) (lf 132507057856721) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 107214598504502) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 123153356161100) (lf 12550774955) (lf 12550774955)) (node (lf 44535523123217) (lf 9002947957855609290808) (lf 44535523123217) (lf 44535523123217)) (lf 2023543)) (node (node (lf 1171595) (lf 92369177608216) (lf 1171595) (lf 1171595)) (node (lf 11216124835161333661712) (lf 7674728314962298044424) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1108004269683425430) (lf 3178789)) (node (node (lf 3691192343) (lf 1080950779504328734) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 127554758180906) (lf 34638576115755) (lf 34638576115755)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 12885524544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 7674674287159932289060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129722466349) (lf 1080971123154092056))) (node (node (node (lf 1351813) (lf 131954482479180) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 2097363) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595529) (lf 8560226103384309628990) (lf 132505178595529) (lf 132505178595529)) (lf 2097396)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376620322978) (lf 738668408241160206) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15101272217) (lf 3211569)) (node (node (lf 10330573028832560988168) (lf 8264979106917989695528) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581247) (lf 101167015591986) (lf 1581247) (lf 1581247)) (lf 15906676933) (lf 3244397)) (node (node (lf 15503515783) (lf 983116) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 1062940778772791334) (lf 114912455598217) (lf 114912455598217)) (lf 16175194319) (lf 1080971123556745246))) (node (node (node (lf 11208417415) (lf 7379454313390888255504) (lf 11208417415) (lf 11208417415)) (node (lf 16040468647) (lf 1152999579059339272) (lf 16040468647) (lf 16040468647)) (lf 1745107) (lf 17248952545)) (node (node (lf 1187857) (lf 8265096191712208519192) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 17181081620) (lf 135802102669479) (lf 135802102669479)) (lf 778319) (lf 3408193)) (node (node (lf 3959644179) (lf 11543347244) (lf 3959644179) (lf 3959644179)) (node (lf 1441187619047702584) (lf 13959299132) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 3375481)) (node (node (lf 57728185999397) (lf 100063611813942) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 8707800044979138199594) (lf 5302214667) (lf 5302214667)) (lf 13577312605488510795824) (lf 12215148598))) (node (node (node (lf 110511187370119) (lf 837748700628860944) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071953479747289230) (lf 8560027915313891016712) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 974937) (lf 3457297)) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 96768163708966) (lf 66524816023593) (lf 66524816023593)) (lf 106994141370981130044981282) (lf 3391821)) (node (node (lf 86441664369572064459407374) (lf 105565330604086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 129757942218856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855486620552901755048) (lf 878301992559493136)) (node (node (lf 128104984289445) (lf 954868679756578880) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929432590) (lf 8560226095687728234544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 141303419314385) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 1597560) (lf 155655) (lf 155655)) (node (lf 128105521225897) (lf 954873077803089992) (lf 128105521225897) (lf 128105521225897)) (node (lf 936862535504150670) (lf 8781695110963702595632) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577896691)) (node (node (lf 92919001391241) (lf 900799098364952592) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416605737) (lf 7674611221371986198536) (lf 35737416605737) (lf 35737416605737)) (lf 103367511432038938879508502) (lf 3293461)) (node (node (lf 46730922074131) (lf 131951999451166) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532897448) (lf 127554489745446) (lf 105565532897448) (lf 105565532897448)) (lf 1876131) (lf 3457359)) (node (node (lf 855771350710796430) (lf 131953610063926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 17181818990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742795) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 107214866939962) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 14161313828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 1153052358839484472) (lf 62127843418185) (lf 62127843418185)) (lf 2023607)) (node (node (lf 13624500363) (lf 774702703892070424) (lf 13624500363) (lf 13624500363)) (node (lf 11879653521) (lf 1153049057083326472) (lf 11879653521) (lf 11879653521)) (lf 5973385241) (lf 3326245)) (node (node (lf 12282175639) (lf 105564391079976) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 97868346441776) (lf 855786745484361882) (lf 855786745484361882)) (lf 7852630117) (lf 3440993)) (node (node (lf 1026915284316102818) (lf 12885884992) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874309) (lf 1071946878650122276) (lf 57729796874309) (lf 57729796874309)) (lf 15906726061) (lf 10940039198))) (node (node (node (lf 1105927) (lf 1080987068958376032) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 1062965521542905892) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353737) (lf 8781695128555888640080) (lf 132506252353737) (lf 132506252353737)) (lf 17249001663)) (node (node (lf 87420906365063) (lf 7379517368183718068248) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930791) (lf 8707628892800135020558) (lf 34638441930791) (lf 34638441930791)) (lf 761883) (lf 3309875)) (node (node (lf 119309428007049) (lf 8855301938875533361192) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 129754318340146) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 3285391)) (node (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 8707655929791062081578) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946281) (lf 900827139132686376))) (node (node (node (lf 13745036271621) (lf 102264245534736) (lf 13745036271621) (lf 13745036271621)) (node (lf 11476983951) (lf 97865662087176) (lf 11476983951) (lf 11476983951)) (lf 64327135043605) (lf 3318163)) (node (node (lf 1225023082331250702) (lf 7084306415907579953182) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076626847213796245654) (lf 97867541135396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348696) (lf 3547567)) (node (node (lf 10671579275) (lf 819749695282135084) (lf 10671579275) (lf 10671579275)) (node (lf 140750441873584) (lf 2097212) (lf 140750441873584) (lf 140750441873584)) (lf 66528037642281) (lf 3506553)) (node (node (lf 57728185999369) (lf 8265042167208377647162) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 8707691961886615994416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192107217) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 878307492667850806) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 8855365006862502707272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712209) (lf 936849882932019256) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 6198790635083801870468) (lf 8265069165716397735952) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695672337) (lf 7231916385199915925512) (lf 62125695672337) (lf 62125695672337)) (lf 1777815) (lf 3490073)) (node (node (lf 14295408787) (lf 819742001653530654) (lf 14295408787) (lf 14295408787)) (node (lf 105565532782744) (lf 96768432144426) (lf 105565532782744) (lf 105565532782744)) (lf 1892515) (lf 3375445)) (node (node (lf 417827) (lf 12482871354) (lf 417827) (lf 417827)) (node (lf 6912860231) (lf 765702100633337892) (lf 6912860231) (lf 6912860231)) (lf 15906726091) (lf 878296495538143256))) (node (node (node (lf 4630683653) (lf 1008916278633300040) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 14161428530) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418129) (lf 1044942872669356092) (lf 62127843418129) (lf 62127843418129)) (lf 13872496543863466164280)) (node (node (lf 1187973) (lf 100065759117336) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 97866064740366) (lf 1466419) (lf 1466419)) (lf 8120901705) (lf 3326247)) (node (node (lf 12282224791) (lf 116559507521576) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 107763951239216) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3539297)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 8560226089090658467876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1080994218402152620) (lf 878304192522305566))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907620) (lf 1062965522348212272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670280) (lf 8781713156148537688168) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17181819070)) (node (node (lf 113810124972175) (lf 8855274908481676066840) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104703966975552176150) (lf 1062927584633257998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728667) (lf 3506487)) (node (node (lf 7969822186296669536392) (lf 8265069178910537269288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564831) (lf 114361557975096) (lf 1564831) (lf 1564831)) (lf 7449927719) (lf 3457393)) (node (node (lf 57727649128487) (lf 16107110512) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 936842186350624810) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856913457) (lf 11543085091))) (node (node (node (lf 40134926082057) (lf 113259361976336) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419471) (lf 127552476479496) (lf 16040419471) (lf 16040419471)) (lf 134704738771141) (lf 3547567)) (node (node (lf 11879456911) (lf 6715389548831227346974) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558569) (lf 107763145932836) (lf 35737953558569) (lf 35737953558569)) (lf 15101264080) (lf 3293509)) (node (node (lf 1269909) (lf 1080958476085723180) (lf 1269909) (lf 1269909)) (node (lf 1614019) (lf 129755526299716) (lf 1614019) (lf 1614019)) (lf 108807751456828358694338600) (lf 3416479)) (node (node (lf 101716705222823) (lf 102262635069498) (lf 101716705222823) (lf 101716705222823)) (node (lf 12249124504285802504260) (lf 1044931877553012784) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 141303419363537) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 954870335600754742) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383522) (lf 1008919572671742028) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523155985) (lf 1153025970560024632) (lf 44535523155985) (lf 44535523155985)) (lf 16443662549)) (node (node (lf 7379454317793767399556) (lf 86871619387416) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62126769446929) (lf 1044909887320457224) (lf 62126769446929) (lf 62126769446929)) (lf 2023623) (lf 3473695)) (node (node (lf 954846693886673028) (lf 8265006123018195828766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 104465013653546) (lf 33539064487979) (lf 33539064487979)) (lf 1990851) (lf 3424599)) (node (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 8707628904894762926116) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 878301993096364056))) (node (node (node (lf 11074084997) (lf 116559171977292) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 15570985064) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 1071971067906097212) (lf 62128917192721) (lf 62128917192721)) (lf 8255266875)) (node (node (lf 94567664795780) (lf 10201169944) (lf 94567664795780) (lf 94567664795780)) (node (lf 102816619585683) (lf 127552879132686) (lf 102816619585683) (lf 102816619585683)) (lf 14564368585) (lf 3309867)) (node (node (lf 10330428896601853558792) (lf 7084369471799921393704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 130853695766576) (lf 34638576148511) (lf 34638576148511)) (lf 15638241477) (lf 3309929)) (node (node (lf 11342766215) (lf 14227767372) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614601) (lf 8781713118765142343716) (lf 114912455614601) (lf 114912455614601)) (lf 16175194343) (lf 107212987531294))) (node (node (node (lf 11208302727) (lf 8264852992934283558928) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 950373883335802942) (lf 16040468651) (lf 16040468651)) (lf 8855446076609906933904) (lf 2105569)) (node (node (lf 10671480967) (lf 83570937397272) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957911) (lf 93468420816916) (lf 101717107957911) (lf 101717107957911)) (lf 6510321741) (lf 3277117)) (node (node (lf 2080595987) (lf 102266124582956) (lf 2080595987) (lf 2080595987)) (node (lf 35738356228145) (lf 17181376568) (lf 35738356228145) (lf 35738356228145)) (lf 15638257863) (lf 3277173)) (node (node (lf 26940786647049) (lf 837769594302578742) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181279307) (lf 8560172049193664806954) (lf 7181279307) (lf 7181279307)) (lf 62129722499121) (lf 900827139401121836))) (node (node (node (lf 84122371432583) (lf 9664659472) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583311) (lf 6272631650169745866760) (lf 16040583311) (lf 16040583311)) (lf 1098997070630109332) (lf 3326217)) (node (node (lf 14027202705) (lf 8855211861385427648542) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 130852890460196) (lf 66524279136297) (lf 66524279136297)) (lf 942181) (lf 3424585)) (node (node (lf 10551960982613777399830) (lf 8855446056262632734764) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 130855843250256) (lf 46734412161093) (lf 46734412161093)) (lf 132506789159081) (lf 878288798419763216)) (node (node (lf 128104447402121) (lf 8855446063959214129210) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 7674701315354766327856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057856689) (lf 14228414548)))) (node (node (node (node (lf 1597579) (lf 900822190994817082) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8265096221399022469198) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 1153035866164822072) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447)) (node (node (lf 1269899) (lf 7084306412609045069848) (lf 1269899) (lf 1269899)) (node (lf 11879686313) (lf 8707745983091911983112) (lf 11879686313) (lf 11879686313)) (lf 1777753) (lf 3195173)) (node (node (lf 3691241495) (lf 86869472280606) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454634) (lf 129753781469226) (lf 104466155454634) (lf 104466155454634)) (lf 7315726437) (lf 3391835)) (node (node (lf 10773348921001831055364) (lf 113262583201856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 882795691481989156) (lf 1646665) (lf 1646665)) (lf 13429734148749317144620) (lf 89620399194136))) (node (node (node (lf 1613957) (lf 1008919579315667022) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 2097247) (lf 11879686315) (lf 11879686315)) (node (lf 114912858284177) (lf 8560226106682844512324) (lf 114912858284177) (lf 114912858284177)) (lf 2097388)) (node (node (lf 43432789794827) (lf 131951596797976) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089971177395601554) (lf 8560027918612425900046) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564270233) (lf 3309873)) (node (node (lf 10330573028832560971784) (lf 864783492532666408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 11945869362) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 3260781)) (node (node (lf 8486322021408760414342) (lf 116562057658446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 1071947978161750054) (lf 128106595131529) (lf 128106595131529)) (lf 1958123) (lf 107212987891742))) (node (node (node (lf 13356032135) (lf 94567664025616) (lf 13356032135) (lf 13356032135)) (node (lf 12819243151) (lf 90169080578056) (lf 12819243151) (lf 12819243151)) (lf 1728707) (lf 17248821441)) (node (node (lf 26939175854089) (lf 8855392002071987912728) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 792714902304587796) (lf 100617327796375) (lf 100617327796375)) (lf 778271) (lf 3440961)) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 15570108476) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577781927) (lf 3408249)) (node (node (lf 57727112224777) (lf 8265096208204882935862) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 8707908131370195288106) (lf 13893197963) (lf 13893197963)) (lf 13577312605488242360368) (lf 13087719478))) (node (node (node (lf 110512261111943) (lf 900799095412162576) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731369614) (lf 8707601867903835865096) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 729111) (lf 3490065)) (node (node (lf 12013707411) (lf 105563719991326) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 101166210285606) (lf 66524816023577) (lf 66524816023577)) (lf 1892581) (lf 3490125)) (node (node (lf 87421510402190) (lf 109963377180726) (lf 87421510402190) (lf 87421510402190)) (node (lf 125908377215173) (lf 130857453863016) (lf 125908377215173) (lf 125908377215173)) (lf 1049465172316979368) (lf 900827137522073616)) (node (node (lf 101716168319113) (lf 1008911876090331200) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967755) (lf 8707800048277673082928) (lf 131405666967755) (lf 131405666967755)) (lf 141303419117745) (lf 16107462768))))))
set_option maxRecDepth 524288 in
private def p19623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9467981210295362601c808e9b0f057c0978349030d36161ca843f079d360e1ea83e689c712b426d813d1a2e138a6c0c4ad18b21a46348872e9aff142c2bd437f88ba18641bf4ce98c4a33a22dac6190c2e16d26bec171022a043c6bc4d7b8b4a34d26bcc0a9004935de1ca849c8dff1cb437f46f58dea1bf2388c711075d139e26d84e680df12cc180806f0ad604f434786329aeb137c08d81768e9f1b7c37087630ea21d843a786330bbe35ce30e85b10c9535c608284768d2711fc34946f78ec61bda67ec65519f91d6e1a78d508d8b1d6c3624d6f99ce18ca2dcc5b90c96125c0688d009adb0bdc6b5c61f0c6535a62cd863e99bf0d3466f446b88b611aa6b3c4bd09e1350626f8d408d27137c1b086db0dbe1dc43b186930ec205dc6b2c4850c65358e2c68d349ac317843b087630e99357e34987710eba18ca6aec11b0275356e0e18b289ab30d146a84d578296049c18347018932052a373c6f90d191a063738680827f1dc43804137827e11fc09b4d318cba34c26aac6c90db5354e34586de9aa319546a7c5bb0c9d11ce3a8874e86ff0dfc2394d4d887a31da672c33302360d746728cee98f3170c63c4d4b9a7618c2172c275061e0ba2171c2e309360b926a4c6271a89351e0898127097205326a2c6590c99350e1a18cde9a8305dc69fcce506c134f60448c809a7731f43af4ca188ba328269cc033016d1b263b886c89a6f16fc69a47158ee21c542434d358c42189428e4d3399f20d82698c4471a5f12ec2764d2d868a0c82372c6e70dc934ae1838b568e0f1d44383444d889a13ca694c65f09e131961a38c649a4f195c2784d25895e348e2b286329a4310cc0358a6c9a3f027c012407780ee02a46794d1d825e0d2462b4d1b81a60092680c44508151cae36d86e30ee21cb4349872b1a0205da34dc6e70d351b363b186cc9a3304ec68bc7270d171d8c3454d15855e0c82689c6db0dc61dc439686930e5605dc26384e6867f0cfc62b416782ce1a4a688c3470ca511de22e84769a1f047c6774d0d969a0d645964d0b825e315a684c45d08e5341e396872a9a0b054c09d4097823633ba04ac0950016025a681c34f0c99340623f84e699ff16fc2e0851c99fb16ec32545b58b6a16dc28e41678ee21c8a063c12d018d030e0b380c302fd33ee62c835d19f31cac39686e299ef04140b84cf5822605c2679c111021a0092678c395079d33be26f833302b605da388c7110deb1dbc37a4ced88b612842368c7f98fe3162675c3450c9933a62a9864a8d331cb434c4ce78e561cb43b34ce58d261dc436d419d80620672671c4b708e9338617f84b3027915862b0855f0939337e313864c80bf064c2b0805e8d1f1d9c396868e99bb1b0434e4cdb8a6615ea663c5350af5330e29985ae833f06240cf4cbd8b22028466146a1997a1a82305c1970c160b8466381be99b3162c66c46d78e8e1b5a66cc09b0431335e159869c99ab065c30482be8ddf1c843774cd38d521a720d0c189034133462aa851c999f0a7c2d74ccd847e089a665c399004933261b5846706f9066e0c4819a802f065c00b82be998f005c1614cc586660cc447d4cc3848e089a660c4b70939321e0c485250341017e02f81be82db010c643416b82da05ac01246c38a721b0a65fc3590531198633080088cc7198c0044cbd8eb61b5265dc2290d851d563aa876d0e691b063b586c08d2304f4337c66f0d211d6630a810b0cce1d620d5c1910a7206aa65cc53f196f06440d5438986de0e223abc7470ead32d62a181a78322069a659c5430e87064401e81aa8cd719ac3a146a98ed61aa2356c191008a15140d546658cca1ab2658c589042d32be2c784d2995b1aa43b586ba99571aac359c76d0d6532a612481a5832200f40d242b181f60ac2653c1650641329615986d0835b06440d646c383221b0a651c1910a861b0e01e81ac8d0f0dbc02285450709199e33386868d63064429c81a685671dac35840478d561db43614007831e001c02382b3058a06fa650c4b708ed1bae3ad86ea993f07e464ec1910349326e0c880450a8a06a239ec73d19331d6c3504c978b2e029c1134c95896a13ba33dc67b191f1dc43494c8d8a7a18ea440c881191e323421384111121220664a8c8d110a10544404c95992a282c20b8a0e992b10bc2118a0499270bdc18088c49923065c0b081650581323e21a8429083a2862646c889111a106c43f4c8b809615340d94c89814e134a610c3610ec21d8c36f46f98ea21be22fec4bb089213ba063c0c717cd160e2fe85818b0613fc2c04be782be05fa5f2cbe50bb2175c6104be597ca174c5f343d182ce00921e5c3d109160f2a643c36f08e215041c44c85832215140d64c838b26134a0b1c16102c60092640c4bf02a131fe3928c7d8ede1c42384c3df081919b6336870898f708741914c79887631de1ca840a98eb189c3298c7384de0c8a0a9c6930ee21a220a4c153091e0522638c5890b3d31be2a4858b0b6531b629a857898d7142427f8c69816616ba633c5a70b5a1472632c1690301318e04683cc98c3201c402851c98bf12cc17c863098ab0cd462a4c5d8226316e0a5814d010e0c1a62cc4db094213542734c5782be06024c4c8c1134e0bc44c44c55823e05da629c4db086e12b427544e3895a138a04fc09f0146134a628c0ff057d2ede2948531176d) (ReplayFast.packedGroup 6 0x5fa72dc4ad086601ac2758d171b410026004837c89fb13f42b64e59832606441064083810600f410647638c7e1d8c31e4e5782aa05c2642c4ab086232146914e558316063c1674d159a2a0b32729c1051b1d1b9e259856500d604f437383b29ca312cc09d4d1b8252346a701c4b31c05089611283e29c9f0dd41d94d1b98ae057c0c18115025a346a726c3df0049392e05989609c93163c1f14e47896e0f3a722c03b007e11d23b1cd7b0ec5390e299820c9c83058c6be43d1825206140c1812d07a1387e01e8e1e9a6f193469b864e9c7f12b42734e3d8a060af2353c56d0e361a9a71dcb2716560c5c5874e3982d2060a71bc48f09320f32703ce071a9138d6288861a9c47022c7114d79815e35e2094c12918ad38ce03887378cea1cda200c40108a938c62098e2f87aa0fea716c5ab0c7d38ae10e831e9b3304b46cc4e29819a060a221c44309e5389e38e86329a970ddc6a584689c4b057c0b84e238aee112c1e54dfd816606b25e9c22b047208dc5e94bf1846208cc5f84dfb854a388a303cdfd1a8a18fc3038dfa9c470cf432c836491bb12ac46e4d05823634146ba4a2580860e2246ec4a509662372236c4d908d9155e2ab85550939238647084ad1449388637e83ec8d43066c196c6a10659387e29f824d0359387608e813a9c370ddc2354e198c62339e67384e49c2f12cc38e868b0c66121409d4e158c12314210ac09b0429110622084f29c2700ec08b4e11897613c2359c6b30d79383e21b84e89c1b0cd408f874706b91bc60468303024e32021c0c381022a182a004c6f10011382e15f801b001e02da19ccdfd0cb218fc29d81650672193c1918d450b1a06542498d3506e6134a704c4d509c9381e0b38c589c0b126c0c34e0380d615946d34e01866e056c3918c8f1a9137fe2b389208aeb15c42ba851c9ac737f432c863f0a7635146b1864e9bfb196431e4dfb8a76186a6fcc5c30ca5372e05e8dcb07f537de37886a69beb14f41c24ded8c9619342d8832f1bea0ff21d8c71d0dee1bcc31983b102320bb46f64df58e161a6c0bc4df38d361da26f8c5a9070937be24b83ce9bdb018c0a84deb872a101203dc07b024a052a6f4c089029135ee2d48d7a9bcf123424d814a9bcb00fc1c14d9b871a19ca06bc4d5094210941bb8d9a8197032c01240d381a6035c0124de38ad635b26f0c16302e1377e0db80609bbb021c0a440c38246030c0638cf29bb715141c44dd996e62c140e48af09baf126c0a84dd58e0e1ca26e9c4130ce537461ba83cc9b9f0cdc6e6c15b1a91362e0928d8a9b9713240ba4dc9872a11526e3c58d0b5d36ae32a8daa9b8b00fc1c24dc3813a02da6e0c4bb09dd36fe30784689b7b189c1a686529b6f05946db4dbb8c9a192c19785b102f60fec6dcc7070d2d36de31f863d09a614ec2c785ae9b6b12143184db38ac60f326d8c4c907d136be04f80b69b5b195c6d5c627069619326d4c4b509d9369e6d0868f1ad536966d0868f18bd368e01980b7002a02426b8c60f1ae1100e641840307c535ae17c8d6a9b43047417c813c89fb13f439a4d9f80720e0a3a8c1310ea1367606880f89b3711ac63e872509c91c4626c83770e2211aa37ac3f70bb619b6336875287cf0ebc37a83e69b2f365c3294d99825200926cbc5b107f9365625684ea9b2715041c24d3b9a7611a26c8c4c907f1363e0b281709a270a9c07c4ced8636132a666c6571a8532c629b8384992706d4174462d98ea18b2645c56507651dae38e876b18ba0dd430784788ee304f43458770990b339c2754c7589020eba62ec5650c691dc639384ea8edf323c3b6c72309d51dae37b871d0aca0ebc24086328ec716d4325467387aa0fda331c027020e01c43318672806b00d401c84748ec3016424e47518256009237dc3e707ee04fc37d4749897231723a3c4db1a251cae26d872a800f064c003474589aa33b239cc03d19091cc61a08c74833b14c40ce472d832a3332390c2fd19250ac60c782b08e3f074c645418d831a32c20bcc4df02f106c60c581b089d7136c27542b5831e0ad20d9c18b036508660c68218842b063410a421b831a086a10bc18d042d0dee1b5837a86fb0dac1be43f989ba0fe2236c45b08d911a622d846889d3136c274417d89be05f20bac4df02e905ee26f817a87fb13741fe43f789ba0fda1fdc4dd07f506660c481988cd31cb4334467f8e5a19fa27ec76d09f9198e3b686628dd31db437446d38eda1b4a341c76d0d051a7e3b6869e8cfb1d4433e46f38ec61bca38ec7630ec11c5e3b787168dfb1dbc37e44cb8ee2132a36cc6d90e911c6e36c87388de31b6437846798e4219e233ac7210ce91a163a386848cc31dac33047198ed61d1227ec73109f9132e38e84ca8e2f1c7c26544878e36121a379c717090d19a638c848687271bcc1c940098cd200226a4c11f02ef137c0bb4ce3895a139626d84e48303057c091818098bf187c62f4c5589be3152226c65d0899182e22e8ce28abf157c3054cd9831a33621c3c36f070d1836230860c8207118c08141a9832206a20dfc193037d11e622e847888eb117423a43e386e60f8a1c1c36f07050e161b78384873b0dc41ce4227832a089a160c19705810b0e0cb82c2857f065c15f42bb832e0aea15ec197057931460cb8c5086770cec6a44cbd832a32f264bc195192d363605780a91b17)) (q (ReplayFast.packedGroup 6 0xb4449881af041d3bde4f3856b12791a0e214838d1dbd09ee10e827a8aa315ac26c837719250de626b84e680a3116c23684690e2a03ec1bc80510aa20424341836c9deb02cc4514da784562be210fc1b5043e0ba221ec43d1b4d315e6bd863e81fb057c62b8183013a03f2779c6f11aad37261e68dc907953bc605c840c9bdb02f46f64eef85422692776c409081a0e5422c4c8389a6320c7764c8999120c8a776c5c307c539a605484bf1a7a022424c81251b1634ec7348193032203dc1054885884a2212711c4b91c453bae12286409dd30e6469d420f896604f431980630ac6083a66ac4d71c7d31466288cd50a0614442d786409dcf345c71f4ee582263b4401a814a9dc70bfc45a4ee1851a0d826b9c6df0dc21c7423986311ae617726dbcac71b6d1a4e0ad83330d263b726dbc6571b6d3b7e1ea80bd02ea36e41fc4d619ac218ca6d2c293051a24826aac2af06c235541664769866a046c17f8da518be1d743b48c8f0dca05ec06f836099cb0ca46724edd82b60ccc6a04db7868a36dc249864c821f043c08a80249db705941a08c7a9c430d846a086dd098e132471041538666046c74e815319c11d4e25982ff0c651bfe217859d07de178437f87529db3195c3264e139c2605c25e3cb9b17e22f1a563c345158d087e14f81b50ea2087c13c4ac782ca31ea560cacf158208c45634ed7844e14040d64ed586e2117c24e4ed38b3a1772160c1970582118428b8d1e992712946494e9b99b614cc74d4ed19ac612e46c98e229b17123c6c54ecf819206e47264c5b891a126c3138c5a9d83048408141bd837a06fa739c12500c1377e06483991bbd355e25f80891aae37a2734ce29097e02240578d8d0a0e143c1c4857b1c6d0b9e0cb819305cd1c0624587009c9b0e640304e2981123b3c7604d3b879e0f2429b8388911f12e4714466d897e052c0a6808d060d01d6217842b082a223a039ce2f0cda177a000c073000201d2317c62f08fa18d2649cd3b0c691eb6093808706060542384c34b0c4e049c1818c9281ab035438447ab8f561eb40124e35824a01f40a54e299ac6388c30c8dc49c47044c23b4d0389e212346814dfd8a0238d26d3c5bd18ed32363268d37091a32321adc329051a0d6a656cd8f007632b2112cd8f068a329c07f816508ba134c11285c30ca618863138621057d08960b2832301520892656cc7b0646088c05b454586520d6a096c4d91c3503f609680fd0049020e2bb808b1c46083404185451bf9202631388089837073c65642f78c3e0bda5f2cbe5183536962598da49a4712a46914da18966369a388c4a30e2131762548c5c8483164412041bd832606f2507ca05141d35ae20f8e7297e308ac5f848e191ba2382660c4b31ad50e4e2598da086db0db41c944718a8211c22f1c5530bc5067601b8e68831306240ce440b896a11d2201c4bd1a510dfe25b837e8737102c204839b1c990e7622e8cc0814b134c052840280b301641da839c8df70f5437d4d0d9a1a0d4c1aa8b28867b057c71442a1867a0a82764c36f06e2143428284b71d913b3e28685050afe3b0c2bd4ecd896a3422765c36f06e2143428284bb08923b261e383c9011615ea763cc4517fa172c6234c618a0a145c289850d18c13b163d085650f3120fe26b883e8c0f181c4234ec388963aca760c36f06e212fc1e64ebf9c6e320275ec4bf06de0dc42bb8c629d77117c1b88eaf8c4e3aba75cc37308be3ade0b284d29ac712e46b14eb586e6117c0af84d29d670dbc1b88089097e0f22758c1fd0d613abe093849c848309042d7472d81421cb2203c2ff1ca10f7e1ef840688e311c41c34ead897a349a755c16702f13aa63b7817a802b002c00a80b69d4f00fc752c53d07113a8e0cb819506491c7e0c5871e99a7334c0cf4cdd99ba0ad2750c58b042d3a7e30282b49d3b056c6ba4e9383ee3a4a74dc5090b5d3a26110821f037a3a240df4e998aba06fa74bc3c3012506f628681bd00493a562ac81be9d271564748c057037d3a3e2c482189d1b19ac2cf4c6f8b0a1682359c3f318dd0a76359829c8533173c14c4e8b99a639f2676c31919d93a2600c851c9d0f012c73c4e8581360862741c58b04313a062e78e7f8a9215b273ec04f1cf139ee33281b29cf3153c0d94e77809e15340d94e098942382273ac56d0e361aba165ccd704310b261658485059132b6027854d053632b40d94839817a10843b78178906f20e441b8024941f283c5058419143128162158a049ce7105420d8a08940b107c2188a04941f104c2128a0e9ce312a42754e6f822612e423a84770a8202bc05483850112362c0a54e6d807214dc1df83849837306c5f185d5183109162c8853f048a16ba735cb85166e17545bf4d63822611d26a2c4730e5120fe255842b1c312026404880b1a69178e2f18cda8c0f21242b2883086cb0d943038833085620aa303c431084a20f21b2c8471062106c41f43638d021cba17bc2f71add0a8632c86071cd63514246833b06c6358c3e882a106c90d8e1b7847502260c2c1b14e6b9a8a1964327863f091a181c646858d045216ec2d7430b9bf60c2a646c619191a3422673cce70c6535be25585671ade139a734c1fb1939399e29f81a69ccb12d42784e6387f6398626284e4867f123c19f4e5f89ae13926bec4d708561392063c15f018e35f272ec0b90232) (ReplayFast.packedGroup 6 0x26bc1bb846b18fa1d7c387845b02220e0c22184df010e1c244c2861f05e6047c3198d250e2a272c1d286551541196e4a9855114291516221820f0cb60a84107888f1dfe363c0598443135e316c4b08995138e0ddc38285db126215ac14385450dbe1c7437b863309020ebc3a7c4270822272c4e086550b711c164c28cfd0c3e272c2b2842718e91c0e2258655079628940b685a90c751bee25f80891c6a1fe43fd8d8c8a8b0ccc2a243f789b226bc498837707ed1a0e1ca843f1a75196e17682fd1bba24c22edc3031bb9110e15089a287ef15ac649420f8542083c25a83f70bb6110c45d87030df622ec6d688bf052e31a476e80b9017a047c4648c79118d110e2ed84b50886196c37d8683085212bc1cf865701ba36b438285650e9e0d8419783350c9e230c0b285948e0b233431e861f066a183c5284683852e1c1232dc4b50bb6196c221c6fb117222fc199815b0d06350408f84428d0711040ad828b1b5a22bc08f86831c4e22a245dcd31116922e614b85650d251c166db88ce8e0736dc45846fb85e6110e6d688ae87ef0a8410784b50886213c25a85fd089a195c6938e6509e6123424f840f0c9616c445a86fb0aca22e41ea838d07ee1c1437b88bb075d1bee46c88df07aa0e3426c837707ee1bec381859b18fa36fc31d4cb1851a3b4a644c1b50419110e25a8443109d22ee1bb88ba8887195c2214c758b3a0a346b04c6982b60ccc69f81788e27093c2cd83ec8d1f05ec6dc868e8c5b11a43898c7d0df21d7c3164c218c3e0cd4528cc210c61293634080e69103322419188098b2e0f8a32dc65b11610f9e1c683e68d1f105c1fc45db916612d634784b50cae18f431f853b02ca3a8c75c8ccd05fe0c2452885da8b2b0c8c2ca85c30446095c229888107c6134c5268a5706aa294a32dc65b068a353a3b4c37119951b9e17c897c8d1f12d434782f9199a25f2347c4b502ca3a8c6668eb90cae0c2431e863f14a214ec2edc4d30b1e34d467544b5896a176c373868f0bfa12ec32b84ed0c7a18fc207860f0a76219c2cd865705fe12cc14b87691ae60d841978ed90c9e1634404468f8dce195c31e863f0c1e14ec634886705fe046c34787691b5a2742634c5c509e212343258ac98b1a31a2373c9970fc61f8445e45db896a0bfc08d8edd0bb60a5c37385fd0cae36b431e87ed90ca183c65846e782360bfc76e829719de1a543458e51020a1bdc38e8ce50dce21ac2b28dad19822192373c2ff096602cc0578f1712b6257c2b284271a4a0ddc63a45db8bb634c432b863d1b5a183c65889868bb712d417f815319ca176c373806b13621fb43f788bc8dcf217c71388748bb711340598962896b262c25a82f91b5a25f225ac65702b6046c25985db096a35a4434842f0dce12ec276843b133e0f5405e8edf02ea36ec24086950d2e189c38e8707061218cc7178ac90ac616c4783825f0c9d1b9e217811b13361b9c4d04d69934a34c4434815b023635a4341899a896b176c32b8da9096a35a46b8843b133d35c632b8da9081e046c4348eeb133535a64d28441133d12d632b8da9081e12d42ed815b1ae221a22edc657096617f4226844309e213cc246840f0c9616c44d28d69133e0f542ed856513353c9e1ea85da8dcf0ddc3734d71823612cc05e8edf02ea120434a871d0d1618c46b88e509e4b0bfc08d861f066a3384791c6df06c13c86313834b0ca5297605e8a5c9e3f10bc780c59d07d919ee33d80e68883196c220421f9316056c3f3811b1aea05d419780b9043d3bae373868f06ea183c766468f896601ac2b2813d0d1e18ba328c62706961942716c61f05e618c22bcc5330af1355614985670d25338617f871d0d161b346608c5f080e338416682d10c0a03ec6aa460d866618326aac2b5008e1c7a62bc0a9015e1d42064c0c9036e0a9c65e827c917b195462b8cfc841f22f47168f010542083c0b2811b1346261430f83351ab22b1c1a289cb12c20c841468d549c5b083c0b282a113460d0c31386530dea0c8c4e585951db6170c12b822312c20f8c1468a2d09a51bd632a8d42841f265445e86f51e020a84184811b134626141998ce50c3e25846e78edd1c4e1a5414289cb0e3a1a2c3668293041d35ee67e86551af618ea37ac9950dea0a840ad89a3117a0bfc259811b19ca05dc0a98d4112c21a5434b862700c60a1438e87071c4e272c1498931069606d432985b10b8627041ea841507ee38bc24080b90c6618c413c85630c1e3bac1064e278caa38b26edc63f0c7a185c633474d81160f3a37ac2a113460ccc4ca45db8bb61bd43a684811c4d183619a89d48a1b15840df43e18a0a14342bc4367803e134c30683e10ae90a9615283668dff0a3c37f4045808a376a78ec09514e90d9e32f83668a131404284857a9e37010465b45e18b3a1782781c3c30b01367621f8d9c8c5318a43118c6688f311e46508f031b893c6628385150b5d3c5e25a84771b26102a6f9c3bd006a0e121f7c591044d0fae1f584c507dd32c662f8df31b9d0eee1dd8cb09e2b05941914f1382de134a788c39900fe0f32787c0bd07f13c36029808e9e17150c12481a69e033c0445e4f0983720ba2783cbe9184e173c6114f05836a09e2781c53b0a7a11e2780c2f913093bfe25284af14213bf603180f89df7104c72f40cb814202da062c0c501953be62a18cb6841f))) (q (q (ReplayFast.packedGroup 6 0x15dc3a648c7806a2672461c8c3086210644f948c393ca107c4f448bb886226ea45cc0b312b121062578de28eab0cd408f8d408cf718543aa856c856b19ec0bc4047856a011c0d9482f8e1224821fbc11b07ed208e0ba813d01723bf2410c4310ed520660828e1689ef0ad427b81a08ecf0a2c1af476582f60d8405c828501f11d7e29881a08ebb10446cd474f99fe3c823a5c1b50c4e0d2c174471185fe341237fc86b0166256a369c70912511b3e4958709116d1a6630f811f059a1b3c68386990da51be6716875d0ece323c68386d398aa131c27346cb89563862347c47f1b6919a62e18f208cb702cc4ab463581662552306c61f05e60cd408f82d10c660d8460d817a8b2b0e2c6e845519bca2dc2036c42700d91516179898288870bcc17f88ae87ef187c19a8ce086db0bf41488360855f0c1c69e420f89560bcc70641af854226820bec333066a25ea06acd631da2044c01c8148813f05946564035806a3ab4107406d89b20ddc2b2854480a3027c1f14035841e110c01a860f1c46014403682fd05e6254438489de80db083c01a860f1c4603540288a1102fa110c03689f51172288c42188411af501b60be820f006a183c71180d500a22844214844300da277c19a811f158e25cc1458e2100e7166c320406d82ca03540be844301ba189c6a183430caa16543294051888601441798985041e110c461805180a200d430780d502fa110c0368985023e01cc307899511720aba039c831105e279c76e8d7b052e2852036c05101aa110c0be89af0c4e265445c88d880a3110c107805105fa0bcc464898480a313640be844300a201b419a807308520ddc0d7834512a506be19a86cb0d9e1bf434c8db11a9101ce1a2836c80db014426c80d502fa26bc1bb8ac7134625a42b286fe80a300d430786270686194c37a86410b361d2a01ac0d502fa110c1078133006a014444789c680a30cd4179861f094a13646a58050806b261410780351186110a01ac073041e049c06a806d035e1c244a888cd006906be039806d01aa05f4221820f035e0a5c3848dab0cb506be3a788c680db03540be8443041e0704148874f13ce3bdc21484af0aa201b431a86f913e901ce10784431186189c10783431192194c06a817d0886083c0d7888f00e506be0e083f681ab110c45d8711117605f4221866901aa261430781af052e0abe3fd87f91af6272a0d7c11f1dba265206ac0d502fa110c145829712c2389c4e540d5841e04cc0be8443073e22ec334860d0eca2614028811f0c3e29441b08d410e9e11ec36d81551042208c49e89f50d1e323c364808d0702044c4f8817b05a20b341ca85c301aa02e40d782af11bd014608f861f09be129426c86310eba1d7c64786c918fa05ec16882cd017a0142334c20f1032183c71188bb073e05f42218345158e261419a811f06da25cc14583611a821b7426384c91ab21bf478f8a2286db047c19a861f0622137c22d84a512a61b3c36486990cd21b6c3ae817b06c20d7431980bd01760a2c195854b0da60db246fce731d82009240cc819117605f42218ac71272237c08f83350c3e0d141b086db0d920b341578ca69273037449c4819888605f4563881911bf0a2c14b8d5912ed206625288bb088630844c24765917605f4221820f0522237c30683610db6323c3b2860f1c4620644fa8dcf13bd2066307860d06c21b7c38e86db191e129440c8dcf1ada208441185671af627da40cc81b103227543498d7b0ace27823b2c2910c1a0d8436f871d0db6323c3a787650c5e27542b3811f13ee05ec05c80bd1a9a27c24d1cd5913c1254e0b289850c3e047c68a48df82fa110c45d82a1068a2b1c0e08985060e0cd446f493993be11741c08dae91bf0a440e080dd182e2f8432a82ac9177083c22188c3041e23240be844311760a4431389950d26159c46cccfd13951d3e3a7847f1db9233618189308e9f0ccc3a748c78e1224f245dc627041e049c25f844302ca0d0c46188bb08ba35dc44048c385fa23223a5c5b102fa110c26c89cb085e0a5c2ee874b158e170c37e896113820f5478f48bb8686189c329820f088605f446380730e122542039c5b1052222ec2dd85c31446287c2b380bd00e51d96148836111861b7c23f847b0ec9231e1a186270ca6083c25288c711931c2449848c78b6205f445d85bb158e170c4e589611382159c2ce8f2691870a441b08a510dbe121424087658e3a1a3c31785670ec9220644084d29177105c21787658b76170c5104035822600d23a7cedd090a2942347c0bd07aa1a3a388c2f313091c3e17e82f312711c0e12180ca8df708a46d7403589723b4401a814e8df31d946b186f91c9d1a0e31383430ca505f60be88728c5b0a4c2b382fd0d251516257862c82fb083c1508545097e02240be8e290ff21a0c1838d3d024a3632341c20f0a8a05f404484bf0ff238a41fac1270e1d0d6e0898d5682fb083c2a28089097e110c37887f9130a187c1798335023e1c144e3845b094a1bec08681110d06270438189cb02fa26540b280b318a234b20bece4b02b6105426f835b051a1b6c3708c8f0e2a11cc0be83f51da51c0e2bb87028e1f3b3c6c647059ac60dbc73745458886083c2a2810502263bfc4d789c706ee13642358c7d0ebe1c1449882fd0ad618cc240874f0e211c1610785450226271c26c8eff020a) (ReplayFast.packedGroup 6 0xbcc17f88bf116222bc1578035116d0abe21883211ce10aae02c82a7055600d4157830916ae195c4dc42af855600d46d689b88557000415582af117e321430f88ae855f0abc1cf834b1e422cb42d885c30666233c461856503d639c2157c35b064e12bc0ad88bf0aca10c4157435b86660c9e467828d0b750aae00084af05560c24594832705d204140b881551aea323c39184eb19aa22ea193c35516950aae08d84e1073e3c842d885c301660aac76e88c3089e2cc2155c2ab0666339474e8963191e10c419342ab85560a344ab42ab873e230c4f9838713d904c621884ea8087016402182ab0caa2cec1ac8b6680870fd40988059010e00041cf84df0caa28ec53a8cfd091a187462d835b16e2010c2388df10c750d6e25783a907560e8473883b10e4d0c9e3918e7085d334146ae84c71dcd0b9e19586d70e7d0a6e36c86ae826319545ab80819b560c2202cc001073e0164098832701020b9c03b829a85cf0b9c18382e885cf0e7c03b408182620204000805905360e7c2c08925066624cc2b2835a810301640988001010200d449542af82ee39c2040c0811ce224cc157833312490abe39786e506c202cc6d24081886224ca02cc13100b2020414dc2f31245020614d8059864e049c22681310002195431385b90c9616c42db82af17060164176862b05ce2e24040892d125624c41c3c38d1ce21c8c09f8dd2810319541cf83ad074e29d45b8808106de15042da838680b3049c5ab805916f6179c31f4059947a0eb41d38a7516e2051c02c849c855f0e7c15741778e461c9c647871d1aca05da1fac44d0e9d0bde0208c9c855f19542d44131864e0bf4000856b073e0bdc157858116a20c1c03bcead00ee04c217bc2fd000215ac1cf85df0b022d4418383f505fa00042b5839f0bbe16045a88307069600042b5839f05fa177c2c08327132e2d4418386271d5a194c2d8899508620bdc7384635865e37e22efc655170616a6674857f0b5214d431d45bb81662292193c2c1061e00045ab8655064d0fd6199835b86962daa174c39f0b020ba2193c39f0b020b0418782e996a215942b5893285830bf417f889c82cf335419981671d39000649e8000855f1bd414dc6551a55020e08f833502f500063a78083000201dc14d82a99b1e044c08884bf02ca3a8c054810d0ed234ec078844b1d7239a46798d8b1c9a0aa46ef830685530b54193407782ca3a8c6c78eb900ed0a6e041800102ca3a8c6c78eb900ee04c44d4829b05e625fa14dc4ab01ba135c27387230e4a1cbc64786fd0dca25fc08f83351c1a31543b283610dfe1324207823b07d904c60b286f50686189c191865304de095c07c85c3089d02fe2258cfd09361d3415740018e9e0a6c041800105da0bcc69e8de90232049c089854512f602fc62c400181060aa4000813106b60ccc0ad84ab01120b041538d9d05d2135462c872b0e460d7464783291b9e18d2174c983139226fc6e7841f0edd0b0618383f51a7a0ba462c40bf817e1c8a098c4bf01123bcc098834b0222043475d8627024e0b0417581931b190fd64978d5513910d6e255835b0e0a388c378860f0df21f72154c08300020aa217bc9510e510aa61548993132e135462c872f0dca0bdc378817d06c20a3432d42f78fc61f8425f8089124a0bdc1fa897a85531f84382429b81060a6c17982fd0da625fa14dc083000226344d784ab13623554369897f0df2373c3078c8f1c461c8c62c89ac83d735142ef4001826603742e282a91b56354432a85bb19fa2d5c59d8b8718b60c1c0a181c114ea000433886750d521afc743829b161a09940f58da71649254623988a891a300d44684083810624f62fe84e1006a26a249cc34511a7349c2468ed8916b17445a7408381061d3e01a89b88107020c349c345044b363c0b2822486a70d4c1ab8b2a86431d2c174c723023202fe6478cee810722d405f88d30666020c17682f305fa22bc44e834b0e9d020e04184ab127202e417484eb081e0c84187808b1a250c861998b57169a192445f8b550ba2173434942e981060ccc0ad84ab0e461c9c3978c8f027e1c743728cef18aa0d841ae811909061214457832905d218cc187808b064124e6199815b02f2323c36d835d06523bd2041c0831b560bcc45748d3817e22c2454c5670526177a3a7c2a707ef34345ac42e98c4e0d2c7908b5905d209746864321850a367405988ab1152229c2e78dd2826304c476740bf916a12ac17f832107ed013620f84d50956046c393868b027a3574391813f1ba638bc240804d017e35bc33143219b1e05940828d5d0d161c9c71f84c71a0a0cbc112c32101fe089470943f785fe046c1fb8ce519de323c39180b319aa25721fbc2ff01060fdc66a898e8c9b185c3a743f78e4e1ca4239899707ee02cc4bd8f210b86264420f898f12ae234c4bd40838caa2d5c184830f0c4e0aac04182d90c99234e790828d0b623b4a411c4ab10460a14153842b169e0c3479085b11da637fc2ef48b5935e22d477188d31272363c0828d5d0d161c9c66a8c59044a281a49cc939191e1c8c66a89a89273046c677898c9047046c41148d3895612cc469492980c604140a448df85da18ca193c6270686194c1758269064d23660938ee487cf15941ea83e6919b09fc464c05b037d21064cd8927108225f234dc70b0d3605d23a6c497091a)) (q (ReplayFast.packedGroup 6 0x15e60578e40829312a421980bd0291151605e84210a8a13ac26384c508f605e46dc8f0e8aef02f434d83fa8ad7170c26f41ad817a10842a284e9065e1c8c3298c8f027e16c40d64149871a05222a5c42108e1151621084e908e21c8a26fc3450ca5130e68c8c528273345c09c42ef85de0d8225ec4ad05e2383223bc6890d16323c393847685eb01a417a44779c7e131c6ba42f585ea04f2238c13f191e02f40bd817909063642236c11b02f5053e046814e88d71b9c459442589aa26da1f3c3771915083e01e8702829f12fc71b814e808f083c02343b385e60cd41b043b182360bfc76e43a3886e13aa149c5050a2e186a107c2f30956047c19a874706c2083c30f8293051a0e8c27384eb098e17646af8c548747187c08f87230e4e323c364871d1b9e05ec16886330656013c2a68e7b0da9011e25586f905e60cd434c8605023e1d1c1b0861f09be011c2738c5909d6131c2618c550d2a1c7436686f30c660b441d185210a96073c33d404785e60cd41b0861f023e1c8c3938c8f0d921c746e78c5502f61834168863302ae013c143854d008d0e9625f8c628743046c203438789aa11a21b3c3290ecd0c9e145829112410c3625b83c6855315dc1e34225886601ac3b8420b8956159409884310e4e20643b541ad835a082a10fc56d06f61ba439a420b8842372a0dcc0bd1b9606b624183fc82931a5c64787070e4639841fc4125898e1392088c1751b96131c09f872319c5040e34b8c8f0e0e1c8c73140d5856e040a045c5b11e41021e0dc8e72809b0134000808701163ab44ff40bf892a049468f408b806a021e04580d509c202fc1cf84ab009a000426f899d134225f421284d708b6035c1bb811f0c3e139408287230e4e1c5438e838d1082267c0438ddd05da349431989a5074a11146f28a9c8117035427080bf009a0004255899d1342109426b80d706ee139408287270bb61c7437b89270ad60ebc04583b281ab00044ce84ab09ae138405f842509ca013400081110e4e0e7c255874901aa044c24d82ed19fa20847774111809a12e427080bf073e236205fc001070e000402680bf0112266a05fc001133a013400080bf035a082c10f899b009a12fc26b84ab0002137c777842b09ca1c8c392872718fa1c74112810512fa047c30f89a108da0c343f387eb0c1e158c1548111021a18cc15d82ed0292054424a81251b16058c1b3430d88b611ac2ca8714844b12ac26b842b09ca1c9c38e87250dfa01340008ddd0cda0bb44be861f0c66158c71b8375009a12fc255861f0c66158c6c28001016612f44ac421f8002013405f81ad04160134089804d097200046ee847705da183c777883f0c3e2034382420b8de2266a0d6c0bf00023bbc25584d70856139439484730002249c2b383b1117102fe02680011b5602fc4cd4149891a375a045c0630902237c0a44081862e2c72026c30d010200042388001116600041c383e7073e022c105840f087e06b425584eb000203741d081051b1e1c8c647899d0fca1fa44d0899f131601346e785b11e4225f2105c001044a06b617686e70fce16da045c08b095600041c0837f0d260c9c20784eb0e46323c2a282ed0dce1fac313821f035a0a9c0da820a8a8b12ac20784eb0e4e1a2c39286fd087e00046ae81050166182c4ac8375097b26744cf84d70b3a360a193c5c500023b2411282ed0dce1f9c2bc4225800226742158327169e1c8c39387290612323c3458473044a262c0ad80b310450f9e00083870b8a151425e844f0fce0f9a25ec4ab000212f42758723191e16d42558001097a13ac393868b0e3a1c8c6478d5d020a363c4cd85a90c3a34921f3c00107ce0bb437385b78fd615e21f3c4ab000212f427587270d161c8c6478b4f1aba0c2408286271b1e02cc4ac85a9097a12ac4ce89a11336267c26b859d06ee0f9a2a2c0010fce1fac2a245b58dce189c11285a9931618d474e454580020e1c25584bd09d61c9c2a282ed0af21b9a112c343044915e662b874a8a8b1a2c25e84ab1aba04143b5899a897b10c421589f88103000477788b3000219540408b571b561b9a1fac1651d450c361fa830c88e3138446343f580020c041878001124e1714000856716a202cc4ac8e9b16a616744ce43b1851217821d0cd5d0d161c9c1938c5913f90c064598301124d0d7e1198b14861b00041af83a1061a2d5c32a89a487431c8444f82f9126d0d7e000835e870f00d44ff435f9b5626921adcaf903862c32155c0290a56067a108c377107501de295819a80b333a4021c57918da18ea000c059055601dc1798001006a26e44c084bd0f590006155805900ee010c00082f302660704108835b0d9e26021adc4af02621c9463e82ed1bba044c08284d71c361c242a242118e12261a0bbc035137501de1558ead0e9e0aac02c8001095e0e7c0bb8565190a10c409884850902187c3918727191e1c7437b8cef18ba0ebc3078e2304220ddc1ad807713010d6e384897a8423084403b898284231c244e94177808626ec155805900860004257839f084a135c738872518fa05dc6c7888f020a386c4e44177884a39c4257872f0dca1c9c38e8723191e021c4cb815b066633bc6e7817706c21a3c4c38563050a183c18182111c3e1902193ccd500690c86194828d06bd0aae021869305550abe07f8c508557016400082ab05da) (q (ReplayFast.packedGroup 6 0x36ac40e83311d6a37343df41a59d6a12a477d87250dfa0f5420c84d706220dbc289801f000219547138b71044e1e940d283ec8cdf195431f44518ff61fd422884190caa2dea092c8490f7e20d421083330249197e04783c885530dbc1b884bb088e0aa232ecb590e862d0231ac15b1c0d184e10186348bd722ec463455186de358a243c12f1da911060da82ac88070d8c272433f8db21ae2152c521075624ba0ffc1ff1df1054e5318a67062e29aa0a4ce3d196d010e4b0865710c6010c0a48959067e34a202cc11d00b105266b388a680df210436f405980d612c417888190279010e4318613073e054c22680430292195c02c8b828087010c309839f12e201bc4ac865f1cca25d41bb855080df3ab432b88a68087113430984e1009a197c20184f3054a047c03788ab0aca010c5c1406f8c3e01bc6fd892082a73ab40a942a5806a259a0a9c86302a6225427085ea82a71ce4309839f096201ac0a988f911de04741c98da10c3e19bc0a4865d088228fc51d848711e9054e39c861300d60e7c32b86f314ea22740a9896b12f20a945ab8dfb040a1db44ac42a585da0bc4152895882a71ce432b861309e601ac02182a1170625642b2893902a625b2453c30b08862d5a44ec613073e05cc32e844d0e7201ac6d18a7490c721842708965006a2572430cd1d11d91ce6270873910a50cf61a7833c8e73218401a88628c27256c25d8d26830702e419781828c230bfc4b244fd8c26184427e45eb914e00d4456404399d213c4708848d0c9617ac021414991ee23e42b288f2824b02f40a4854b02491ba657081d9160d1b0e0eb8ae08c87118c22e84cf1c250bd6256811d05e9121e1c684868083230c020859b118d18ae29b8dc480830694020823504521ce45ad42dd893a0b7428645bb807e36ba2b7c2290d8507a60e9856e834b010411782351186166c4638b2b034a07040fd81fd03d229ac5af8b010adf15341d5802b0a521a6438f859d1ce906962cd88c3034a231a09ac22919390106461822915c601045898b15007a08ec64f8b0e808324b449188c315c608a4176856f193a069c02080370a722b5c5318ebf163a079c09a889c8adf230c57188cf11862b8c58a823b161e07f458e81e915f615344968b1903f6298c015892307960704294839f0b362c8c315856f0c861cd42ff86e9139e16742dd492f805e3322496c8c315c624ae11487389247230c571822912461ce458c492391862b8c491892b125a07e40fe8b1d14c60eac58988cf164618ac4d9492d91862b8c0d2c2290349248e491892b961e08ec58a4925845200dc64e492391862b8c0cec2290339237e02a8141011d236607d8e9e919f08a465148c795c62bd411a8aea917722ec461c23d06bd22ee58f823116c122e62fb8cc2916700e46fa46718ce21aa438f47e591661a2645c87e5045a1a2245cc8b3161e2b8c11b8b149167387c452c8a511662c7c1168b60916708ec1178b14914b2c3c59a823516552206233802f05b50bbe14882ee9083187c67043839da20e0a20ec38d083a0ff2074c6810dca0d8407482ed00c63202066c123019a2f9a411c0791af104de6a9813690430e7c1bb84291bca2db22c9c36309d10f8e2c983e290331a2c791467f8cfe1b8a406cd8b02a1125e24b83c885c7065c0c982e28b77148c2dd416982d20d1c19140058a9e162c00247e997aa0eac54347e5961e2cac1188ae48f5b0d3c329408d811a3202141c64505051dc608f8edc8edf269c4ce803511fd014602884d2817f048405f476d852e2cea3b5c76b17a62fc45e1476b97322e941178b8e8373108c0dc476783ea3a523b2c765176214a45d447658a6214ac62040fd807603f23acc42b09d11b9e1a7818086930d2437344fb823a0be409d43f79c0a194a1a9c3f71a1a0d4c5a544f589ea13ec66e81a08e9b1624742460587ca0ea41bd45af845216ba21cc5c907e610e216dc60501f61d6202ec48f05b601723a4c74316b20c4c18e8b1489ef1ad464c86c509ed0afe15f8cb68e870c4c18b8b168e7f162410d473d8a721d0a02ec05f037e017424e47218bee336a383c73d03411bd61df86f4833f3a2c0cf47038b9231ba37fc52f005a067a10cc525033d00160d9800504311be61788e1c8deb14dc2bf46f381ba01ac78e46e7825e03640c246d39b92116200ec01d002202da367c5411b891b362558ce68d7f1ab465b85390799183621685e106c70d8c07341dd83ba1832357c6af1812173460146af8ba2173c62442bd8c120af234dc65519bd176e0c0815f1c4a04a42ed46998a461c7c34bc37b0dd21aaa349c5310d3e067a344caeb04562c5233dc34702d2220233ac16918e63442336ca3509a5196e25584ea8c6312cc17f86308c6b00dc0d5460d95ca2ba40f18af28307057c0c141dd83ba07640ea8b5083bb2ccc0ee8b288bcf195c31e444386a2110c4c445e189ae10b427445df86a201322edcd1b1c25126624c817e824b1c8c09242bf801e002c15f850b037d16ee1d5837a8a8b08d40c6447f8666056c25581531aea0ec464780e50ed905e60ad833302f105ee1998544824b05ec0bc847f024906e609f8c8f0371040e34b81030e0e11ec1fe45b98842151623887230a8916de3b78e9c86170c2c18445b58cae340a1c3c4a1070d128e2558efe825b128c09645a9897e38d22cac1931d11) (ReplayFast.packedGroup 6 0x1066015869887ef00b43494369884e0da2112c4b104490f9e25984fa87c314b444043dd8a5218121d7c22f0e990e46296892e83ff00dc0ff438d84923ac21b6c24d1ccd029e053880886d312941f342e9895a0ba2180c4ad1ab90b06160830086cb0a5c3aa8361098e1b8c6838e0e86af149401686a703310c9e1008ef8863700fc7538e471be90c662e48c26861b104c44842ef892a134a15ace6b034b06942e585cf16f9069659a85c7166506062818d7e82f7319424d8d10824b170c3d64111869e170c06c83f680033ae40004103891a192a074c41309ae11f424084e51baa19ca000c0010fc5025e08d80bd0842040c08840018542025c0748c610fd6000409287fb006a20f414b8ead07621e6a092c1251a3a1ea2000c125012e03a46308001030205ec68e87ba82f73b2c68e8776824b025c0748c6100021fac3fa812502f6060601a883b1d961e0a0bdc803017a056c1998423052e0ad2092c31901d2200c3f5800118c203a404b817b06620bcc09886df0e3a1a2c75a836f06e21eec25d8ead0f163304092839282f73ad43dd8ecb0eed04c614b8360812f03a463080010fd61fd40098023003e0064255813103020c3404b86e709d61c8c39786e5034a05ec3de87ab0eee0aa614b82f306c1069664783331b9e152c3be4097861a12ac2758723191e069404b8dcf0f2d069625584eb0e5e1b941cf81a506ae0bfc18c833105de0d8414b82a88633004c011801f00320c6a0c0c13118c212ac3f580e900021fd406e804d0302069432d8efb083e20f20d2c39f06de1c9c38e868b0632069425b860b1a12041430784430d1e101c1ab431986d2004c011801f00320d5c18c831b9d6a1eaa18cc2ff09aa116c39786e50e4e1a2c38e87230d9212ac26e861f0662330408e83930df21c5467d83611caa0b340f2839119da0f7433141a59d6a1ee20c0c6e70f5105ee0098023003e0064197833103021eaa098c00102621fac07487f5034a0c3418c835702f61dca18ccc6109561fac3fa80e9061a13ac3918c8f012e0842186c421083e1e1a108ceb50f5106963fa8c61009a12ac07481a5083e13ac39286fd034a02cc68e841f0f6e1e941ea84d71e01069668e87bc81d336ac074413188be0dc425f8eae81d3318400087eb01d204c46988ebd1d86206c38787cd0f0a0a4437387710f7504c63fd85fd026103a663080010fd61fd407487df0b8a0e7c10881a503820aa421084130f050aa619882f30c3e12ac26e836909d61c8c393872f191e1b2438e868b0dca373c716863306ba14841ab811d07261be472a82d1059a009c2a6831b06320b6c27e845b09aa0f6c26541a584220dbc00983710032023c0d284b707920f342fa866e84230bcc30f84ab06de004c0118371003e006422582110dbe1b8c38e8d070c66316477d8563061a20da108c44b0956084477d87f284230cc4179835d0652187c1b787270e3a1a2c31985630796018c1c98e270f1d03a663080010fd61fd41b78d631d7a3b0c07481a5834a1b8c6838c590cb6108443841a5866206943e582ef10e10696179833106c202440d28eb50eed0696713832681d30dbc6b180130046007c00c88170f821df426a8421052213a439786e501d20db419987aa82630dbc0098371003212ec15484470cbd04960318db281d3057c091818102fe0cbc05c80e881230cc431a40018fd61fd40d28091000204941088849106a12a42a887a102621c8c64780971d6a1efa108c0010aa21fac0d28091000208440488eb505fb1eec01a883a84231fd409284ab083e13ac3fa81250e461c9c647871d04221e641b28119090a348c17682f305fa1e5c3a5878c86cb33bc1abceb50f15084617f809704160c82092c8331096211c25784190aa21e742758723191e025c06dceb50f7900060d28803012206941b2844f0fd6036c25183e10fea04942d8821110620004190ceb50f6508461b78565187e08441ab8d7d06ee1c9c38e8f210642205a1abc0130046007c00c88371c123c8439388150e3a0c8630f82f31a4504960928365089e128c1f087f506de004c011801f00320c842b28c3f188e19243228c3d06660cc410883570f6e20dc40a8e09090e1ca426084730e1222a43e443579afa37543ae42118422210a190c12506ca113c1f087f5106220b44158e0909aa0f543918729027e11cc6e988a9196212043e387d7053e0c845fe8c470d9a19241ab8c3c864320c44168e090e5211cc65887d711521f1c39286fd09aa0a7c1f685d5180219243228bf706660cc43d98811090e1c24260412586ca113c1f087f51892181c2b28567105a20ac3e38e0909aa0f5439287290dfa11cc0928cb10fae0a7c60185d507d9049662485130a0a171c3578ccf1899036e3fa88491096211420f8e090e5e1b9475a81250f7e1e24199832101661f6a048c7ef0fd6069404885050cae13c4732848d0c962b24149863a81233ad475680190fea007c06d8013003202441f0837308be195c2698155071a1dcc3c5879d017a3b14569438d871a0dbc258844d0666025c34a871d0dee1bcc3c4878705fe1c442b2841b020a0ebc317840b08ce21c2379c06b14b911363df87770f7a01ac2b28aa6834b004c00f81a5089a114671380b6834b06943f7400189560ccc0ad883900021dfa0d2c7fb0fe61fd42548efb0e46323c3f58451034a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f41b0885f01be0394754413b804e041e1a2809e81a7057c1a780d302d2088c083841b1a22061424a8c82820f057c08884930cf5034e32c895912aa009c17880430eb6255c198896510be16f44b140c78076034a013c02712a9020e0c5818f0591009e021865912b2031c2568c590e4e1a2c37c81051c4a23b402184ad12b23164393868b0df2041c178811d1b02009c3918c8f097a024462a80830656056402486610da1031e32c895905e2047402184ad12be1e240af8171020a04ec345872709ce135c75a87d9018d1e263c488ec8cc31f3c3e986608f13010c32c895905e20cd41748105009a25c466a8723191e395c62a465992aa259417c81330cb20c2c5ab4787809a25921a3c62d105d05ee1a3817a8f070a143c187848cbb19745fe8c050b92301a32ec65d0ba61734605465d8cba2ffa3c2cec70ba2175c62747838b9e1764625477f846a2aea339c673046e08f459a467395ca08ec57a448596520794534444f8f4e1ea40124431887e3b22214c4290862220c3398892857b0af431e4429890a113c50a8429143516a62d48cf48d23273437386908efb074457e442589ae10923b8c03510f91d3e482874d8e9e27321b4c36910ad1a463a789048b53044c1c085a880d312b4034869118a516a62d48162889b10b43a642bb96ba17645af4149857605220c0c18108991d763ae877114be07945794773839e29823b8c75d03b2075c537476d96e62c140e78b30827312b408d81391c7d1dae00080d106e11d3621b891c83d707ac27345058b86236a1b8c50506e1111621b84448cbb171c600417b82f61d340b4436786660d9a16ec1f305b9132e6f984ca88d7110c23544118cba1042227c0dd089d1cde2318736876f07941db46998a3e1a622d0ceb30b41126e26b849a85b739441c98c5905b51d8e21089fa88cf119c597476183c6072c58346518b86194233fc67f01d511ae23589888ebb299459981df15c91d361378e388e23299459783ab166515fe1cf857e8ceb1c4433a4749861a224a3a1c417085a280239cc247083110465078a1514361044510473782c2134a33acc33152a0eac616465d940a19d215dc00f057510660508d3880432c045ad841916bd00460088021022d188e2d686228c0f10b449f433f867e16ca229c45317322a340ef8bee8a2f0cfc32e405580aa1d821b8c51706e6181c1b8444f886a113a388c711185e0eb45494711874e0ea454b470d8e1a30e2387ca79153208cc54146f38de630d224bc48d092d1ace3598bbc8e1b2e8c1198bd08e0f2af41198ac48537071c14d46f3979e08cc5d046b3971608cc5dc46af9b32061a353c0e516b90016159800485bb015c01980f505b9114e2298a7903ca2e8a229c1d903ae2a5a206c39f08a50dc61b8840c870b0e7c1c243b787560eda34bc5310062071c02583a90d2e39e2251c05703ee1a9a152c6ff1bee0a921dbc02b0a46128c39b8e8085bb237c04983b707820b72353c03301ea3a5a218c431090b10b4242430d861a2232155c69f05551a662e38e7e8d2b070465c42cb85960622218c43108562212218c88d086221fa349c53d1b89191632289088d1f3b8c4d9466f8cde226205bc229016d0ab611482ac8ceb35ac5068427142d19ce213888a8cdf234446a4369806a222a020c04116c104b61b4812c8c9b1864326466385e616f232fc61f05e62942037c11d00dd153e2a785b2841b0834434439b880a0e6a1eec02b07b919762e686b280bb125402e41038cae040a1ddc03f077519262328820896b04cc25a464585fe225a14dc3f3053508361798864836b06d4153820c8c7719543b1436585e20cd41b24129843a04a22a9c34b1e420b8c303449b882638c46ea84e884fb107c4da42798326065413c427b8aa609f2094c8cd04f5049629e83ca81a70d3c06c81290002034a06cc34f024a036424d81848c4b2d6c56d839116c9188e32585a71a69074e57e8b3303a62992305c73d049d181e2e1800119fd18162ea8b728b833bb422a45bd8956102224cce01074511161478592881b10340004409874633e409842fb806e32e2067c5bd019e11142048d0109a21262160c2c111820bec4d345a1815e022425f8d8d0e0a3ba2202c37106e6101400045838ed6160c2d0822d04762e5a2d0cb9b046a2e322c1c76b17a608f45e345518142089a1e8c6170c790d6e1ad8b3a81a7034c1e84377884e0ddc1f5454d89561392278c5c10c4a137a081c10309e10d8e21b836318a513de32e874909ee0c54588436992520da22a5c5c90ba22cd2052c0a5030d120630e84811b2d14b60ad83330e560d72289c51301c6039452c451394ca038455644fb91c2237425084a711c513de3a48b3e82fb33140be88fc89eb14fc72142db804e0b6a26ec52b0e0e1682265c3bd1b3d0f0e1e18582898314bc0d0421b89ea13dc10d429983c60a620a8c49509120542100c201035512be01c8ea4812b0e7c04a44a9873e1162252c1c7033d10661d584188947012406f8070890f121c52382351481121e11e823114910f7607083e507b90a6e2a78e7d053616ca17dc2fb126912162198437141511f622e84d2889f113c217842b1105113e43f84371411113629a861a887306c4655818c87bb0f741d486eb0e1a10e2225c62319a1111e1d58aa2865b0cb40d0405d8936017220dc3470ce9) (ReplayFast.packedGroup 6 0x8a411342fd8b5a009a055c0ab004d02c60588026818b03141cd42f9817e053217acedb004d0bae1a08f088003388c6b180010d9d08ae51582eb045a08ac52242eb949608c452140058d520012174c67316c22bac11c8b2a800300042d442e58002376a16dc0010d5d0b5e000864c85a3000431142cf800234da164c00108950aa6000880c818b000406242a38002208a14fc0011b3102fe00080be852700042ed428b800235e2127c00111790896000862881fb000407e421d8002362a087c001021d0846000875082d700040b5420b800215e20d9c0010ae906b60008de0831f00046794177800234d20b1c00102c505d60008c6682d3000428e40258002009209ec6fd06ed04ee09d8bb304622f7a09dc23d046a2e52088c21d004d03961cf857c80eb01d40728111082e108450d41118e9201d603a8111083e108c445411180ea222421b8a1681cb2884186842d143102b62d5802680230a843f383f50fc2004405681110f4e039437387dd0f220cc4178835d1c4e0ca40134111815a0fd43f082a10022389c01383670ef2013440240ad87ea1f8408887a7066602b2088c75b002102b605683f50fc2056c39584d70fe1004601180910022201405681110f4e039437387dd08860cc42de833d0ef1044605684ab0542013419987790b7a11fc24c82ed0f22351c3ee4011802202461fa87e08023201401187f701221e9c37380111c49024615080ad0a32141c026833301221de43ee85bd05da154a056c0ad0ff103963138193032e0d3409782ea815b195c05685e681b70a7c01340cf849e160c01340ad8a32141c732861a80cb02b401340238002008c48387ff00ca3892063c0c71c49008e01180ce80cb0d3c07e402381b622fc07289a5139e04f443a8065120e008c23f899680cb04f443a80e5134a036c45f89cf05fe12b426d815f0222270c21084eb0e461c9c364871d0d1604ec4c3811d07ce317c1c9861f1cb6330417a81050c1e01944d885211942272422d8715071e15b439986a90d8206cc16782d10662236209dc15f0222270c1a7813d10ea036c09d413d939e0394026833d120d04ee07286270ca616c44e789a5117e12b440087fd012e108448384eb025e1c8c3938185027e1c7405c82e5083a0ff41fd8481038226c41c5838f07b61d4c318839d09fa272206dc0e5134a1b9c4838023132e0ccc4e7804d10ea036c2dc89870cd2270a06dc6e7120e008c4cb8dcf191e1c8c2f089ba80473bbc1a880db004621d206dc0db01cb0d4477740db81b604ec4e440db934a273c00081650ffe363c67a8105117e0bfc174832f01b60394646413b934a13544e78c591b1e1c9c082868b074204f44c38627027504f645f813d0672269209ec6e702ca241c67a89c90942273c19a811f0e8e0ecc563828b004d04ee0d6856b1385039614280e5132e0ec44e740e582ca195c6c789cf1396041417f82e9065e0cd4191898704ae1a0a06dc11b06a204cc3ff80cf139e0bfc2ef887508fe08944cb89b1068a05946c78ca706460d4c01d830901fe188416b80a10ed20e7470940cf82ee273a059cdfd0c81008e02689ce803f240402689b2803302cc0134013823a0be416d400185421fac00088071d6a04ec3d4400181ca0dbc6b1879306a2201c00080130046007c00c813d009a036c067844e827b05a43bd40db900e0bfc1a8804d027a039440383210416036a0b4ceb90fc6201c0b4847f042105a6072836f1ac61e4a09ec0e50862000209dc0350fe5039628d876b02d2195422f837309a6055475a8eb901ca0a8409e813b0002146c2e18371080a3c8405c840f031e1c8c64781750526047c407429382f23154405418f8cb63824422413b8002004c011801f00321efc3bb87b10f7a1ee43d78c590e5e1b9409d86690f5505a628d876b01ca3ad409e8eb90542004c00f818f08a205a20c7c001108a209c3df88290122194440e416981ca3ad409e8eb9054200040098023003e00640b487770f621ef43d7844d00861cbc372813b0ca21eaa0b4c0e51d6a04f425584250002117c1b984d302aa146c2e18371080a193c05c840f065e3aac272413d85fa2122072c2930bcd034e151802681872b1c0134043884a13a2013c02701ca010c061884d067205ec44a804d1159030e072885f01860394021885f12ca0ce4026404381ca217c02180d302d2257c62c8723191e04f44ab8dcf12aa0cec3c3413d804e04f4061c18f01861b9c3d1418f9d6a1e92061c8ed018638920c5c37508d2183c753864082d31f44382413d867a2252072c02701ca1b9c45140e581ca0374083413b86620aa2072c8ed01ca255c4b2804309561f544aa87d109320cdc31a89630c76257a072c0d312ae039419d8959068e2592072cdab12c5034e451802781a604cc01380dd02ca190c0b8803b1b5d009e4b2802701ca217c026886081cb0cec01340d3804e034c19d895881a703944ab80d3027a009c09d81690e5e1b940c589630d3623b20c5c2970c220d820b4c0270086316462985e112be25bc34d87a30c7504f6021847f12c904ee00083490f490396013886106a21e1c42f40d381a60ccc4ab40d3865e009c68588ec804f19644ac895501a604ec0138335066223c2013c659004e2554069895905e2010c25680e50f461e9442988bd081223da072c2f1023a010c25684770e8e)) (q (ReplayFast.packedGroup 6 0x19a422b401f8542347400f40cd854234741fc80cd1132214402688d4819b033443582a1009a2402066c515135e11ec62c8723191e03340bc854913d511ee4478a1287f326bc21b85510e161cbc1d18e0f08f613141fc85538cd226aa2a8c9af086e145414b8a4c8a93059439845359a3a2402296c51510d6145e14b851a8a2b0a844cd40cd923203344434511816a08b2276c65709d9119e59c846715b1005e16a8017037d0b6e0af82da885b0a842a8842d0ec51426150897c860b0a8418245019c661a6227ec3290a5913ee1b688a488eb127c23a84fa8453154c11444f398662f6c1188bae899f133c5ec82311759133e11e82351721121e32b84f288730c54163843888fb03d41d944458ae61472209c18f1d8110062f78400882300fc1ed44098b9a146a1e8c35104850ede29a840883db1a1c022857d073906a601b84fd03da13fc0d443818a7a05a42d783890bf20f42151c24f045716bc081c5110456324415184cf0612032437d816502be01c42c7858d0b22169408184590b820e0405c851b0e9e13dc212844510cd0a8e06480710b1e16342d282a304be040c2e042a38b221f9418440c98b220c2403880f70d1214541158161051605942c680c906d908ae65780710a2a0a8c07880f501ee02a40b8803b0612164423182e304560a2c0db836c854705c401d858f00e20c242c685a5001e0f6c23e85c11d5a384a030c0ef01e60182038c0710b1a040a038c58f061216342c885a50a020edc6f58cbb090e0c242808cbb0b221a2415385a5076e14542088161054601c2208c3b70a2a16843218cae876f387c28a85a50b1a163c18485910e6e11dc062c0c5015e10a2062c411018a10a2038c509063500ae2b78e1f00562cac5af8b610baa146a015c03d0fca387c09a81c1125615bc06e83b7165e2ccc59a841301e203d45568a650e22012401581e900e22bf433b82690e361a6459b44139662174c28d43b7807a1f9470f8135038224ac2b7823b16de2df41db8b750bb2146a1dbc23b01ba03c407a8ab914e215241db857904d22e121d7c03b016d087622e8de70e0212e410e849c813b104c07486ca80a700cc04e805285df145c66c429d853a0eba0c2c26f04da06120c3c15f05de061a2bec48d1bdd129611e8029159a12945dd410f80ca043c2744579961208ec57e45759e26289c5168237146515b630b861902d1154e28081a686bb00f40508d8f06b915463a189fe898712b4261454980960eac015867100e114760bb86528a37093c01143878c020e1c011451996b62d8c5358b5f16560edc559451384d609bc32942ad849e0ab2283c191032a033a27ec1ed1d210456005811509d305c4722816281a7089c06944e78cae18fa272cacf07ca2b2a227c70f089e08f41188a8a867f0fcc19f44d5885a03ac33e87290bc11226303894483f3217447480bd1291067607e8e2480a7014c01241518492067401e81f908ba118c0a8811709111336652832a83f307e465441b388ba01140d94489899e05c2230c1e3197d08b603280248367124424481b3071a09240ce83cc8367387c01e8191099a11842488489045a0f3435f8539036632ec12185bf0b3108b624884890c260f1c07a822d0322387c01e846300ca00947888cb30c8112f674686b8845b083c1164415882a26e218dc3cb1d4e0c6c1cc820a892b29f41188a8889170b54748448780ea11da240caa5152e08d4544409f813e32f223bcb1b16ba08c4578446980aa023a22fcaf116ea08f45ae42e3892a124423182e280c3122c247806082772b04383823d027511463798451046a08f45c9445197ba08c45d8444f94ee08d453f413b8efe2b0200dc13b0e19003e00d800f016d110e1508868859b05942214013823a0d8432f86db0dbe1b8c364871d0d16341c16686330a42004a226c0a71c92033a225c2f11a6508b61158e1f0459110e0b8803b019511062c885ae849f004412742b782220ada218c4d70eb104de09b8360843f173410f442380621d7a02dc19300b510260cb860902d103f600880fc845b28ac204822d046a293a204ca4b045e2952175c409151d0b8e0308024856f0d0417182eb056e0c7a210c3a7075a2a141188a7a847308e45218a470476291211cc239046e08f4527423994aa08e4525441d890e28ac52a82331489106e2898b31156a037c536441996622cd41f28b2e872337dc1c84417846e2eaa204c23714f5101611b8ba887ff298453281c314bd016e04e805b00490ff60b5832487c70ffc1f143fb895a16da0ccc02903310ade15b802482ff0a7c0bf43878cba1e0c2ea8784843f148c1d38549043d0b9663f8386845308a42a8402785ca009a1f7ce2b004d0f6e1148dc2802b08a400a43b384521062094c129004d0b4616880268743182c013439384520fba1c7c22908810bde11482f6871708a445c43778452371a1bac2290b750dce389802686e308a4758436f845232d200ec22900390abe11482ae86cf08a478c40cb8452032a112c225004d0d761148ed686a308a435843478b2a009a19dc2291ccd0ce61148e0a866f08a464d43218452325a186cc7b004d05d60ba80268613169c013424d849a009a0d1c1a3004d090e121802684930924013424b8496009a123c247004d02d605a8026847f08fc01342218442009a0d3c229034d06a611481a8844f) (q (ReplayFast.packedGroup 6 0xf6c05185c109760f3424886fa851f0e4437f428795d60d7c5b04227854e160210fc1b3001a17ec2fb80be841b10d401141b3807e01c406581b3008106d61a1868304ae3c52038c00d054e01c2006c02b001a06ce29e82a281130f34009400d8056003412781670a7e14cc5b38089017e06cc34481670a6614fc65e8265036a363c1578ca6801b00340238a6b0d4e2caa006c047041a082c5f5824f0056086c5f78b99151a114c08185af0a762fd400680b700760a9456f400d9496003437d421b8a6617d4115420d9c3e00aa105c28f0a3506ce1278019011203dc01584f502cd04b65358b5f07562d6a083c51b052a041a091ca6b14c6054c5378a7314e216242ea82e6820f0a5c23d40f18136086a044c071003203c40ef8195041a0ba40838071003203c40ef81b3032a08341748aeb165604bc07a82bb16ba0cf4076806316b6045400985fd011201e4096820b0246115a106c019015e04d20efc4fb0d1103c6038801901e21a241b6804081e301c40d98019015e03c409a81de81e3065400c80a9015e164465e8a33041a17e40788c6b1d6e0e041f18518841b02fc18d869283bf0ba400c41b380320d4434482e90be6061e299844082f305e42eb85c917e505e65f685cb186d01c607b8b5d01de2acc0798a6b0032093c0bc838d15d601c45b0804104ae09445b18b010b0a172414d4179803203cc53580ef1566012407b8b5d01ba02fc5af833702720eb42f58aeb16c2095c0ef80290a022d8a0b3c019019216ba038c071071504e629e801900e216ba097caeb03b22d7a096c08900f20db45b380f301da03d40318019067a17f4146828716ba2bac344819504163a9c5ad8023024700c42988ab3073e17942f9843d16c62d7c74083f3043e1cd445088eb129e253426c83f7027104565ae8b5b074e2d7a083c693095e01e410540bf879619d400940a5899a1512023c107008d02361d58012808f029442781151c4a004405f855310ee219c221885510e6146c43680010c5a10c4438804710b61c943938303011a31f437b812d00250456052884f0aa621dc4338105022621c422186e710aa21cc28d886d01ae18b400980470de2216a059c3930166089a05fc553014a213c0918127091e21dc4338011041a02fc08a8369084a02d422184fd10a902960c385530af219540b380a501b201d2052c1670aa615e432a80a501b21152052c0a510ee04cc22182ff025e0c2c607412f814a059c43b813308860bfc433830b17960c541a78c14814b05e40b3815f0aa615e432a8867069a04bc6c38dbd014a09bc20081b30852124a0bcc18702ce057c43b81330aa615e432a844305fe219c06c834f00ea115424984d3052630a460a83290a2605e2149c16710ce061c1a785530af2195406c807508aa21dc099844305fe0d545e7831d181a065c149435586520c541aa8bcb178a144e06d830e892728ac52b831514a5061e0b3815f01b20d3c053818709a6124c289416790ee154c2bc86550886219c1b4857d10b2059c446457d90da154c43b83690886219c21581b910a9154e43b84e10b6a154c3ba80350f0115e643b844305fe18f4307863f10ce00445b3832910e6146c168886d0b62135c215809d037221bc06c88548ae70e54009407b822612e403d84e8808f011c43245538aa6007a2b7c4bb0025154e1a285b510aa21dc2b7834b0aa515be27087708aa73ab442787ed0bcd149e273859b0bce183c32b8a5106c2187436f86e10c961c7423985b10c5e17742b2840f1a5e004a120c24f04810b9e29382e70b3d122607980ce85430a84244455185421dba160c2a1058111ae150846a871f0a841c744b5854212d2106c2a104190c1e15083068a930a844a2453585421f12156c2a1055914b6150893e8a2b0a844ce44c5854227fa261c2a1128111ee150892688af0a844a3444d8542239a225c2a11285107e15088c487f30a8444f43f58542262a187c2a1061d0e8e15089a686c70a8448b4323854223fa16dc2a1140500ae3f282e90056083a167c0890025007e2f384e70cae14ec16740138a36004c00f41f980ca02d41b1804d81720b6a009c01307ea207a00fc0c7003d004e00f80130b6a26ba009c04d0a5a004a0bcc0650899004e28a801f009a05e419886e70026198c21b88d5019b112c6ca40138a2a213c44382f1095a187c009401f803e2402026c01f067a240200fc2a1003e03340fc8879009a27620fcc0cd0a2a07e402389b283f326cc15080cd009a00d443f40cd82e603340fc89af1d5a19ba0fcc51502f20cd433189b282f3007c4bf40cd8a2a007c08d8179135e10dc0dc836513a2007c28a80cd05fe27620bcc515052e007c49c817913d627640ad82f10ea905e628a8297003e0ec479289d0819b07e44d7401f8a2a36b44d78d1d003e03340998179110e246421b811b037227ac34781f883730ccc1fd41799a3a240428a80cd003e36b44d7817908fe21aa0bcc179003e36b44d784ab10f60e8c3348f210e4626ac2d881b882f3033400f85151b5a26bc341816506860c8c29a8d8f04ae04141a982ed0236130c43540cd803e36b468e80cd02f20fe20fcce53098505e668e81f9123205e444341f99a3a26bc2e287090cd216040fc89ab08ae159c20f8b7287f30a8444c88d5009a21440bcc0bd0aa50336066801f135e21ac2e28437156a) (ReplayFast.packedGroup 6 0xac007846b183e308c28d85d904962fa2007c011096e0034112801108ba003a015c639001a0c24008856d0a8e0e7c18781c1040a2be456e819f06ae2e0a00dc02b0022003400d830a805700ac02080470a36003425b846b008a0a5c024824b17c50126217843709da26e2022c00d074614542178c19173a303c60e85210ace1a82020c00d015a0bf40b3402b8022003400dc225073a01941084015801a093434386410d5a01fc0b68045096e0644274400f80aa043a006c00f001a00541d9400f8036003c452401b801a005439c801a801b003c3f280a1001a0054065803f0076102c0f480b2801b00ac1278015001e0104024822b0a6614f400684550da612342b54049808200ac0078239019e01242cb8eb6809300ac00780cf014208e40208641049e00540248eb706ea00341f186d3091a137a024c4f1068a0edc65340418056003c174802b001e32f4344402b802a003c10787e4801b0f2c009800d0056014402083a9152208dc53e4041882e2fea015c3cb002600340158049075a1014020404985d60032015c3a7075629b200ac00f005601240068103049e16bc29e85331c3e003c00a80130e22014c11b8060802b0124007801b01520e4c6c78e1f1b3a0052030ca5f07562bba024c0a900360e4c6c78103049e16bc29e85331c3e003c07a8575014e01240098115003a014c1d38b2f046e2bba029caf3046e2cca028cbaf046e2ff200ecaf1046e2cc200dce1f001e1a2200ac0a70ae9003e00780f7002a190403a801b08bd003e00780150036083c22f800f014202dc01d803f002a190431f801d0e5a0c8410c840b1bf90076166800e802b003c00e80a1197a005407b81e8803b03cc1d94015801e32f40508253194e09442c8825504ae065400a800f197a09042818253194e06d419c401582ca02bc1718d8f01fe0e6c028400f8036003c00a824f01e60074081838b02ce04e429f8070803b0054079800f00361144029801d00c101c600684f3079601c200ec13b00261a1c00e407194da004c1d587e904622ea200ec12d00190056007801b003a005403880b702c6028c3364071801e006c01e8476801f03dc15680710bf6086c007822b010a05bc29d853d013e3ab47668e12813f00ec29e845908aa0dfc1ca83a5022d021603885fb01ee08ac29d853d04360ab400d828508f2021422c8455072a0e9423a80d9008e05c43a784d1084a170c7788402810b17ec115853b0bcd01c62f580f702a200f437d406197b6311411a8c3280a70e34228404981a210fc042401b849e0124009801b041a011a00dc049081e093c00d836700a61644054825701a609441298d8f194e03fc14580c500c213ba029c0530036012400980710a6614f4079800d013e02fc1d48bab04622f5a05fc4950019027e210800c80e3006c127816680a70a9c19d801b8092004c029801b0d0e0dc407980708037004c244800d089e0ea41d6801b0c56133a038c00d00e2120404f83a9046a2f5a029c0530c82150c15381a680eb0a9c78540538092004c07980ef04ae003432086cf017e093c1134049881e014c023824f01e6012406481248093103c029804701e604ec07785fd00ea012463b413b871a24ac1e541258b5e0e2c092407580ea146c0f7841480eb07bc4e0405381ba103c12780531b8201d2029c0dd081e014c20781fb01ba07b409d83db0822098c12f8033092e194a029c24f00a60ab2042c5c318ed014e1b38395001e08ac299853d0796021402983df016d04ee20e80dd0276038437d8033089d07ee12a825718ed07b61ca82ad043e07ec0fe81ed091e33c210fc2ad03f607f41e542198bfe115412a82571dd902361e5808c840f10ec00941f18442061a0f7c51b085609f20f4c3af1b1d06ce25f8012833f2cec5bd85d91705061e08180ce830b2dd45bb85cb1661053e14f8184825b1fa411a8447188102fe05f83ad074e29ec11e8a9e817f027c11e8bab176a29f41ee8abe813f2a941d48c4280e30eb41d38a9f046a2a12024c2570bd501065fc83ab17f900865958a6b03ca2d7a006c00d004201042a18640808332ec0064021801a14fc0a7400d801a008412e800d0042095c02485ed008214cc1bb4049801a00840d980bf01ee17c402483770a76170c2f38454809306cc006802104ae2d84227801b0d6607a45cf823317990086006812d009209540104049801a09440964021801a06cc02480bf01ee04b40388253013e093c5b080230366167401040719502296c53c81b3152600c42988a9b001a012405f80f7055a07040cf4049825a06cc0068071055a07040f88049152629e454d8a81006214c412a81ee8093003403882ad03e2081c0e0812d0366093c1298255030e086c10c8ba718622b445db8c11177e30ac0148049058e334c0d8421995d60ab40e081f104aa061c10d8b6116023a1c15586aa830f011c10c818716c108662cd821917421d942528c368433038455e8ad109ca2b2c34b8ac2825b04b453541ef833e296a096c287025a06cc05f8533029f087c115412d83662d6c0d98aeb050e003407b821b055a070410f822b0a7600a409681050526004c1478c3b04321a74354871f178207bc1c7814f08d6304a149c00d043e08ac29d80f7073e179c22c412d843606cc149812d00250a4e0d9821f001a03dc56d800f002a0d9c10d803b004a)))) (q (q (ReplayFast.packedGroup 6 0x15742b08b55024e04842c281bd068e026458984bd1d05020e0e0801503c6077424281cf15fe015c01b808f012606cc0df8127029a141c041401580de020411d81dd16a207840e58a6f160e015c00a81bf01760a5428d40bb806e08ec03f827304d22dac04e8b1d01670c5417082df01560adc004407f81ea0e1a00ac0370aba0e1c07a855d070e015c51b8507011e024c03f80150ac102065a981e316f9001e005809d000e002413981930102015c01983fc812f0b741b683868103077c010875d007a3be41b682b5024607945bf8b8116fa162c173400b813a001c004834104e23a4c74a800b01aa077c04081e103ae06ac574408194b229ac2668214800f0274138827303be0c4471d805d05b206ec04b831716962acc0378b6303c2075404d858b19b2054c57586b50d6e1ae436286790db22d8c1b684a316c22d740bc83f301c616cc06084f9000d01be5a581e316bd017604e827100de002402e8ab3062e2aaa02ec06f013a09cc0ef80091c7602040a980df03c207940eb80b1008e02cc58e8ae300ba2c4a059c31701362d2c5af8b6315d63a0c2ac83bb0a723c6c19386b50afe1bac312408180123a4c059808116bd02ce00481e303b202cc5898317169502ce749827303be0024059831714662d8c16e82ef16b902ce5718a2b16420db416e85cf0c02008a037c09d03be002471d8b1104e201bc557409d89ee0c7c004406f945e01bc53380571d263a645a28b4905de078c5a182dd167901be06f81e103ca075c59e8b4515ce01762ac85391e3601740374097955e2c9c13281df012e0b647488a6701be0062037c3050afe01ba04bc26516222abc0ef82731692336415986bb164e2cfc59e835905322d1423d8b3f164e0d645888aaf03c207545338ae709460db45a18b4701c61744077407184ce064c03880570066034465e80a1004a0ba4079808f003101c65578b2714ce037c0688cbd05d20062034cb6b15da0764596405987de11f418f40278626002603883f5004e01641278008804f093c013404d822e02d4032804d0b25009e013805980d225ea013c02300e20fd404b80271c06016414b856f11fa0bfc71284ef020a103c1f3868d0d1619f436f80e703060d8204bc825012e031c48a409787ea01a44eb824f00e200260118027001201c2034c9990a3636b400683f50b8a01c417f84b31a3a2654034891106f2135c21587230e5204fc239834b1e4219a42d889131152126c04e8dd301d2239405c860f09061b3406d8f050c82138c2b1824500c63222034c07107ea0bfc1fa800d1e4219a42d8801900e2046c4ca85c5052e10dc034812b012e2cc406d893a802702cc00780128147028c24e408781b60c1203ec24f065e149c0114071916201c4756899480e322c403e8070810704340c78511014203e43f2407d80fa0044000899280fb00440418c590e5e1a0403183f5027605c4019816300fa10cc28b80ea81070414062898f031e035c03e4071916213841fa805912f6263c00880c5010600341fa813b0a360a5c05a860d017201c43808171010e058a038c10500e2063a041c0c50022264c25c8e45022901c606b8071010d016602c813a80f7198c28d405980b22654162851b0dce05f4331899880df06cc092814a80b322c402c899480cf004408984b900f6391418382f880b3093c08e4009866a0a5c17883610db6323c23680bb0d92020c36f868b0dba1bf4037875502b2055c26484c702aa016467b8d5d026e129c03380e113de0fb41f4852906d60022013c2f10046053c19a8151004e04140b8801902aa0a343aa4027804e357434586df1dc20062013c49f0962009c2774151823a26520a7c11711f9047608e813b801a006208ec00d058a047401182f100d20a5c21b80cd0662314c3978681065e0d94270813b11ca036c5948b3101ce04ac05c85c3050209fc59b81b70ece091c0d2413b804610dc14b80cd0662314c3978681065e0474178806903f2039c3e180b901b609e206ec00d03f1024e06e809282730374206412d81ba12a2047c0dd011d04ae06e8454812b037404a40f981ba0ab2023c0f9008d02a6054804680f301e40234125859e011a07ac0f5008d03b60768046815702ac02340b18162011a08bc33d008d0456089821c821f08d421c409d89ae027200ec01d16b903de0ca814e81e7058420940ef845e0a7206ac1f5060d034e00682d081a308a412140cb801a0c32064c00d02e903160068064817f003417e4093873e024a05bc39f0b01004e1e7801281670f1c00940af8792004a056c3bd002502a621f8012814f15c400940a38772004a04fc3c5002502161df801280ff0f04009407980f2004a03ec07d002501d625b801280e30e640094061872e004a029c465031501461048f02809300441544045801a0bd200cc019008d010600682d10c7d00e60888324805704ac06a402780261124023401b801a044200ac1210a21003e0078039001a0e0c03e8015021a00441164015801e00e41c1807d002206b2007c00f007200541c485410c810056008800f1cda00e4006845d002a006c2a08d9308de132c0158f0d1b120c3c1608057049e008c5f28469047e01040138c25183e156c18c40418c8e0a0a015c00d002201fc087401b801e190200ac00d0031003e45983b5077a00e400684af002a39b400d863902da) (ReplayFast.packedGroup 6 0x77c5168b2900a22cc4023809f0af615542ab802100aa05040474021824a01e404f850f0aae00841824047800e14cc01680170046070400e800b086a0394076827a806f00dc0e58b0b0ba22c1201bc8b516a900b6532801700460a540e0801d03be006200bc1c10016001c00b873d0059005e00b8007003a07040ef85f30741005e005801706b500760058007038200741e8802d87fe009e01381c7039a2b92013c00b0d862bf200ec00b000e070400e800d004a009c04f8037005a2bfa01bc007004e027c00e800d038200dc016c147012a0062013c01d001a001c0e0802d0786009c5728047016e021459780310a62108c35286ef06f6091c20c40478382001c57283c30b8a17cc2f48b35166e16140238e6d0831011e00384dd006239b459740278382001c016801d004e0f0c00681c315e2011c01185f30bd22bd457b858509de39b4577852907ca1c0c39d87190a9e0fc41f98aa901da0a4421640478ba2175c57b85e315e900de0128d5b15d100b600e800b06b5009e00e800b06b6002c00381c1004e0f0c5824027800e002c57e81c1004e17cc2f180230ba22c2a013c007003a00940058aff15c22bf400681c11612175c01185e9161616141878a290286050456a8557005a1bd426e83e516050096005802515fa0754570402583960714572401d800e07041e8400b800e002c0e0873c802f184c003400b800e15640c981c1001628b457280171652076c5328e9300ae00740ef80cf030e14cc01981690592008401280ab0126027c0514025804a0adc15c8e3b0011008601981270422023c055401d8016001c57280171652076c53284a3166200341348b37048e093c2a58022802f002c59580070ab2070400b800d04ca2cb400e82d504d204a42af8652802f001c2ac81c1019e14cc00b848b05aa232400d85f50af5005e003809d05b20352005c007002e0084013801b1d26002c16a82d90139002e0038559002e033c299819303820084013801b030e05a401980571d26077c01b800b0572009408380aa806f2c4c0ea8ae2804f001c00b80cf0a6607040ef8559032609c4464809d030e05a415c81070162016a010c007002e033c0e085590bea336a00dc41b008d005e0068111038232f41748015820e0062003c1c1002a006c003875d00421ba40c98057002e033c174803301420094231802a802f006c00380210dd21d7400a81c1002e077c01381d9144e00ae0198057032600642888163011e050c760814702820b542864027800e07040ef875d003600843748057032604bc00a8a37163a0b745b98027013a01a418a8511001203fc6c7402785b209cc7488b7f04e2151c2c585d1156e0cfc66c4021839e070c5794017802e091a00ec11100120c4c038401780360a2428d400783820db400e8017000e0ad413982690139001e013801d002e006c00a81c10042090c04e8273000e28ac04b4021804e005c00d8021038200f41218ef9024607945be8b81168a00dc58e402783820bdc1ae81de803b006c013802b0382007201bc3170b120b9a013c02b006e1a5200bc01b002a070400b802b006e32e4013401785aa005c15f40278382005400d803d196e13fc0138017005700ac0f28772802f140c27f801680572c1c0e68a6e804f006c00a81c109160076083851b01ea1db42eb85d916f9006e00a81c116562ccc00d81d315fa07245728037004e249465c8b3504862c3c00e85890622133410b4027964e005400d81d316662bf40e48ae503fe2ce40e0802705ee0cdc56c83e1165d009e00d8b3315fa072457281c104862cac0ef8b0f1c760db4041401d965600240a4831505a62cb200dc0150382006c16a830680372cac00a8b2700360024013831305b22cb200dc01d003600540e0802b00b20fbc139824d056a146a02cc05f03520cdc388808903660c12015c31115b22c9c07d81c1058a0b6415883ef0d8e0cdc1b78667165e119c017810a803700740c98b33165600543ae805700360b5416c8b27013a01a41898009044600cc0b5802b0049006e56c8ae5005a015c51681c11d223a642858b3700b2006c16181010ac2051c182401b95ca0c4400d81df161e321c66b8ea080b3070456c8ae5005a2c9c07d80270622329c132827103be2c3c0788aac804f2c9c59581c10012017418982651659007600a81c1004e1d740a1830503820054013875d16662cac16a82d9164e0274034831304d2002459b83ef00b2102400e402796560bdc03782d505b22c9c59683ef004d01be78d84ff0d5a017c74883050e220514044401583820774040801516662ca40f38a6500fe0db40374015838207741b68014810302043b08b51039e2bfa040cb330efa2ca203fc1dd038201fc17d801480ff07740e0807f124a2cac5878081165a0c541268083814a2cd2040c1c1006e015c0498b0f166624941388273155a2cdc1778cd916621ae4056866b165e148c1268b35056a31c203fc1c103ba2494121406f802a2ccc59481e714ca074457e81c100de077c134807e80df00545998b2903ce29940e081d115fa015c0ee803700fe2cac74c827304d2027459680b3161d00560e08081002a078c0e785d5090a2bfc037807f04ea09cc1348ab106a603bc589406f83ba070400a81e3090a00dc0e78aff00ae28c404085d50a3e01bc11d808f012606cc04184ff0a16)) (q (ReplayFast.packedGroup 6 0xfc04e8197007500fe0ca803b8b861472016c05b027500ae0198173000200740164015800219a403381af00160e8c0198ead007600ac02384d70a9a1c9463e84ab0002005402d803f0a1100ee00580331d5a00ac02383a309ae1534392803b007e019c0d7403f8cd2000201dc00b00ae017c3078072807300cc0b98550802b15cc0548053002900ce191802781b2000600680011a4e121c2b780270031004e00583d5008a056c2bb84831bd9000609d800b002601140004029809600a4000401d840e0072005c515001604ea011c15f006203140b8803b0046039a017c63f0082166c2d8803e8007000c198801f058a003428b80310b6a00cc37380d9069e238c00982f1005d00ce00185b506620b14006851700620bcc37380d9069e004c017cbf7010e3052011c0b902fd007e005801f00460cc4001402389ae003428b8031019a01ec373879f069e013200fc00d003e0cc4002401f801601843918c8f001a01ec0028d0f1211002e005801f001a0014198807b1379007e4dc802f0016145c75680230b6a1ed444d891f003e12cc03e402f80163ab4011800d023e145c019402385e20bcc46b400b8016008c45b8ead1371008e4c0800b116e00bc0114037800219a4009402f8a2e00c40178e230c82010c2cd872908e6022c01f402f8022183c16b8031136e1094021845b09421d1417287250e5211cc045802f001a002c28b8031007e0174294806906f600dc01c8709129501a626d86ed0dde1a143a085a30c6e161c38b815d021100a6014851a804f009c28d40618862146a02fc13d0a3501760f5851a80b7126428d40598262146a02bc06d0a35015641f851a80a3383c28d404f98a6146a025c4270a35011e215851a808b10bc28d403f8bba146a01cc5690a3500de2b2851a801726f428d82ff052e00c40058e2502be041407e832f02621b7c370868b0cfa101c72e80e68017002c6d6851b052e242c1d88020801700e4018800b13b6277401b84ad09d6242c393868b0095002e28d800b007e12cc0188045008e13ac393868b1206012e17f847f0602041400d40478a360a5c48d83b10045011628d8349001500fe0188a1d007e0d2448f403f8372008a01ec0dd0a3500e60188000806f146c14b881313b6277417f85bd065e0372019cedd000900c628d840f086e10d4217801d137100b61b1802b898a00d416d40298b8a04b2013c5c50271002e2e2812a8013002c004402586220af2011c0450011008649c80088037363c004401782ca002200ac1b3024a02ba009c24f0255003e75b80088017032c01c83411c2900160618008800705ec0044001804a005423b8a3500060704002800b169e00040158dd88003000c0038015004a11dc000824b0c81002e005869d0566000c0038025002a11dc5788b1b038a2c1412e8b7704b6336455a4001802a2bc40008b6d0062002c35286ef0a62093c00181c1016e0df4232818080170054578800116da009423b8422800b000c00381c1049e0054578800116da00c4012847714da005c0e38b050ab21c846638b7516f2002c2604003804a2c6c5ae8003065e0c5478a80088007000c5988b69000a09845bb4005802a2bc40008b6d004a11dc0c4869d1636001412c8b048007000c00a802515e200045b68531006211dc1968b5c800700540128477004100060018025002a11dc5788e6d14da00a400080cf16ea14ac0d0800b8d3a0acc012801508ee2c6c5ae8e8f031a026c18a8ab504be2da2000c025002a11dc12580031cda29b429b8025002a11dc5788b5d000e2cc40cc8001007e3a9c351838508ca1b5c3ab80a716f618e41958b79001614bc30a81970c060322001c025002a11dc5788b730a4a000c0038b31019e0004753853d007e0e140cd86a30eae003c72c8b7b00ea119400a8af116e61494081863900262de403086150c0605a2001c24f004a005423b824b16ea008c5b985c716ee006c012801508ee2bc458d8b5d062a0cac36a86d119320acc64380030e7d00560068014803709845b440158492005200bcb7314da02345b64015801a0934598800116ea005c10180150a35005e0128b1b0b12005c598800d0002068c0038b5d003629b413b827516d22c1418a821700961ad40878665169e1c7c1008b72802f003412680170a3500960138b31001a091c1218001004a06540f8826f04d6005c1c384450045009e12a8025804a003411f4025956a001c598801b00020034121824715e22dd403b869d0d3e1aa435e8025160a013c73e8e7703622ddc5b98209169e0b1c1368b68804b2d740f981f7169e2dcc23080158bae1812000c00d000e006400a8001004215242968c950c92112a000c0070032005401085350a5a19242258001012a34841fc40218a2e006200ac51b002a00940678007004202d4032813b003a0a5c00b82a104de03dc55a844d017a170c2614025800e008400a813b003a166c123824f00460a5c2a4852d054210c426b8af116361c9437e837307d60f5c1ec82ca8043082c09d401d8ade13ba00ac03d026a0052005cb1b062e2d0a003c007038200740ef83a10016009c0e0836c802f06142a58b370bae2e12005c007003a002c06786130059002e00b8007038202dc00b8021005a002c0038023052a049407a81c10bc60c3c01b402183820db4012802d0066001c2998017003a) (q (ReplayFast.packedGroup 4 0x2e0068004801304cc003c009000e002c44b40078b6a045c009801f001a347408b802900161e541a780068027045c68e800b0002232a005c00900163ab4348400b801604ec00b8ead006d002e09d802d00a21cbc340800b003e23ea005c0290022008a004c01300420034002813b0012006c39786e50052003c17680150366003401480b500ca002c0318048804304ec00680050026007c01480090e5e1b943918c8f003600e40078119115e0bb43a582c080271d3400684e11d5a00d432b84e70f3e02fc08180d302ee008400c85b100261412001cdad08d500060018000803f007c000400b89aa002a022c1b90001010e3228000807f0164000403b896a002a01ac035001500e6677800080673314000402d89ae002a015c2ff000100a628b800080370ccc0004017808e002a007c36100010026030800a800f002c02384d7009900060008017000e003400d80090c81001e005800d0b360e8c01c80470956397c39286fd09ae0004126824b07da001c1e9800f1466289c51e8639147214bc35040018002003400c8039002b002c2708028800300ec01583a3006612ac00a80010cd200b420f403b801600ac1d180470066000400a83fb065e00ec320800b0c1e170c33486530c3a11ac02a403b801600cc015804700020fec19780bf0206) (ReplayFast.packedGroup 3 0x9c00680190012000c02180050122004c19780290062003c3708473002a0002001c001000e004c1978029006200ec001800f0db619fc238806b003a2712002c0010cae0014009801104c20102002c001002e002c002401780520044009801b0426005a00dc0291c75005e0008657008209b45e440158cae00ba009c8d30001002e32b8000800b36b401240038012000c000c13b006200dc003813b0002013c39786e500260014015803f0066002a002c007001a007c0098031121e01140024013869e001c014801100790006000819d0e9d00061a5800113c6000401a834f1219000609d80010e9d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19623 : (runProg 6 (evenMask 217) (s19623,get4 s19623 0) p19623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s19623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4455 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,Z5769,Z1030,Z1030⟩,⟨Z2032,Z7675,Z2032,Z2032⟩,Z2889⟩,⟨⟨Z178,Z4869,Z178,Z178⟩,⟨(R u87 Z1199 87),(R Z6797 u94 94),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2222 43),Z3399⟩,⟨⟨(R u65 Z446 65),(R (R Z5238 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R (R (R Z7311 u16 16) u80 80) u94 94),Z1433,Z1433⟩,(R u113 Z2507 113),Z3680⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z5590 u26 26) u90 90) u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1772,(R (R Z7390 u16 16) u80 80),Z1772,Z1772⟩,(R Z2679 u124 124),(R Z4018 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1072 87),Z5843,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2058,Z7759,Z2058,Z2058⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4945,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1229 87),(R Z6868 u64 64),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2243 43),Z3491⟩,⟨⟨(R u107 Z542 107),(R (R Z5314 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1515 u94 94) u125 125),(R (R Z7329 u16 16) u80 80),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,(R u49 Z2524 49),Z3756⟩,⟨⟨(R Z908 u26 26),(R (R Z5611 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1841,(R Z7455 u94 94),Z1841,Z1841⟩,Z2757,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z6298,Z1125,Z1125⟩,⟨Z2083,Z7819,Z2083,Z2083⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z323 u23 23),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1305 u90 90),Z7078,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R Z2294 u124 124),Z3553⟩,⟨⟨Z599,Z5375,Z599,Z599⟩,⟨(R u87 Z1609 87),(R (R Z7345 u16 16) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2556 113),Z3816⟩,⟨⟨Z989,(R (R Z5633 u26 26) u90 90),Z989,Z989⟩,⟨Z1881,(R Z7537 u94 94),Z1881,Z1881⟩,(R u127 (R u87 Z2831 87) 127),Z4268⟩⟩,⟨⟨⟨Z139,(R Z4805 u102 102),Z139,Z139⟩,⟨(R u87 Z1183 87),(R (R Z6765 u16 16) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3317⟩,⟨⟨Z360,(R Z5044 u124 124),Z360,Z360⟩,⟨Z1401,(R (R Z7293 u16 16) u80 80),Z1401,Z1401⟩,Z2435,Z3617⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5438 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2617 113),Z3860⟩,⟨⟨Z1006,Z5698,Z1006,Z1006⟩,⟨(R u109 Z1936 109),Z7644,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2866 u64 64),(R (R Z4426 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,(R Z5791 u102 102),Z1035,Z1035⟩,⟨(R Z2046 u111 111),(R Z7681 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u113 Z2928 113)⟩,⟨⟨Z185,(R Z4876 u102 102),Z185,Z185⟩,⟨Z1214,Z6813,Z1214,Z1214⟩,(R u107 Z2226 107),Z3432⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7316 u16 16) u80 80),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2511 113),Z3686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1782 u102 102),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u49 Z2688 49),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4580 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z6238 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2062,(R Z7770 u94 94),Z2062,Z2062⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4959,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1237 87),(R (R Z7053 u16 16) u80 80),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u43 Z2247 43),Z3498⟩,⟨⟨(R u107 Z551 107),(R (R Z5343 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1521,(R (R Z7333 u16 16) u80 80),Z1521,Z1521⟩,(R u49 Z2528 49),Z3761⟩,⟨⟨Z932,(R (R (R Z5617 u26 26) u90 90) u102 102),Z932,Z932⟩,⟨Z1850,Z7468,Z1850,Z1850⟩,(R u126 Z2771 126),(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4700 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1133 70),Z6434,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2093,(R Z7836 u64 64),Z2093,Z2093⟩,(R u127 Z3246 127)⟩,⟨⟨(R u87 Z332 87),Z4995,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1381,(R Z7136 u64 64),Z1381,Z1381⟩,(R u45 Z2310 45),Z3572⟩,⟨⟨(R Z612 u80 80),Z5383,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1615 87),(R (R Z7350 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2576 49),Z3825⟩,⟨⟨Z993,(R (R Z5639 u26 26) u90 90),Z993,Z993⟩,⟨Z1885,(R Z7577 u64 64),Z1885,Z1885⟩,Z2843,(R Z4284 u102 102)⟩⟩,⟨⟨⟨Z158,(R (R Z4828 u26 26) u90 90),Z158,Z158⟩,⟨(R u87 Z1187 87),(R (R Z6769 u16 16) u80 80),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2176,Z3327⟩,⟨⟨(R Z378 u16 16),Z5199,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1411,(R (R Z7297 u16 16) u80 80),Z1411,Z1411⟩,(R (R Z2459 u16 16) u64 64),Z3633⟩,⟨⟨(R u109 Z660 109),Z5449,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,(R (R Z7371 u16 16) u80 80),Z1678,Z1678⟩,Z2647,Z3864⟩,⟨⟨Z1016,Z5721,Z1016,Z1016⟩,⟨(R Z1965 u6 6),(R Z7651 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2871,(R (R Z4431 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4480,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z5802,Z1041,Z1041⟩,⟨Z2050,(R Z7738 u94 94),Z2050,Z2050⟩,Z2949⟩,⟨⟨Z189,Z4885,Z189,Z189⟩,⟨Z1218,Z6824,Z1218,Z1218⟩,(R u107 Z2232 107),Z3439⟩,⟨⟨(R u78 Z496 78),(R Z5260 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,(R (R Z7321 u16 16) u80 80),Z1466,Z1466⟩,(R u113 Z2515 113),Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5601 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1802 43),Z7416,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2714 113),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R (R Z6254 u16 16) u80 80),Z1100,Z1100⟩,⟨Z2066,(R Z7779 u94 94),Z2066,Z2066⟩,(R Z3075 u64 64)⟩,⟨⟨(R u70 Z285 70),(R (R Z4980 u26 26) u90 90),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1275 u26 26),(R (R Z7058 u16 16) u80 80),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u43 Z2251 43),Z3517⟩,⟨⟨(R u107 Z558 107),(R (R Z5347 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,(R (R Z7337 u16 16) u80 80),Z1573,Z1573⟩,(R u49 Z2532 49),Z3767⟩,⟨⟨(R Z957 u23 23),(R (R Z5621 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1862,Z7475,Z1862,Z1862⟩,Z2787,Z4216⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4742,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1175 87),(R Z6566 u64 64),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R Z2097 u102 102),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u87 Z336 87),(R Z5021 u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1385,(R Z7142 u94 94),Z1385,Z1385⟩,(R u109 Z2326 109),Z3598⟩,⟨⟨(R Z616 u80 80),Z5403,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1625,(R (R Z7357 u16 16) u80 80),Z1625,Z1625⟩,(R u49 Z2591 49),Z3830⟩,⟨⟨Z998,Z5654,Z998,Z998⟩,⟨Z1889,(R Z7600 u94 94),Z1889,Z1889⟩,Z2850,(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4832 u26 26) u90 90),Z164,Z164⟩,⟨(R u87 Z1191 87),(R (R Z6775 u16 16) u80 80),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2201,Z3351⟩,⟨⟨(R u70 Z383 70),Z5211,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1419,(R (R Z7301 u16 16) u80 80),Z1419,Z1419⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3641⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z5485 u102 102) u124 124),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2664,Z3881⟩,⟨⟨Z1022,Z5733,Z1022,Z1022⟩,⟨Z1996,(R Z7656 u94 94),Z1996,Z1996⟩,Z2876,(R (R (R Z4438 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4494,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R Z5819 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2054,Z7754,Z2054,Z2054⟩,(R u126 Z2989 126)⟩,⟨⟨Z194,Z4928,Z194,Z194⟩,⟨(R Z1223 u23 23),(R Z6852 u94 94),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u107 Z2239 107),Z3465⟩,⟨⟨Z512,(R Z5282 u124 124),Z512,Z512⟩,⟨Z1472,(R (R Z7325 u16 16) u80 80),Z1472,Z1472⟩,(R u113 Z2519 113),Z3722⟩,⟨⟨(R Z904 u26 26),(R (R (R Z5605 u26 26) u90 90) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1819 107),(R Z7425 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2731 u125 125),Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4628 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z6286 u16 16) u80 80),Z1108,Z1108⟩,⟨Z2072,(R Z7787 u94 94),Z2072,Z2072⟩,(R u126 Z3195 126)⟩,⟨⟨Z300,(R (R Z4984 u26 26) u90 90),Z300,Z300⟩,⟨Z1296,(R (R Z7064 u16 16) u80 80),Z1296,Z1296⟩,(R u107 Z2272 107),Z3525⟩,⟨⟨(R Z587 u16 16),Z5358,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u127 Z1602 127),(R (R Z7341 u16 16) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2552 113),Z3800⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R Z7492 u94 94),Z1873,Z1873⟩,(R u127 Z2821 127),Z4232⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4780,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1179 87),(R (R Z6732 u16 16) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R Z2101 u102 102),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u87 Z346 87),Z5038,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1391,(R (R Z7176 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2334 45),Z3613⟩,⟨⟨(R u45 Z633 45),(R (R Z5433 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1636,(R (R (R Z7362 u16 16) u80 80) u94 94),Z1636,Z1636⟩,(R u113 Z2605 113),Z3848⟩,⟨⟨Z1002,(R Z5677 u124 124),Z1002,Z1002⟩,⟨(R u45 Z1899 45),Z7614,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2859,(R Z4338 u102 102)⟩⟩,⟨⟨⟨Z174,Z4840,Z174,Z174⟩,⟨(R u87 Z1195 87),(R Z6784 u94 94),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R Z2206 u110 110),Z3388⟩,⟨⟨(R Z404 u80 80),(R Z5219 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1423,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1423,Z1423⟩,(R u49 Z2496 49),Z3656⟩,⟨⟨(R Z748 u16 16),(R Z5503 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,(R (R Z7386 u16 16) u80 80),Z1749,Z1749⟩,(R Z2675 u124 124),(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1026,(R Z5753 u102 102),Z1026,Z1026⟩,⟨Z2018,Z7667,Z2018,Z2018⟩,Z2880,(R (R Z4450 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4456 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,(R Z5780 u124 124),Z1031,Z1031⟩,⟨Z2038,(R Z7677 u64 64),Z2038,Z2038⟩,Z2893⟩,⟨⟨Z179,Z4871,Z179,Z179⟩,⟨(R u87 Z1200 87),(R Z6809 u94 94),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2223 43),Z3413⟩,⟨⟨Z455,(R (R (R Z5239 u26 26) u90 90) u102 102),Z455,Z455⟩,⟨Z1447,(R (R Z7313 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2508 113),Z3682⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5592 u26 26) u90 90),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1779 u102 102),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2680 u124 124),(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1082 87),Z5853,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2059,(R Z7762 u64 64),Z2059,Z2059⟩,(R u107 Z3041 107)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4953 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1230 87),Z6870,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u43 Z2244 43),Z3493⟩,⟨⟨(R u107 Z545 107),(R (R Z5340 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1516 u94 94) u125 125),(R (R Z7330 u16 16) u80 80),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,(R u49 Z2525 49),Z3758⟩,⟨⟨Z921,(R (R Z5612 u26 26) u90 90),Z921,Z921⟩,⟨Z1843,(R Z7456 u94 94),Z1843,Z1843⟩,(R Z2759 u62 62),Z4194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4676,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1127 70),Z6302,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2084,Z7823,Z2084,Z2084⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z328,Z4991,Z328,Z328⟩,⟨Z1306,(R Z7086 u94 94),Z1306,Z1306⟩,(R u45 Z2298 45),Z3555⟩,⟨⟨Z605,Z5376,Z605,Z605⟩,⟨(R u127 Z1611 127),(R (R Z7347 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2557 113),Z3817⟩,⟨⟨Z990,(R (R Z5634 u26 26) u90 90),Z990,Z990⟩,⟨Z1882,(R Z7569 u94 94),Z1882,Z1882⟩,(R u127 (R u87 Z2833 87) 127),Z4270⟩⟩,⟨⟨⟨Z141,(R Z4810 u124 124),Z141,Z141⟩,⟨(R u87 Z1184 87),(R (R Z6766 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3319⟩,⟨⟨Z363,(R Z5048 u124 124),Z363,Z363⟩,⟨Z1407,(R (R Z7294 u16 16) u80 80),Z1407,Z1407⟩,(R Z2456 u64 64),Z3618⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5439 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2628,Z3861⟩,⟨⟨Z1007,(R Z5699 u124 124),Z1007,Z1007⟩,⟨(R Z1939 u102 102),Z7646,(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2867,(R (R Z4428 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,(R Z5792 u102 102),Z1036,Z1036⟩,⟨(R Z2047 u111 111),Z7682,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨Z186,(R Z4878 u102 102),Z186,Z186⟩,⟨Z1215,Z6814,Z1215,Z1215⟩,(R u107 Z2228 107),Z3434⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5250 u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z7317 u16 16) u80 80),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2512 113),Z3688⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5598 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z7402 u94 94),Z1784,Z1784⟩,(R u49 Z2694 49),Z4056⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4592 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,(R (R Z6242 u16 16) u80 80),Z1096,Z1096⟩,⟨Z2063,(R Z7773 u94 94),Z2063,Z2063⟩,Z3067⟩,⟨⟨(R u70 Z276 70),Z4962,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1246,(R (R Z7055 u16 16) u80 80),Z1246,Z1246⟩,(R u43 Z2248 43),Z3500⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z7334 u16 16) u80 80) u94 94),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R Z933 u90 90),(R (R Z5618 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,Z7469,Z1853,Z1853⟩,(R u126 Z2775 126),Z4206⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4712 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1137 70),(R Z6458 u94 94),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2094,Z7837,Z2094,Z2094⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z333,Z4997,Z333,Z333⟩,⟨Z1382,(R Z7138 u94 94),Z1382,Z1382⟩,(R u45 Z2312 45),Z3574⟩,⟨⟨(R Z613 u80 80),(R (R Z5394 u102 102) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u49 Z2578 49),Z3827⟩,⟨⟨Z994,(R (R Z5643 u26 26) u90 90),Z994,Z994⟩,⟨Z1886,Z7591,Z1886,Z1886⟩,Z2844,Z4292⟩⟩,⟨⟨⟨Z159,(R (R Z4829 u26 26) u90 90),Z159,Z159⟩,⟨(R u87 Z1188 87),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2177,Z3328⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z5201,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1412,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1412,Z1412⟩,(R (R Z2460 u16 16) u64 64),Z3635⟩,⟨⟨(R u109 Z663 109),(R Z5451 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7372 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2648,Z3866⟩,⟨⟨Z1017,(R Z5722 u124 124),Z1017,Z1017⟩,⟨(R Z1966 u6 6),(R Z7653 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2872,(R (R Z4432 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4482 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z5804 u124 124),Z1042,Z1042⟩,⟨Z2051,(R Z7739 u94 94),Z2051,Z2051⟩,Z2960⟩,⟨⟨Z190,Z4894,Z190,Z190⟩,⟨Z1219,(R Z6849 u94 94),Z1219,Z1219⟩,(R u107 Z2233 107),Z3460⟩,⟨⟨(R u78 Z498 78),Z5261,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,(R (R Z7322 u16 16) u80 80),Z1467,Z1467⟩,(R u113 Z2516 113),Z3712⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5602 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,Z7417,Z1807,Z1807⟩,(R u113 Z2719 113),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4608,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1102,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1102,Z1102⟩,⟨Z2067,(R Z7782 u94 94),Z2067,Z2067⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4981 u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1278 u26 26),(R (R (R Z7059 u16 16) u80 80) u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u43 Z2252 43),Z3519⟩,⟨⟨Z565,(R (R Z5348 u26 26) u90 90),Z565,Z565⟩,⟨Z1575,(R (R Z7338 u16 16) u80 80),Z1575,Z1575⟩,(R u113 Z2549 113),Z3793⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,Z7479,Z1863,Z1863⟩,(R Z2810 u23 23),Z4220⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1176 87),(R Z6578 u94 94),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R Z2098 u102 102),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u87 Z340 87),Z5024,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1387,(R Z7166 u64 64),Z1387,Z1387⟩,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z3599⟩,⟨⟨(R Z617 u80 80),Z5408,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1626,(R (R Z7358 u16 16) u80 80),Z1626,Z1626⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨Z999,Z5657,Z999,Z999⟩,⟨Z1890,(R Z7601 u94 94),Z1890,Z1890⟩,Z2852,(R (R Z4319 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4833 u26 26) u90 90),Z166,Z166⟩,⟨(R u87 Z1192 87),(R (R Z6777 u16 16) u80 80),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R Z2202 u110 110),Z3352⟩,⟨⟨(R u70 Z391 70),Z5213,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1420,(R (R Z7302 u16 16) u80 80),Z1420,Z1420⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3644⟩,⟨⟨Z724,Z5494,Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7383 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2667,Z3976⟩,⟨⟨Z1023,Z5734,Z1023,Z1023⟩,⟨Z2006,(R Z7657 u94 94),Z2006,Z2006⟩,Z2877,(R (R (R Z4440 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,(R Z5828 u102 102),Z1067,Z1067⟩,⟨Z2055,Z7755,Z2055,Z2055⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u1 Z206 1),(R Z4929 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1224 u23 23),(R Z6853 u94 94),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u107 Z2240 107),Z3467⟩,⟨⟨(R u43 Z519 43),(R Z5287 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1473,(R (R Z7326 u16 16) u80 80),Z1473,Z1473⟩,(R u113 Z2520 113),Z3724⟩,⟨⟨(R Z905 u26 26),(R (R Z5608 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1828 107),Z7430,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2734,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4632 u102 102),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1110,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1110,Z1110⟩,⟨Z2080,(R Z7789 u94 94),Z2080,Z2080⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z305,(R (R Z4985 u26 26) u90 90),Z305,Z305⟩,⟨(R Z1301 u90 90),Z7069,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 Z2273 107),Z3545⟩,⟨⟨(R Z588 u16 16),Z5366,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 Z1605 127),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2553 113),Z3810⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,(R Z7533 u94 94),Z1875,Z1875⟩,(R u127 (R u87 Z2822 87) 127),Z4236⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4786 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1180 87),(R Z6739 u94 94),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u127 Z3298 127)⟩,⟨⟨Z348,(R Z5039 u124 124),Z348,Z348⟩,⟨Z1394,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1394,Z1394⟩,(R u45 (R u43 Z2383 43) 45),Z3614⟩,⟨⟨(R u45 Z634 45),(R (R Z5434 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1647 u64 64),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2612 113),Z3854⟩,⟨⟨Z1003,(R Z5682 u102 102),Z1003,Z1003⟩,⟨(R u45 Z1904 45),Z7618,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2861 u64 64),(R Z4360 u124 124)⟩⟩,⟨⟨⟨Z175,Z4850,Z175,Z175⟩,⟨(R u87 Z1196 87),Z6786,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2212 43),Z3392⟩,⟨⟨(R u1 Z414 1),(R (R Z5235 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R (R Z7307 u16 16) u80 80),Z1430,Z1430⟩,(R u49 Z2499 49),Z3671⟩,⟨⟨(R Z749 u16 16),(R (R Z5587 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1754,Z1754⟩,(R Z2676 u124 124),(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1027,(R Z5761 u102 102),Z1027,Z1027⟩,⟨Z2020,Z7668,Z2020,Z2020⟩,Z2882,(R (R Z4452 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,(R Z5789 u102 102),Z1032,Z1032⟩,⟨(R Z2043 u111 111),Z7678,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u49 Z2902 49)⟩,⟨⟨Z183,Z4872,Z183,Z183⟩,⟨Z1201,Z6811,Z1201,Z1201⟩,(R u43 Z2224 43),Z3417⟩,⟨⟨Z459,(R (R Z5242 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1460 u90 90),(R (R Z7314 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2509 113),Z3683⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5593 u26 26) u90 90),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1780 u102 102),(R (R Z7392 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u49 Z2682 49),Z4032⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4542 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1083 87),(R Z5854 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2060,(R Z7765 u64 64),Z2060,Z2060⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z233 65),Z4955,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1232 87),Z6874,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u43 Z2245 43),Z3495⟩,⟨⟨(R u107 Z547 107),(R (R Z5341 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1517 u94 94) u125 125),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,(R u49 Z2526 49),Z3759⟩,⟨⟨(R Z930 u90 90),(R (R Z5613 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1847,(R Z7457 u94 94),Z1847,Z1847⟩,(R u126 Z2762 126),Z4196⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4684 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z6314 u94 94),Z1128,Z1128⟩,⟨Z2085,Z7833,Z2085,Z2085⟩,(R u127 Z3242 127)⟩,⟨⟨Z330,Z4992,Z330,Z330⟩,⟨Z1360,(R Z7098 u94 94),Z1360,Z1360⟩,(R u45 Z2299 45),Z3557⟩,⟨⟨Z607,Z5377,Z607,Z607⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (R Z7348 u16 16) u80 80),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,(R u113 Z2558 113),Z3818⟩,⟨⟨Z991,(R (R (R Z5635 u26 26) u90 90) u124 124),Z991,Z991⟩,⟨Z1883,Z7572,Z1883,Z1883⟩,Z2840,Z4274⟩⟩,⟨⟨⟨Z146,(R (R Z4826 u26 26) u90 90),Z146,Z146⟩,⟨(R u87 Z1185 87),(R (R Z6767 u16 16) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2155,Z3322⟩,⟨⟨Z372,Z5197,Z372,Z372⟩,⟨Z1408,(R (R Z7295 u16 16) u80 80),Z1408,Z1408⟩,(R Z2457 u16 16),Z3619⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2645,Z3862⟩,⟨⟨Z1008,Z5718,Z1008,Z1008⟩,⟨Z1955,Z7647,Z1955,Z1955⟩,Z2868,(R (R Z4429 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5797,Z1038,Z1038⟩,⟨(R Z2048 u111 111),(R Z7699 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2942 u125 125)⟩,⟨⟨Z187,(R Z4879 u102 102),Z187,Z187⟩,⟨Z1216,(R Z6820 u94 94),Z1216,Z1216⟩,(R u107 Z2229 107),Z3436⟩,⟨⟨(R u78 Z486 78),Z5253,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1464 u124 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2513 113),Z3691⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5599 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z7411,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2708 113),Z4060⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4600,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1097,(R (R Z6246 u16 16) u80 80),Z1097,Z1097⟩,⟨Z2064,(R Z7776 u94 94),Z2064,Z2064⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4963 u124 124),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1253,(R (R Z7056 u16 16) u80 80),Z1253,Z1253⟩,(R u43 Z2249 43),Z3501⟩,⟨⟨(R u107 Z556 107),(R (R Z5345 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z7335 u16 16) u80 80),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R Z934 u90 90),(R (R Z5619 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,Z7470,Z1856,Z1856⟩,(R u126 Z2778 126),Z4208⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4736,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1140 70),Z6470,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2095,(R Z7839 u64 64),Z2095,Z2095⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u87 Z334 87),Z4998,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1383,(R Z7139 u94 94),Z1383,Z1383⟩,(R u109 Z2322 109),Z3575⟩,⟨⟨(R Z614 u80 80),Z5397,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 Z1617 127),(R (R Z7354 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2579 49),Z3828⟩,⟨⟨Z995,(R (R (R Z5644 u26 26) u90 90) u124 124),Z995,Z995⟩,⟨Z1887,(R Z7598 u94 94),Z1887,Z1887⟩,Z2846,Z4296⟩⟩,⟨⟨⟨Z160,(R (R (R Z4830 u26 26) u90 90) u102 102),Z160,Z160⟩,⟨(R u87 Z1189 87),(R (R Z6773 u16 16) u80 80),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2178,Z3337⟩,⟨⟨(R u70 Z380 70),(R (R Z5209 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1413,(R (R Z7299 u16 16) u80 80),Z1413,Z1413⟩,(R (R Z2482 u110 110) u111 111),Z3637⟩,⟨⟨(R u109 Z664 109),Z5460,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7377 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2651,Z3868⟩,⟨⟨Z1018,(R Z5728 u102 102),Z1018,Z1018⟩,⟨(R Z1967 u6 6),(R Z7654 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2873,(R (R Z4434 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4484 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),Z5807,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2052,Z7742,Z2052,Z2052⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z192,Z4922,Z192,Z192⟩,⟨Z1220,(R Z6850 u94 94),Z1220,Z1220⟩,(R u107 Z2234 107),Z3463⟩,⟨⟨(R u78 Z503 78),(R Z5265 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1468,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1468,Z1468⟩,(R u113 Z2517 113),Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5603 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z7418,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2720 113),Z4074⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4612 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R (R Z6270 u16 16) u80 80),Z1104,Z1104⟩,⟨Z2068,(R Z7783 u94 94),Z2068,Z2068⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4982 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1279 u26 26),(R (R Z7062 u16 16) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2269 107),Z3521⟩,⟨⟨Z579,(R (R (R Z5349 u26 26) u90 90) u124 124),Z579,Z579⟩,⟨Z1578,(R (R Z7339 u16 16) u80 80),Z1578,Z1578⟩,(R u113 Z2550 113),Z3794⟩,⟨⟨(R u87 Z967 87),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1867,Z7480,Z1867,Z1867⟩,(R u127 Z2815 127),(R Z4222 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4771 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1177 87),(R Z6586 u94 94),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R Z2099 u102 102),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u87 Z342 87),(R Z5026 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1388,(R (R Z7174 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2330 45),Z3601⟩,⟨⟨Z618,(R (R Z5431 u26 26) u90 90),Z618,Z618⟩,⟨Z1627,(R (R Z7359 u16 16) u80 80),Z1627,Z1627⟩,(R u113 Z2603 113),Z3843⟩,⟨⟨Z1000,Z5658,Z1000,Z1000⟩,⟨(R u45 Z1892 45),Z7612,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2853,(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨Z167,(R (R Z4834 u26 26) u90 90),Z167,Z167⟩,⟨(R u87 Z1193 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R Z2203 u110 110),Z3357⟩,⟨⟨(R u70 Z392 70),Z5215,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1421,(R (R Z7303 u16 16) u80 80),Z1421,Z1421⟩,(R u49 Z2491 49),Z3653⟩,⟨⟨(R Z746 u16 16),(R Z5496 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R Z7384 u16 16) u80 80),Z1731,Z1731⟩,Z2670,Z3982⟩,⟨⟨Z1024,Z5738,Z1024,Z1024⟩,⟨Z2015,(R Z7658 u94 94),Z2015,Z2015⟩,Z2878,(R (R Z4444 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4504 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),(R (R Z5829 u102 102) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2056,Z7757,Z2056,Z2056⟩,Z2999⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4939 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1225 u23 23),Z6863,(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R (R u107 Z2241 107) u111 111),Z3488⟩,⟨⟨(R u43 Z522 43),(R Z5288 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R (R Z7327 u16 16) u80 80),Z1477,Z1477⟩,(R u113 Z2521 113),Z3733⟩,⟨⟨Z906,(R (R (R Z5609 u26 26) u90 90) u102 102),Z906,Z906⟩,⟨Z1833,Z7447,Z1833,Z1833⟩,Z2750,Z4108⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4636 u102 102),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1113,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1113,Z1113⟩,⟨Z2081,Z7803,Z2081,Z2081⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z309,(R (R Z4986 u26 26) u90 90),Z309,Z309⟩,⟨(R Z1302 u90 90),(R Z7073 u94 94),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2275 107),Z3546⟩,⟨⟨(R Z590 u16 16),Z5368,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R Z7343 u16 16) u80 80),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u113 Z2554 113),Z3813⟩,⟨⟨(R u87 Z981 87),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R Z7535 u94 94),Z1876,Z1876⟩,(R u87 Z2823 87),Z4240⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4790,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1181 87),(R Z6747 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u126 Z3304 126)⟩,⟨⟨Z353,Z5042,Z353,Z353⟩,⟨Z1395,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1395,Z1395⟩,(R u45 (R u43 Z2393 43) 45),Z3615⟩,⟨⟨(R u45 Z637 45),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2614 113),Z3858⟩,⟨⟨Z1004,(R (R Z5684 u102 102) u124 124),Z1004,Z1004⟩,⟨(R u45 Z1905 45),Z7619,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2864 u64 64),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R Z4851 u102 102),Z176,Z176⟩,⟨(R u87 Z1197 87),Z6788,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2213 43),Z3395⟩,⟨⟨(R u65 Z434 65),(R (R Z5236 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,(R (R Z7308 u16 16) u80 80),Z1431,Z1431⟩,(R u49 Z2505 49),Z3672⟩,⟨⟨Z750,(R (R Z5588 u26 26) u90 90),Z750,Z750⟩,⟨Z1755,(R (R Z7388 u16 16) u80 80),Z1755,Z1755⟩,Z2677,Z4004⟩,⟨⟨Z1028,(R Z5762 u102 102),Z1028,Z1028⟩,⟨Z2021,Z7673,Z2021,Z2021⟩,Z2883,(R (R Z4453 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1033,(R Z5790 u102 102),Z1033,Z1033⟩,⟨(R Z2044 u111 111),Z7679,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u113 Z2921 113)⟩,⟨⟨Z184,(R Z4873 u124 124),Z184,Z184⟩,⟨Z1212,Z6812,Z1212,Z1212⟩,(R u43 Z2225 43),Z3418⟩,⟨⟨Z463,(R (R Z5243 u26 26) u90 90),Z463,Z463⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z7315 u16 16) u80 80),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2510 113),Z3684⟩,⟨⟨(R Z776 u111 111),(R (R Z5594 u26 26) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1781,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1781,Z1781⟩,(R u49 Z2687 49),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4544 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,(R (R Z6234 u16 16) u80 80),Z1093,Z1093⟩,⟨Z2061,(R Z7767 u64 64),Z2061,Z2061⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u65 Z239 65),(R Z4958 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1233 87),(R Z6877 u64 64),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u43 Z2246 43),Z3496⟩,⟨⟨(R u107 Z548 107),(R (R Z5342 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1518 u125 125),(R (R Z7332 u16 16) u80 80),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u49 Z2527 49),Z3760⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5614 u26 26) u90 90) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,(R Z7458 u94 94),Z1849,Z1849⟩,(R u126 Z2769 126),(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z4696,Z88,Z88⟩,⟨(R u70 Z1131 70),Z6334,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2092,Z7834,Z2092,Z2092⟩,(R u127 Z3244 127)⟩,⟨⟨Z331,Z4993,Z331,Z331⟩,⟨Z1365,Z7103,Z1365,Z1365⟩,(R u45 Z2301 45),Z3560⟩,⟨⟨Z611,Z5378,Z611,Z611⟩,⟨(R u127 Z1614 127),(R (R Z7349 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z2575,Z3823⟩,⟨⟨Z992,(R (R Z5638 u26 26) u90 90),Z992,Z992⟩,⟨Z1884,Z7574,Z1884,Z1884⟩,Z2841,Z4280⟩⟩,⟨⟨⟨Z152,(R (R Z4827 u26 26) u90 90),Z152,Z152⟩,⟨(R u87 Z1186 87),(R (R Z6768 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2175,Z3326⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z5198,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1410,(R (R Z7296 u16 16) u80 80),Z1410,Z1410⟩,(R (R Z2458 u16 16) u64 64),Z3620⟩,⟨⟨(R u109 Z659 109),(R Z5446 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2646,Z3863⟩,⟨⟨Z1009,Z5720,Z1009,Z1009⟩,⟨Z1964,Z7648,Z1964,Z1964⟩,Z2869,(R (R Z4430 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4476,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z5798,Z1040,Z1040⟩,⟨Z2049,(R Z7735 u94 94),Z2049,Z2049⟩,Z2946⟩,⟨⟨Z188,Z4884,Z188,Z188⟩,⟨Z1217,Z6822,Z1217,Z1217⟩,(R u107 Z2230 107),Z3437⟩,⟨⟨(R u78 Z492 78),(R Z5255 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7320 u16 16) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2514 113),Z3707⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1801 43),(R Z7414 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2713 113),Z4064⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,(R (R Z6250 u16 16) u80 80),Z1099,Z1099⟩,⟨Z2065,(R Z7777 u94 94),Z2065,Z2065⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4979 u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1254,(R (R Z7057 u16 16) u80 80),Z1254,Z1254⟩,(R u43 Z2250 43),Z3506⟩,⟨⟨(R u107 Z557 107),(R (R Z5346 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,(R (R Z7336 u16 16) u80 80),Z1572,Z1572⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨Z936,(R (R Z5620 u26 26) u90 90),Z936,Z936⟩,⟨Z1858,Z7474,Z1858,Z1858⟩,(R Z2783 u102 102),Z4212⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4738 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u94 94),Z6478,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2096 u102 102),Z7843,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z335,Z5008,Z335,Z335⟩,⟨Z1384,(R Z7141 u94 94),Z1384,Z1384⟩,(R u109 Z2324 109),Z3578⟩,⟨⟨Z615,Z5398,Z615,Z615⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R Z7356 u16 16) u80 80),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u49 Z2588 49),Z3829⟩,⟨⟨Z996,(R (R (R Z5647 u26 26) u90 90) u124 124),Z996,Z996⟩,⟨Z1888,(R Z7599 u94 94),Z1888,Z1888⟩,Z2847,(R (R Z4317 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4831 u26 26) u90 90),Z161,Z161⟩,⟨(R u87 Z1190 87),(R (R Z6774 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2195,Z3339⟩,⟨⟨(R u70 Z382 70),Z5210,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1418,(R (R Z7300 u16 16) u80 80),Z1418,Z1418⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3639⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5484 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7379 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2652,Z3875⟩,⟨⟨Z1020,(R (R Z5729 u102 102) u124 124),Z1020,Z1020⟩,⟨(R Z1969 u6 6),(R Z7655 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2874,(R (R Z4436 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),(R Z5818 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2053,(R Z7747 u64 64),Z2053,Z2053⟩,(R u126 Z2978 126)⟩,⟨⟨Z193,(R (R Z4924 u26 26) u90 90),Z193,Z193⟩,⟨Z1221,(R Z6851 u94 94),Z1221,Z1221⟩,(R u107 Z2238 107),Z3464⟩,⟨⟨(R Z509 u90 90),Z5272,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1471,(R (R Z7324 u16 16) u80 80),Z1471,Z1471⟩,(R u113 Z2518 113),Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5604 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z7419,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4626 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z6274 u16 16) u80 80),Z1106,Z1106⟩,⟨Z2069,(R Z7784 u94 94),Z2069,Z2069⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R (R Z4983 u26 26) u90 90) u102 102),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1292,(R (R Z7063 u16 16) u80 80),Z1292,Z1292⟩,(R u107 Z2270 107),Z3524⟩,⟨⟨(R Z586 u16 16),Z5353,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1584,(R (R Z7340 u16 16) u80 80),Z1584,Z1584⟩,(R u113 Z2551 113),Z3799⟩,⟨⟨(R u87 Z968 87),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1870,Z7483,Z1870,Z1870⟩,(R u127 Z2818 127),(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4779,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),Z6606,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2100,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u87 Z343 87),(R (R Z5033 u102 102) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1389,(R (R Z7175 u16 16) u80 80),Z1389,Z1389⟩,(R u45 Z2331 45),Z3602⟩,⟨⟨(R u45 Z631 45),(R (R Z5432 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1630,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1630,Z1630⟩,(R u113 Z2604 113),Z3847⟩,⟨⟨Z1001,(R Z5660 u124 124),Z1001,Z1001⟩,⟨(R u45 Z1898 45),Z7613,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2856,Z4336⟩⟩,⟨⟨⟨Z172,(R (R (R Z4835 u26 26) u90 90) u124 124),Z172,Z172⟩,⟨(R u87 Z1194 87),Z6780,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R Z2204 u110 110),Z3359⟩,⟨⟨(R u70 Z395 70),Z5218,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1422,(R (R Z7304 u16 16) u80 80),Z1422,Z1422⟩,(R u49 Z2492 49),Z3654⟩,⟨⟨(R Z747 u16 16),Z5499,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R (R Z7385 u16 16) u80 80),Z1742,Z1742⟩,Z2673,Z3984⟩,⟨⟨Z1025,Z5743,Z1025,Z1025⟩,⟨Z2017,Z7661,Z2017,Z2017⟩,Z2879,(R (R Z4446 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4518,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1071 87),Z5838,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2057,(R Z7758 u64 64),Z2057,Z2057⟩,(R u43 Z3009 43)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4942,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1228 87),Z6865,(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2242,Z3489⟩,⟨⟨(R u43 Z531 43),(R (R Z5289 u102 102) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z7328 u16 16) u80 80),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,(R u49 Z2523 49),Z3735⟩,⟨⟨(R Z907 u26 26),(R (R Z5610 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,(R Z7454 u94 94),Z1837,Z1837⟩,(R Z2756 u62 62),(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1124 70),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2082,Z7818,Z2082,Z2082⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z315,(R (R Z4987 u26 26) u90 90),Z315,Z315⟩,⟨(R Z1304 u90 90),Z7077,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2277 107),Z3550⟩,⟨⟨(R Z591 u16 16),(R Z5374 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u127 Z1608 127),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u113 Z2555 113),Z3814⟩,⟨⟨Z986,(R (R Z5632 u26 26) u90 90),Z986,Z986⟩,⟨Z1879,(R Z7536 u94 94),Z1879,Z1879⟩,(R u127 (R u87 Z2828 87) 127),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4800 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),(R (R Z6764 u16 16) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u126 Z3306 126)⟩,⟨⟨Z359,Z5043,Z359,Z359⟩,⟨Z1400,(R Z7229 u94 94),Z1400,Z1400⟩,(R u45 (R u43 Z2395 43) 45),Z3616⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5437 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2616 113),Z3859⟩,⟨⟨Z1005,Z5693,Z1005,Z1005⟩,⟨(R u109 Z1931 109),Z7623,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2865 u64 64),(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z177,(R Z4868 u102 102),Z177,Z177⟩,⟨(R u87 Z1198 87),Z6789,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2214 43),Z3397⟩,⟨⟨(R u65 Z440 65),(R (R Z5237 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,(R (R Z7310 u16 16) u80 80),Z1432,Z1432⟩,(R u113 Z2506 113),Z3677⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5589 u26 26) u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1771,(R (R Z7389 u16 16) u80 80),Z1771,Z1771⟩,(R Z2678 u124 124),Z4016⟩,⟨⟨Z1029,(R Z5763 u102 102),Z1029,Z1029⟩,⟨Z2025,Z7674,Z2025,Z2025⟩,Z2886,(R (R Z4454 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19623 ok19623)
