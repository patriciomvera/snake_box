import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s13952 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17181032462) (lf 90117) (lf 90117)) (lf 106114751766697) (lf 8855486620552901755048) (lf 900827140340645946)) (node (node (lf 95117487743109) (lf 8707908152260916215888) (lf 95117487743109) (lf 95117487743109)) (lf 1531963) (lf 974903) (lf 109960827469896)) (node (lf 972878684850651272) (lf 57729259970569) (lf 3244349) (lf 8855301933377975222302)) (node (lf 128104447402121) (lf 8120901705) (lf 1597584) (lf 100063880413238))) (node (node (node (lf 9463472261) (lf 104465953177656) (lf 9463472261) (lf 9463472261)) (lf 12416491669) (lf 130307833233580) (lf 927851487487967304)) (node (lf 10671480971) (lf 4228341815) (lf 9445854496202495295672) (lf 94568201322520)) (node (lf 303139) (lf 42336231399437) (lf 3408225) (lf 1116979577328959518)) (node (lf 129205167038635) (lf 1892581) (lf 1116999920173121560) (lf 1116998268757835840))) (node (node (node (lf 11208417415) (lf 17181573200) (lf 11208417415) (lf 11208417415)) (lf 9076653869361651925142) (lf 62129856913489) (lf 136352529055820)) (node (lf 10134659219) (lf 35738356260913) (lf 17249009856) (lf 900803496679899160)) (node (lf 1368103) (lf 130855776862350) (lf 3252619) (lf 12483657786)) (node (lf 1062946280693858444) (lf 7315693605) (lf 1116999920575774750) (lf 1117002667073142856))) (node (node (node (lf 110512261243017) (lf 1153022671085568042) (lf 110512261243017) (lf 110512261243017)) (lf 16711622839) (lf 132506789224625) (lf 86871083057182)) (node (lf 12282175639) (lf 565315) (lf 3490079) (lf 7084369466302363254814)) (node (lf 57727649128487) (lf 729159) (lf 3473791) (lf 11543740512)) (node (lf 855780697633505422) (lf 7449927719) (lf 1409091) (lf 114358336749576)))) (node (node (node (node (lf 1597573) (lf 17181229094) (lf 1597573) (lf 1597573)) (lf 106114751733905) (lf 1925227) (lf 107214866743354)) (node (node (lf 43432789794827) (lf 1153051262549065832) (lf 43432789794827) (lf 43432789794827)) (lf 12752216242) (lf 16577781943) (lf 16107307120)) (node (lf 1212556) (lf 128107132035269) (lf 3547567) (lf 900806793335734302)) (node (lf 128105521160329) (lf 16711884953) (lf 13087408252) (lf 109963645616186))) (node (node (node (lf 11074117765) (lf 12751192124) (lf 11074117765) (lf 11074117765)) (lf 134152768077988) (lf 7584211023) (lf 109964249792584)) (node (lf 7600770206283894702214) (lf 12953575611) (lf 68727329366077) (lf 9150404799263056248856)) (node (lf 1351843) (lf 12249124497688531337228) (lf 3514795) (lf 102265856147496)) (node (lf 97318390292645) (lf 1925351) (lf 819744752982736926) (lf 131954281152576))) (node (node (node (lf 40133852209157) (lf 17181818990) (lf 40133852209157) (lf 40133852209157)) (lf 35737953558569) (lf 62129722695729) (lf 16107462768)) (node (lf 10268876947) (lf 1441187619047702584) (lf 3293443) (lf 10201333784)) (node (lf 12282306727) (lf 62127843434573) (lf 3506553) (lf 927851485944463432)) (node (lf 12819243175) (lf 15906709733) (lf 900827139132686376) (lf 16643981388))) (node (node (node (lf 1006739467) (lf 8707800048277673082928) (lf 1006739467) (lf 1006739467)) (lf 136901614297257) (lf 16443662515) (lf 900819990696493110)) (node (lf 12282224791) (lf 1613893) (lf 3227941) (lf 819742001921966110)) (node (lf 26940786647049) (lf 974871) (lf 107214597963811) (lf 837769592691966006)) (node (lf 1450033) (lf 9076870068535266164902) (lf 131954482970736) (lf 8560027915313891016712)))) (node (node (node (node (lf 7158066364012550996100) (lf 11811651632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550856883) (lf 16040960235) (lf 900827140743299136)) (node (lf 9731956875) (lf 173731159187514) (lf 13872496543863466033208) (lf 7084261376612771282968)) (node (lf 1288063580369010702) (lf 8560262142083443769540) (lf 3391821) (lf 113260301500446)) (node (lf 8560118009301034107016) (lf 1007643) (lf 878304192119652376) (lf 102261024456762))) (node (node (node (lf 13221798021) (lf 114361960628286) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 16175194343) (lf 109964250021960)) (node (lf 114908697043081) (lf 12953575583) (lf 210014909153390) (lf 9150422813661565763608)) (node (lf 1315073083908046852) (lf 12322920481182758551622) (lf 3228003) (lf 11275075624)) (node (lf 130303739125925) (lf 1990851) (lf 900827138461597726) (lf 105561438552128))) (node (node (node (lf 110510650499207) (lf 8560036937906308562980) (lf 110510650499207) (lf 110510650499207)) (lf 66524279136281) (lf 141303419363565) (lf 131954482479200)) (node (lf 1253525) (lf 141300197695665) (lf 3162383) (lf 1116976278525444120)) (node (lf 8486322021408760414342) (lf 53331750395977) (lf 3391869) (lf 1409100)) (node (lf 16040583345) (lf 16443613413) (lf 1080971124227833896) (lf 16107044960))) (node (node (node (lf 11476770955) (lf 1153049059767681072) (lf 11476770955) (lf 11476770955)) (lf 16711688377) (lf 1675405039932162148) (lf 1116992772810670134)) (node (lf 84628054252196339615170568) (lf 1026930679425286276) (lf 3162411) (lf 837756398552432670)) (node (lf 57727112224777) (lf 1777815) (lf 107213659177000) (lf 9150449851752004452406)) (node (lf 12953460909) (lf 62129453998121) (lf 878307492667850806) (lf 8560081958509419560968)))) (node (node (node (node (lf 2483101701) (lf 130853695766576) (lf 2483101701) (lf 2483101701)) (lf 8929061901273685835922) (lf 132507057873069) (lf 1080971125838446656)) (node (lf 113809185431687) (lf 4362592315) (lf 9445854497302812360920) (lf 9150296712871999160344)) (node (lf 12751986838) (lf 8560262142083443769480) (lf 3424599) (lf 1116979577060327454)) (node (lf 10994736881380117200906) (lf 23623114840) (lf 107212584878104) (lf 102262903668794))) (node (node (node (lf 9597689991) (lf 127557308317776) (lf 9597689991) (lf 9597689991)) (lf 105015777091751) (lf 1974385) (lf 622659)) (node (lf 936845489248256140) (lf 12819292319) (lf 1720442135784570942) (lf 864774697781821464)) (node (lf 11611218085) (lf 130855844044998) (lf 3342701) (lf 100067101474870)) (node (lf 792728653582860428) (lf 7315726437) (lf 107212987695134) (lf 13422395464))) (node (node (node (lf 92918464454789) (lf 8560118002699601379364) (lf 92918464454789) (lf 92918464454789)) (lf 66524279021593) (lf 132507057856721) (lf 10201727000)) (node (lf 3691241495) (lf 140750441922736) (lf 3424537) (lf 92369580261406)) (node (lf 22542605918217) (lf 114912858284177) (lf 3359103) (lf 1409120)) (node (lf 12819193999) (lf 16443547813) (lf 13087637580) (lf 16107143280))) (node (node (node (lf 147335430619140) (lf 140753058463804) (lf 147335430619140) (lf 147335430619140)) (lf 136902151184553) (lf 991351) (lf 1080966174814896186)) (node (lf 972861642219094152) (lf 13893181639) (lf 3195187) (lf 864777994974527518)) (node (lf 92919941079177) (lf 135254427353238) (lf 107215269789760) (lf 12214435894)) (node (lf 16174686377) (lf 136905372803273) (lf 107214598307894) (lf 17181016076))))) (node (node (node (node (node (lf 90119) (lf 114360215797796) (lf 90119) (lf 90119)) (lf 106114751766673) (lf 9150634525732254580904) (lf 107214866579514)) (node (node (lf 11611021453) (lf 8781695128555888640080) (lf 11611021453) (lf 11611021453)) (lf 34638710399019) (lf 16712130803) (lf 1179724)) (node (lf 2080595987) (lf 99135754527527676485877828) (lf 3375425) (lf 9150449838557864919070)) (node (lf 97318121808009) (lf 8120901657) (lf 13087408224) (lf 1116992771468492854))) (node (node (node (lf 10000343173) (lf 114361557975096) (lf 10000343173) (lf 10000343173)) (lf 16443187349) (lf 131957302001836) (lf 13422362659)) (node (lf 13892706443) (lf 4228341791) (lf 1024123) (lf 7084369463003828371480)) (node (lf 319523) (lf 59928551661581) (lf 3440993) (lf 11544100904)) (node (lf 12550758539) (lf 1925349) (lf 107212585271320) (lf 927847082797678656))) (node (node (node (lf 13356032135) (lf 17181769832) (lf 13356032135) (lf 13356032135)) (lf 9076626847213796245654) (lf 62129856913457) (lf 13826023502)) (node (lf 97866602414227) (lf 35738356228145) (lf 17248944320) (lf 10201169944)) (node (lf 10846928731713944436742) (lf 1712209) (lf 3375481) (lf 102266124894266)) (node (lf 11879669927) (lf 7852564549) (lf 107212987924510) (lf 13825065036))) (node (node (node (lf 6198790635083801870468) (lf 8560118009296671146032) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106115288719513) (lf 8892402629997261095088) (lf 1116979578671136798)) (node (lf 10671546515) (lf 581699) (lf 3522847) (lf 7379517371482252951582)) (node (lf 57728185999399) (lf 974937) (lf 3506559) (lf 7084387493895012302902)) (node (lf 1071953479747289230) (lf 16040927463) (lf 1597612) (lf 17180983304)))) (node (node (node (node (lf 1597575) (lf 114360618450986) (lf 1597575) (lf 1597575)) (lf 132504104607889) (lf 7449976939) (lf 1080971125435793466)) (node (lf 43432789794823) (lf 12752216234) (lf 1117028513516142774) (lf 16644178040)) (node (lf 1302559) (lf 114912455598217) (lf 3227973) (lf 900806795214782494)) (node (lf 6789194545579406164104) (lf 679963) (lf 878288798956634136) (lf 9150485882748046737466))) (node (node (node (lf 13221601413) (lf 13959299132) (lf 13221601413) (lf 13221601413)) (lf 134152768077972) (lf 7449960527) (lf 1080973874818842696)) (node (lf 79724190736521) (lf 106115691405471) (lf 1711436586065756268) (lf 819738703387082776)) (node (lf 1368227) (lf 1695823) (lf 3539297) (lf 837761896110571560)) (node (lf 97318390292621) (lf 1892547) (lf 878301993499017246) (lf 136352327729216))) (node (node (node (lf 40134926082057) (lf 17181868148) (lf 40134926082057) (lf 40134926082057)) (lf 35737953558553) (lf 62129722499121) (lf 16107724912)) (node (lf 10268876947) (lf 1441187619047702576) (lf 3350935) (lf 131951596797976)) (node (lf 11342766215) (lf 53331750412361) (lf 3187075) (lf 13423181896)) (node (lf 11879637135) (lf 16443580645) (lf 107213658619944) (lf 1015884))) (node (node (node (lf 2885787659) (lf 8781587024572645507120) (lf 2885787659) (lf 2885787659)) (lf 136901614297241) (lf 135256306770098) (lf 12214992950)) (node (lf 1253401) (lf 55530505183301) (lf 3326245) (lf 7084387480700872769566)) (node (lf 57727649128485) (lf 12618104419557378146326) (lf 107214866432035) (lf 837769594571014198)) (node (lf 1369155863667154984) (lf 1908841) (lf 136352529481848) (lf 6494001586253917896712)))) (node (node (node (node (lf 1089541) (lf 104465416306736) (lf 1089541) (lf 1089541)) (lf 12282388627) (lf 15906726059) (lf 107215269232704)) (node (lf 113809185431691) (lf 1564735) (lf 13872496543862660726840) (lf 7379409281792660979736)) (node (lf 1288063580368977934) (lf 7969930299079227113608) (lf 3359055) (lf 10603986974)) (node (lf 1342104577679573002) (lf 1558312546783019034) (lf 878307490654584856) (lf 12483035194))) (node (node (node (lf 1006706695) (lf 17181425726) (lf 1006706695) (lf 1006706695)) (lf 34638441930791) (lf 16175194319) (lf 113262784528460)) (node (lf 114910844559497) (lf 12819325111) (lf 210014909153342) (lf 837753101896597528)) (node (lf 1315106069458231330) (lf 12322785372643846045710) (lf 3309923) (lf 11275305000)) (node (lf 130303739125901) (lf 1597603) (lf 107212987531294) (lf 9150666030031676768320))) (node (node (node (lf 92919001325703) (lf 6789194542823244169252) (lf 92919001325703) (lf 92919001325703)) (lf 35737953443865) (lf 132507192107217) (lf 136352529055840)) (node (lf 1220741) (lf 106115624272048) (lf 3244303) (lf 83571205996568)) (node (lf 1384489) (lf 62127843418185) (lf 3416479) (lf 11543511116)) (node (lf 16040468623) (lf 15906676933) (lf 1116999921246863400) (lf 16643981408))) (node (node (node (lf 11476787339) (lf 8781713125362212110384) (lf 11476787339) (lf 11476787339)) (lf 12416524441) (lf 16712114419) (lf 100065222819894)) (node (lf 10330573028832560988168) (lf 125357547602052) (lf 3195179) (lf 8855274911780210950174)) (node (lf 57728186064937) (lf 2023623) (lf 13087637648) (lf 864791192335286326)) (node (lf 11879686289) (lf 66527500509225) (lf 900827140072210486) (lf 1153018270757289992)))) (node (node (node (node (lf 2483134469) (lf 17181311024) (lf 2483134469) (lf 2483134469)) (lf 12416606373) (lf 132507057823917) (lf 1116999922857476160)) (node (lf 10671497359) (lf 4362592311) (lf 9445854497302812360888) (lf 92369177608216)) (node (lf 12751986830) (lf 8560262142083443753096) (lf 3391835) (lf 86869740879902)) (node (lf 12550774955) (lf 23623114832) (lf 13087473688) (lf 109964048269376))) (node (node (node (lf 11208302727) (lf 129756331606096) (lf 11208302727) (lf 11208302727)) (lf 101717107859607) (lf 62129856946281) (lf 1597516)) (node (lf 936845489248256136) (lf 864796144299327646) (lf 141303956250817) (lf 9150449835259330035736)) (node (lf 11611185285) (lf 114363102445710) (lf 3375473) (lf 12215222326)) (node (lf 1062946280693907620) (lf 7047258181) (lf 1080950779503992862) (lf 13422559304))) (node (node (node (lf 92919001391241) (lf 6789194543922755797030) (lf 92919001391241) (lf 92919001391241)) (lf 12953526455) (lf 132507057856689) (lf 83572548173848)) (node (lf 10268893331) (lf 1153027620231119024) (lf 3359007) (lf 11544018974)) (node (lf 57727112241189) (lf 132505178595473) (lf 3383707) (lf 16107536496)) (node (lf 16040583339) (lf 15369543845) (lf 113262785298510) (lf 136347764326496))) (node (node (node (lf 9731940491) (lf 8781713133058793504830) (lf 9731940491) (lf 9731940491)) (lf 136902151184537) (lf 8121147447) (lf 1116994971833925690)) (node (lf 972878684850667668) (lf 13893165191) (lf 3424567) (lf 7600923336363444011038)) (node (lf 128104447402149) (lf 6510288969) (lf 109964250185800) (lf 12214599734)) (node (lf 12953460881) (lf 136905372803241) (lf 1116999922186387510) (lf 1153022669072302092))))) (node (node (node (node (node (lf 286727) (lf 17181212708) (lf 286727) (lf 286727)) (lf 132504104607917) (lf 9150666052579047833768) (lf 13087752250)) (node (node (lf 11610988677) (lf 8781713142954398154832) (lf 11610988677) (lf 11610988677)) (lf 33539064487979) (lf 16712130791) (lf 13825605710)) (node (lf 2080595979) (lf 99135164195684672269221896) (lf 3506497) (lf 864777998195752990)) (node (lf 128104447385737) (lf 16711885001) (lf 131954482741360) (lf 105565599039546))) (node (node (node (lf 11074084997) (lf 129754720993336) (lf 11074084997) (lf 11074084997)) (lf 16443023509) (lf 1957999) (lf 13422362691)) (node (lf 10671480967) (lf 4228309023) (lf 8389615675) (lf 7379517368183718068248)) (node (lf 352291) (lf 12249124497688531386436) (lf 3473761) (lf 100066832859176)) (node (lf 15772115115) (lf 1990885) (lf 878294296917508126) (lf 927847084676726848))) (node (node (node (lf 7305658333200028598407) (lf 130857722298476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9076653869361651826838) (lf 62129856716849) (lf 113262784675918)) (node (lf 1220629) (lf 35738222010417) (lf 3162371) (lf 83569326784536)) (node (lf 10847144912192706764834) (lf 44535523156041) (lf 3424633) (lf 12886310976)) (node (lf 12819243179) (lf 7852564517) (lf 878304193193394216) (lf 786508))) (node (node (node (lf 7379454313395251101828) (lf 1153029268558086192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 136902151184567) (lf 7986913395) (lf 11275468840)) (node (lf 12282159251) (lf 1614019) (lf 3178789) (lf 100066161770526)) (node (lf 57727112241161) (lf 729111) (lf 107212987195422) (lf 837769591349788726)) (node (lf 1071961176731369614) (lf 15638257831) (lf 11543511075) (lf 6125057697579801018376)))) (node (node (node (node (lf 1597579) (lf 17181261866) (lf 1597579) (lf 1597579)) (lf 1466419) (lf 7315742763) (lf 1116999922454822970)) (node (lf 1216014781350232070) (lf 12550815914) (lf 2039929) (lf 1179772)) (node (lf 1288046537603203086) (lf 128106595131529) (lf 3424585) (lf 10603823134)) (node (lf 8560081976655523119240) (lf 1007691) (lf 107213927677976) (lf 900822188377571386))) (node (node (node (lf 11074183301) (lf 15838576700) (lf 11074183301) (lf 11074183301)) (lf 134152365310100) (lf 7449927759) (lf 1117002671837872200)) (node (lf 97316511015049) (lf 12953575607) (lf 1711436586065756220) (lf 7379535382582227583000)) (node (lf 1400995) (lf 61028197556239) (lf 3162467) (lf 105564391079976)) (node (lf 130304007577771) (lf 1990891) (lf 878304192522305566) (lf 12885917760))) (node (node (node (lf 84122371432583) (lf 6494001601647080685604) (lf 84122371432583) (lf 84122371432583)) (lf 66524816023607) (lf 62129454063665) (lf 16644595832)) (node (lf 1220755) (lf 1441187619047669808) (lf 3178765) (lf 136349643374616)) (node (lf 12282290311) (lf 62127843434569) (lf 3219847) (lf 109962706288712)) (node (lf 16040468647) (lf 15638241477) (lf 13087604776) (lf 8322285644))) (node (node (node (lf 2885804043) (lf 8707908134668730171440) (lf 2885804043) (lf 2885804043)) (lf 12953526441) (lf 2007157) (lf 100065222590518)) (node (lf 10330573011789929414664) (lf 11953940559313576148996) (lf 3162407) (lf 7379535385880762466334)) (node (lf 31338833158153) (lf 1777863) (lf 107212585435160) (lf 7600923349557583544374)) (node (lf 167133284016168) (lf 66528037642313) (lf 13087637628) (lf 8560036922513145774088)))) (node (node (node (node (lf 872488965) (lf 114361021104176) (lf 872488965) (lf 872488965)) (lf 12550824083) (lf 68727060930637) (lf 13087801408)) (node (lf 87420906365063) (lf 35738356244535) (lf 141303956283625) (lf 86871619387416)) (node (lf 10551816850382935736334) (lf 8560226109437932765320) (lf 3457359) (lf 131951999451166)) (node (lf 1342130966965346338) (lf 193520556769360) (lf 900809545872900120) (lf 131953878499386))) (node (node (node (lf 2617319431) (lf 114362363281476) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407855638) (lf 16040943823) (lf 622627)) (node (lf 792713258540826760) (lf 105015911309471) (lf 210014909087806) (lf 7600923333064909127704)) (node (lf 10773348921001831055364) (lf 12322920481182758551566) (lf 3178857) (lf 1116985074618466344)) (node (lf 97318390243469) (lf 8929278100447367282850) (lf 10940039198) (lf 1080969472007602240))) (node (node (node (lf 110511187370119) (lf 7010555471708161441828) (lf 110511187370119) (lf 110511187370119)) (lf 66524816023593) (lf 141303419363537) (lf 13087244384)) (node (lf 2080579607) (lf 1153027620231119024) (lf 3178773) (lf 1116976278794076184)) (node (lf 26940786663461) (lf 62128917192781) (lf 3506557) (lf 13825835086)) (node (lf 11476983951) (lf 15906676901) (lf 107213659013160) (lf 1015904))) (node (node (node (lf 93468018966667) (lf 1153025970560024632) (lf 93468018966667) (lf 93468018966667)) (lf 16711622809) (lf 16712114405) (lf 12483428410)) (node (lf 101715094446217) (lf 1630279) (lf 3178801) (lf 9150422816960100646942)) (node (lf 57727649128457) (lf 1630359) (lf 107214598701110) (lf 109963377180726)) (node (lf 16174686381) (lf 108807751488355205487820840) (lf 12215148598) (lf 1153022668803866632)))) (node (node (node (node (lf 4630618117) (lf 114361155321906) (lf 4630618117) (lf 4630618117)) (lf 12416606357) (lf 131957302051044) (lf 107215269625920)) (node (lf 113810124972175) (lf 4362592287) (lf 9187586568371679461560) (lf 756688308603781144)) (node (lf 104464276177038) (lf 5302231115) (lf 3318163) (lf 9150666011339979096094)) (node (lf 11611234443) (lf 193520556769360) (lf 107212585041944) (lf 12885524544))) (node (node (node (lf 13355786375) (lf 130855843250256) (lf 13355786375) (lf 13355786375)) (lf 7010591510958326464662) (lf 62129856946257) (lf 13087014988)) (node (lf 936845489248239752) (lf 1581121) (lf 17249009904) (lf 864774699660869656)) (node (lf 15369347237) (lf 130855844044942) (lf 3482023) (lf 100067101638710)) (node (lf 1062946280693907596) (lf 7047258149) (lf 1080950779504255006) (lf 136352864600136))) (node (node (node (lf 110511187435657) (lf 8560081975002093977638) (lf 110511187435657) (lf 110511187435657)) (lf 12416639145) (lf 141303419347153) (lf 900806796556959774)) (node (lf 10671562903) (lf 140750441873584) (lf 3408159) (lf 94568603975710)) (node (lf 31339370061863) (lf 132505178546321) (lf 3408255) (lf 16644407416)) (node (lf 16040419471) (lf 7449944167) (lf 1409059) (lf 1117024657305698416))) (node (node (node (lf 11610988683) (lf 1153052359242137662) (lf 11610988683) (lf 11610988683)) (lf 136901614182553) (lf 974963) (lf 12886081600)) (node (lf 7969822186296669536392) (lf 1646665) (lf 3506487) (lf 105563719991326)) (node (lf 97318121824393) (lf 8120967257) (lf 13087408204) (lf 131953610063926)) (node (lf 16174817457) (lf 136904835670185) (lf 107214598537270) (lf 114358739402766))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 114360350015526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 132503030833297) (lf 9150666052578913616040) (lf 102261024309283)) (node (node (lf 1171471) (lf 8781713156148537688168) (lf 1171471) (lf 1171471)) (lf 104466155454634) (lf 16712130743) (lf 1179744)) (node (lf 3959676955) (lf 99135754527527676485877768) (lf 3522881) (lf 109961766567966)) (node (lf 101716705222793) (lf 14564270233) (lf 136352529252472) (lf 8855301948771138011194))) (node (node (node (lf 13221568645) (lf 17181376568) (lf 13221568645) (lf 13221568645)) (lf 101167016476820) (lf 7584211051) (lf 13423370312)) (node (lf 13892837519) (lf 106115691405495) (lf 1007675) (lf 100065759117336)) (node (lf 417827) (lf 12249124497688531386380) (lf 3490145) (lf 819747499480105000)) (node (lf 8633913990596238000266) (lf 1876163) (lf 107213927727134) (lf 12885688384))) (node (node (node (lf 1122313) (lf 17181802604) (lf 1122313) (lf 1122313)) (lf 1515577) (lf 62129722695761) (lf 1597536)) (node (lf 151734014066692) (lf 11806208975238779568176) (lf 3252619) (lf 113259898847256)) (node (lf 10847144904496058220550) (lf 53331750412365) (lf 3449251) (lf 109962706124872)) (node (lf 11879669903) (lf 6778560549) (lf 878307491728326696) (lf 16107044940))) (node (node (node (lf 7379454317793297612932) (lf 8560226095687728234544) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101717107875993) (lf 7852679219) (lf 1409168)) (node (lf 10671546503) (lf 1630403) (lf 3195173) (lf 9150404802561591132190)) (node (lf 31339370061861) (lf 974919) (lf 107213658325027) (lf 102266795671606)) (node (lf 1071961176731336846) (lf 15503777959) (lf 13087637600) (lf 6493992579054663139336)))) (node (node (node (node (lf 1597587) (lf 101166881374256) (lf 1597587) (lf 1597587)) (lf 11289920815357025861650) (lf 7449960491) (lf 107214866972730)) (node (lf 87420906365067) (lf 68723839311931) (lf 66528306077753) (lf 9664692320)) (node (lf 1288063580369010710) (lf 128107132035209) (lf 3375437) (lf 1116979577060163614)) (node (lf 8560118009301034123400) (lf 614427) (lf 878301993096364056) (lf 12482871354))) (node (node (node (lf 13221666949) (lf 2097212) (lf 13221666949) (lf 13221666949)) (lf 134152767963284) (lf 16175194347) (lf 109962102538312)) (node (lf 97316510998665) (lf 106115691372703) (lf 1711436586065690684) (lf 102264782405656)) (node (lf 1466531) (lf 61028197523471) (lf 3195235) (lf 9150449844055423057960)) (node (lf 95119232770189) (lf 1925315) (lf 878307491057238046) (lf 1116998268757999680))) (node (node (node (lf 92918464454791) (lf 6789149506826970382372) (lf 92918464454791) (lf 92918464454791)) (lf 66524279136297) (lf 13577312605488510992464) (lf 1597564)) (node (lf 10268876933) (lf 141300197744825) (lf 3244301) (lf 10201563160)) (node (lf 15503646887) (lf 62128917192783) (lf 3375485) (lf 113261241024588)) (node (lf 12819243151) (lf 15638241445) (lf 92365419511843) (lf 13825441870))) (node (node (node (lf 9597722763) (lf 8781695110963702595632) (lf 9597722763) (lf 9597722763)) (lf 12953526425) (lf 68727597867109) (lf 1080963975791640630)) (node (lf 10330573028832560988180) (lf 109964384813188) (lf 3211559) (lf 102265185058846)) (node (lf 57728185999397) (lf 2023641) (lf 107212988088350) (lf 105565330604086)) (node (lf 11879686313) (lf 66528037642281) (lf 878304194132918326) (lf 7010555456314998652936)))) (node (node (node (node (lf 1409359877) (lf 129754184122416) (lf 1409359877) (lf 1409359877)) (lf 133603213631667) (lf 13429788193594314408036) (lf 107215269396544)) (node (lf 9731956871) (lf 35738356244511) (lf 141303956185273) (lf 711652310450946072)) (node (lf 10671538318) (lf 8560262138234951729288) (lf 3359063) (lf 10604216350)) (node (lf 1342130965958639626) (lf 193520556769360) (lf 900827138058944536) (lf 1116994970223116346))) (node (node (node (lf 2617368583) (lf 17181474884) (lf 2617368583) (lf 2617368583)) (lf 93696104730989123407757334) (lf 1080995317913796814) (lf 1335372)) (node (lf 936828446616682632) (lf 12819325087) (lf 210014640652350) (lf 105563317338136)) (node (lf 1315106069256880132) (lf 12322920481182758518798) (lf 3211625) (lf 92367299018792)) (node (lf 130304007577741) (lf 1876069) (lf 13087522846) (lf 1116998269026631744))) (node (node (node (lf 84122371432581) (lf 8560081973902582349860) (lf 84122371432581) (lf 84122371432581)) (lf 66524816023577) (lf 141303419347177) (lf 1117024662070427760)) (node (lf 3691192343) (lf 140750441922744) (lf 3375385) (lf 7084306415907579953182)) (node (lf 31338833174565) (lf 62128917192777) (lf 3539325) (lf 113261241172046)) (node (lf 16040419495) (lf 16443547845) (lf 109964250415176) (lf 136355548954736))) (node (node (node (lf 1155085) (lf 140750239547452) (lf 1155085) (lf 1155085)) (lf 106115288604825) (lf 136355885498596) (lf 102264245846074)) (node (lf 828746454143238280) (lf 5302198343) (lf 3211569) (lf 837756400431480862)) (node (lf 101716168335525) (lf 2023575) (lf 107214867136570) (lf 900819989354315830)) (node (lf 11879653521) (lf 136905372803303) (lf 13087719478) (lf 114358605185036)))) (node (node (node (node (lf 4630814725) (lf 12348522552) (lf 4630814725) (lf 4630814725)) (lf 12013838485) (lf 131957302050988) (lf 109964249628744)) (node (lf 13892722831) (lf 34638576148511) (lf 9445854497302006923448) (lf 11543969816)) (node (lf 104464276177038) (lf 5167996939) (lf 3375457) (lf 1080950780309930014)) (node (lf 15772000427) (lf 106994141370981130044981282) (lf 1080971123154092056) (lf 105559559340096))) (node (node (node (lf 11208351879) (lf 134154378182736) (lf 11208351879) (lf 11208351879)) (lf 9076653869361651925158) (lf 62129856946225) (lf 131954482479180)) (node (lf 3422724115) (lf 35738356260921) (lf 141303889133760) (lf 109961363914776)) (node (lf 8412490009117514285188) (lf 1071971074416623758) (lf 3178869) (lf 100067101868086)) (node (lf 1062944631225090188) (lf 7852630117) (lf 1080971123556745246) (lf 13422788680))) (node (node (node (lf 110512261177481) (lf 8560118003799113007142) (lf 110512261177481) (lf 110512261177481)) (lf 12416639129) (lf 141303419314385) (lf 10604380190)) (node (lf 10268893319) (lf 1597507) (lf 3440927) (lf 6863008537417445982238)) (node (lf 26940786663433) (lf 131955422773448) (lf 3441023) (lf 1409148)) (node (lf 16040583311) (lf 7047274535) (lf 1409187) (lf 2097235))) (node (node (node (lf 9731940485) (lf 1153055658179723332) (lf 9731940485) (lf 9731940485)) (lf 9150449853405433495704) (lf 974951) (lf 13422952520)) (node (lf 972878684850667656) (lf 57729796874309) (lf 3178813) (lf 864777996316704798)) (node (lf 101716168335497) (lf 6510288921) (lf 1335440) (lf 1116992771199860790)) (node (lf 16174686353) (lf 9150666052579048063144) (lf 878307492936286266) (lf 130851414065166))))))
set_option maxRecDepth 524288 in
private def p13952 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x231a0d1c1fd05520b520a6c1a3029a004211fc25b047d22b61b8836f054e22b2109c88f0426150c1c8889d121513f627e84fb09c214262af850892a7041c15184a7119908fe1538211047e0b524a8c1a5051524e60838938926b036449a494f84e603da4a6c55511ae0e6a4a5c05d01ed11ae241846a81f70ddc07d494985ee152a4a3c0990021029605080a500210cfe219833e84fb09f4464c05b01ed101e06e88c9080e22d24a2c48111550f6e1ed82f2928720e4403815b100511a61138469045d149628a852492830d1c2a5493d81a224f249fc29f020e223207cc0df01f124f613a80f69277109425849398546247a49bc0e9022d24d6083889089ab0ae426a48f7871a12c245ec89d11861426284890a842722f447b888e81cb0394109492d854a24b445e493388f212ca487c251121d24c623c88f2925f0bdc19943f587ea146429b492d8ac61384089433d813e0cf2489c0e30021241e23c88ab894612ca109c21301852246253829f1121146e1de888a800f001c28d44d582920912262c4c509a91fa6455839c8aa722742a6c51f0739152e18e83308a8f05242a2c211047914ce04d811e8a63041c483431b820e244a09ac3c70269057e0af831a8a5f05943f444f3824a13ca107c1250a61050e0918142824f049c10741478246051a0cbc125032d06560928194833304940cc42ed85c20bb2099c121026504c609081308a33153428c44e78a9a139a1b5c54706d514b62a385448727154c1c945118aa614421cfc54b073d13162a584c489a3152c268439f8a5a0e7a28dc533073d1466297839e8727146c1c9436b8a320daa482c479094e041c482488f88f6223a48dc3871235228609288a0913f09a444f413f825204fa0a8c12b02a10bbe17282ee85e30b9417841a7825a069a10cc12f0431047e15a811e81f3004445a80db01f124ae0838293123d24a621484b4924f107c20a8824924b038c08b4923821a0e3c199492186fe03cc47183948a93026c294c2b70235149e02380f08a3b01ec00844d9879e1002120c27501c2090204ac8b70a4e148c29485470a92136428e408f811e0254008451d8706096402583f30a39241e06a8906923f0354087491d8696136a286c5470a19147628e80f29237037402e80f892330d143a9455b8926150c2acc55b0ab212ca48bc4a70542120425948cd919a24561b283631121244e1be84a705462332488c24f121f11ec24949098136047228ec3690925136e17b830689930a7423c825501aa0e0c48484da800f001c28e84c8921b0354077490b854a2232289c55b0a2524262ad85030a86135c166849302ea03ca483c4a508f22412454c29701aa0b2445488b0920b0a8c448411f81d2047a479c4a311e5136e26d8559021e240e1c884b2847f0a1c0e1823d847a0ddc11f48919122043a480c28f059123ae070825f11d523fe08788a9059923f6108825f045523ee02e889a91f3015c02680108a7b03bc29e84d691ef230c2a145178ab6145c1b5453d8ab6136c2ac888d0a130e4445e45078a12141a28ac53d0a29237e15288de91eb09bc07b48f3896623c6462839891df026c08d43ed87da124a45dc2b305120a2c10b88ba91db03a415c8118867f0d6c19f48eb81a203ea474c4a31179239e053811a91bf128c46f888c91cb0aac08c48d38a0614142ad852909b6149c469810e89c722dc06a852b021e142427142418422121c159824089f7151c27d48e38a4623862a384d891bf040445e48dd8a0a236e29485270731154614d8551117d229e453855891b30adc452489381ae0a7c44948b99172136a449c37f020e224c08748218a06147c2a782cb0736112c257481390420b1440948d78a52149a449c89301dd235606a88b091a70d941cc447388e611d41da48d184220a1a467c38901f522e62ad851e855f0abc45c48cd8732147c465c55b09b61564457440781ce101a464c08f022d231e1c283f9093d231628f88c38ab61562460c48701d208441308240917f120414d84b2917b120415284b2917706941da48b981d2046245bc37f0731157625985518ab2156c28182c8895b12b42ae855106c6154c2908398916b033c06480109167154c2a848b1852e041c087455d894612b425985510aa61572457c899021d22b6108824089c314a427048ab8a4e14a42a448a989b6229e2ad8502895b128c25648a581ba046209ac01f02690f9e12b838301e5010e09583e70085067e0cf83b491470f241ff43cb87960ffa450c40f00da065a44fc487070a0ff424e454189e2139209bc121026d064e0368192894304841e28132832704840c940438086054224dc49b06de128229cc2c503d51316262800687bb0f7422183f485e70b9417944cb899614e2276c54b09d914c6206819489eb13b42a584f489e701ac0c944ef89de1534279414582460512278c54b09e113e6277854d09f1142e243824306e21272274c5410a15131e2a084e88847131c298839e883f107c1d18422913b156c26d47e9806a0f7c0a3446988d20f2c23b4207840e020c05c4407812a045a202c4070742101218dc16102aa1fa218ac31b06da0c5244dc38701fd22661b484b2912f066c145489585f20cfa449c4db0ab6135a448c4b302031384294856281ef04041b880f6911f0e0c1288490911b0364087439586fe0e52445c1210269) (q (ReplayFast.packedGroup 6 0x1dec10882a7050e08f40968647029914c6298866d8e7a1e62298c5310f25198612d877a86b7117405c42cf939e198433689cf026a19dc1ad82cf04a20e0c06c847b054a13f428482370a5a238436e890f01e609b40b28736859f0b3c34389db855205d2167c25101b211ec15288e90abe13ec36e8235059e0834144447787a211da284c4df0a111b76128847b0a5a13ec44786a1846a11b4106822a8cef24d43c9466d939e19b4330c6610fca1b720f2c19b03c919b64e7866d06b5196e10582d286b71a843f2865a867b0d6c219833c8cdb273c336878104b6271c4b286770e7b0354482466d939e19b43f286790e7919b64e7866d0a6219da336c9650cd9220e38383f3128a220c36c49cf939e131432f87e50db5276628f89d7918623a24eac31b0d5d273e4e78134883310641da49d386361d9a4e7c9cf04b60ab40fe82d293a30d1c34249cf8cd61f9439d491b83fa0b62441c26d1105101e203891a93931f943a24135826a1ea43f58688847f0a94251895e826b1ea411f81350e2923d602e866f81a223d2032c38700c905f617c89ac826b19bc47581351391019601082d3048a02bc0be803b00c919be068810904de03dc24684bd05ba02bc33787d0847f08fc38a49cd85260b5a11fc23f0fa1272e4618906847f08fc4e5418b8292062a11fc23f0cf3096c4e3423f891a12f411f89530cf1272e1be83990a46238433789cd018a272a4e6c7e50eb5272e365877d04a224324e4c7d112a61e524e3c2ad0c5527164d484b28cdf131433749838546260a4e1c90d1383238c45b49bf851e22a2116c89d118626fa0a0c13901ae11ec29684fb0282223c11a80c508da0834116453d81ae14f247fc107052e23fa2acc479053a0b3447f8503072215624dfc29d137b24cc1c8891e929f0acc2a245ab81a2253a1e6c0d302110856173837881f30dc407c40c3842a036c06140fb86de03ea022c0df00890b96097812b048505a602e816905c90c6618c8313079a0bca133c0e100b6099c07f45a98b5216ac008494f80c2253a44ac4331129030607380c10021050606b847b070614b447084fb121e03c411b83eb008e050409c818c87db0dec1f6492d81b224b2375c29b0dd525b64b7896c921f0e0c48748ad894622fa09ac25b11590486090813491cb037447249b9894e0a64499497989460a744664813863a0cca210c2030841203e14789788bb7204c15f82c1101d108604181bc880702e405a805f06bd0ffe49a85f8869b0dfc32340b183f6100a055c009075e0ec417383ab074e034408480f7129623243f280af015602c409f842105ba0cec117847709760d3421b83ff0bb62212201c2a905a50ffe4dc85ec82d30eac1d3840302d20ffa4ddc4ab071a0c9c03b81089373176420a85e891070a4c16945db8bb610a42f44881894e128c30747f181a204223f6c88110ce10fc441416986ba26da0afc1710fe2057c42881690fd90b9617282e7070e0c5a457c2a3115d043e1b4810e8c670fec0c746218c660d1c1a886208c6718cc1a5861e936f0b94173805d070e0c4a4dac35d00c51fc60b887f110ae056442e495d85ca0b9c4ae49b387120b9c24380e106f126c613d88ce935f095c4c44229827208a24d6c093067526ae462891693530e44271473f8e7e13143b049a7805610c61e982f2885f10c421783b48a5f03340084123824614ba4d2c029027d268e083891e92ef009409f4015802a01e2198c31d09460cc2034c01b00d225dc09b49a1835e078a3b1c2a30ec5267e01d8150933b10340cb4935890224d24cac2fd06bd1b7e14e829b05321b7a4bbc97700f11bae15282a10dd500d601a8994933708cc0a241ed89ee07b24ccc40f032d265e01b899587c2051a4c9c4ef11410f7e01b83df028d264606887e48263006c098449f8712127a3f5c2b111dd1f96041810886670bdc1a583328c8b18ec31b80108c7f029c08f462b83f60b4a314c411083915861bd834b072d14561bd839c86630d3c214836109620d8c1b383970a4a0cc21b0c5610ac6145446b833106c20e5a186c027079a0c34178417584160b620b8c17102d605840ba87e482e318a40b8815b0fd518a64c887e686af008c033434d869a0d5c31583550c3d0d5e1ab83510c7d0d363288629069a19123f4c7e9092526460b2884c92eb11e44ba498f805e00424c6c37d073125561aa8396898b0df4171c9550731031e00b891f02260e2c082810300660dac06382e30989262e1be83570fd20fb24c4c38301dd025e04b80b4811f25fc047811a930f024404b801080b301640278010930b0d3c4af4983894e257a4c0c48111e5147603f851c81c7038c472497f81c604624bec31d066925ee0cd82869227039c4894909856224224bcc415094a12ba448c481112125de26384ce92df0df44b7497589021aa24b9c0d901ae1a624b8c32f097125be1c186c892db1b341bf87d292d7076c1a049698902257e4af8396918f035c07743f98552225a0d0c1a107690c461808836831708f410f818a85ab0fe413882d509360dcc23a8319118e0c424b3c75106a21d2a4b2c2a712c70844144496184ca121c16a495f8ab2147a4aec38507f20c424adc8b309b92566039801092af029c1a0402d854e121c13288ad0422127411e822b045200b41e7817b027d255645e851e918f009c17942d58976) (ReplayFast.packedGroup 6 0x84a086c0170d86005c092848d021602641be86b7029a10e41aa83970a3e148c44e852d0d5e1a7c0838203010600cc353847b01b20a7c24983ed022a0fbc35f80870d36017c05a403384b6175200bc1250066005c3ce807780ee1f1204ac2a704b6196c25e82d680ef25940ef4033802e1f1400b803307060712019c125006619e43d34033870604944e180c50cf2272200bc38301aa04940858099116e270c28f85210a46031444e8511116623843f280f3002e064c3a2814d021210e41aa841500ee107c23b8329064e2094237838f063e0c74136810d0066023426984e905da02544c5847b0e49064e1c1819284270264092848d02161adc353814d08f610e41aa83970a4614b424983ef0d3609b410485d483bf13143bc41c5916e270c28f80c5113a1f943c7893f0e7106560a684390baa080c34f4193824a042c04c88b70a46238448680c50fca1d1412d814d0872249a092c1c50472156c15e848d0982049440d81f706c9049624682bd098208e409282730992209a092c55b038a049415e810b053a1234260883305760a0411c81530e7e04e40cd8805101a12842a08192824b049410984c50d55064e0ca8193081e20040ef8848838b0a7424682bd098220cc11c81530292202412a881b038a07440e7880d109220044c9899684ab123415e84c10992123415e823904ba135a11cc2390ab6142412a827e8a131c9c262873684ff08e415e848d0982209c13f855b06ca156c4c8873e86cb1a3c26286728473156c11c82550e6508e611c829d0ab60af424682cd0ab214141b280d511ae0e64369825f09af13044134239857a1234260823909930b144174239853a123415e84c11066156c413825f0472202429f84c902c2135c369837d0a1114fe39b822d0d39135e26484d6873f0e7c29f455b8726158c46b898d0a85151e04c87908a8702643e2453d8fca1d4a27ec28f105d13e61e3813689bf0d144a4422d86fa08b426ec51f0731135e15986b28967062441c4467856620ca1f3c2a50ec507e6159814903f2079a18cc0d111f90b3e17c835906310266167809881fb038412f80fc87270a744834229842208a211ac2b30e510506396812784ba05244a7412584ae0e0c23c829d0cc1048e06a89050f09031e1c984dc8133026436440bf84ae14b447084fb121e223c4d783e7046a08dc23380bf02450266259855b053a031c04c82810f0211ec12b80d50706084c245867709fa14f42a184d708ce02fc11b890f07ce048e09384f9024502662ad80c70f0212cc12b829d01aa026424685470b9e1e6447f88b103d2137c0a0827f0db9031e2598099091a181c2f2819b0982203409280c68ab712cc12b8099091a1cac33682b30982156c12e88748cdb19b4259860704220acc143819b0bcb179406346078966095c4df8607018d1cae14e84b28e5308444bd414184ae03544df88b10f02050426f45cf8ec226fc3a1455b89921cdc2e780c68a8f0354062898909ae22744d18792896702643d340c784ae03541c18479053a128c259848b0abe158c26b84e107ce031c07745318566079a245c89d118626f223bc41513750e861d0854687b70eac1d8848b0429060e0c1847681330264167c0d1059d00c601883da8a1311e425382a30ab5026604c850907f21d82284c53104da091c4b782bd0216053423c87290e560fbc249825b0a5a14243b4472988f209b412384a7054624cc2af852d09260fbc398467789fa0a9411a46618922150c44e88c31206247a202c30f080914c615e810b029a026434781fb087212342ea42e5825204b40dc42138da6084c3c042018a62096412887248133026421c848d12de0804398868707de198412d877b05ca2442330c1fb0ba9080604c826d087212343ac82010bab12f416e45b5882610722a3c3a90839026615e810b013114c634d824f0d4d018e01c806288ef0f640da89a4859f0b3c34343ad88ee0e961d283ad0839149e0f882d285cb275c2a142cf8fca1d6210ec2e511f1026609a82cf029a1c4c38b85270d2a14c423d837d018a094406b84a3019a034c32f820b01320e5c4af851f0a460a4c461852d11c2196c48780f1043a08841368883008e0a1c36c835d017607540b840998b6e16d41a18351068e1c1c04c87108a631a5432f847b018a094406b84a306fa082c37782a1122e257c2af834311c203c436d80470a8d149e372865f094611e41be80cd01a6096c32d829312be0d0c1a883470b6a16dc383871105f21b6c10389ad128d062e29380bc829b0534262818a847b0d1c1cb409985f226b404c801083171b240a6825107060b3c06282a50a79053616781350a6205340c586a6829b04d416785310316175412d82a7019a034c1088287047a04b42cd814c8133026402880ba8bab062c4ea45cd8126251a2a3c0830179062e1be80c5116e147c29188c311c22434123818b0b9a151c23c89c50526196c339454786fa031445b852311c2243412c8247054e03340698211050e08f42a3812d0baa05322e6c18b06fa031445b852311c2243412385cd08f223cc149862b0cd5173645b837d018a148c470890d04b2091c15380cd01a60844143823d0a8e04b42e6814c8317274c45b837d018a035429188e101da011c4868259048e147c4618479138a2414149872903fa062a298c6c9059e034c06685310cc2))) (q (ReplayFast.packedGroup 6 0xb620a6c10709c504660a0808e81f30e2403d807f01f2013447c88b501b6233a07cc0f901fd000e1f0840f000503d61e4841c81cf02940ec897e81c7037408b40c1825604b40f140ad856a2302032c0e104de23ac33787f106de0192042c0d10fe219bc0c1822680e70ddc08f407181ea008c0c380ad00c501be28988c30a960d9c258406186fe23ca012c02500c219f415480610cfa00a40a682d880531a1c03781650d160df4106866b00c219f4012802911ca197c06c847b0d1a0a94474855f0a5a13ec13780d10d421242037c1650d160df4030867d004a00a4472865f041a19ac23d824f0cca0e7c11f868c80531a1c01280610cfa00a40b2868b041a19ac32c8251070616042bf89c30cbe0aac071811901ce01bc084828b00e20044042866680df046408d80d3018201cc1454029818a0594345820d0cd61964128802500c219f42c0857f046e197c155811b01c60464084806f0d060dd4073828b00221a1c014802103aa077425e815f038e0b4a0afc1650d160834335847b00c219f413682d10cca05c40af851908be0ce44e8423782ca1a2c106866b098a1a1a106c20d00490596030867d04e20094293866682c30d541cd4025804a1a1a0a6c1f10ccd009601286890cea0a5433589170ac6235c0a6868312aa0df41bf868b050e1962012c675052a19ac48b855f09f614b424082a100c219f41fe824704da09bc13886650cb21a2c4b6891101ae254c11b865f02ca056c0b082b103fa21543f7811b004a018a1fec0610cfa07f433a82950cd60af40a6439f8b5619fc1a88682857b0ac416942958cea018433e895308dd09361be893084930d8c46d411d873e11c2030c11d0d121a34251868700c2197c4a98675041a19ac45e892d05c61a0c28f808706f60e6c33f8343112a2742030c6870d1a018432c837f073214ac2838249048e0932124c68d0d0e018432c837f0732147c46188ad0cd60a5434589b904910a56346868700c219641bf83990a3e230c456866b01d20ae42958507090e09140a4866504a609361268675051e0a64164424d80c21964346868706fe0e6428f88c3115a083433540618d1a229447682b700c219d2124c675041b08d43334191841a14f2030c66b052a0a3c34385590cb20af420684a105960934124868b0cca018433f837b13560e62030c1e907fa01840c881390ccd15661bf88dd0ab10af6343866b048e128428288d7073226341bf868b04ea1962143c0dd023f034413a88ce823b1a3408e866b0536173a08ec68d023e19d414c811c823f1a1c15e855b053a197c08f863f010e1a141438429069e0cd428f45cf8d0e19ac4a2856311ae0e6c1aa86828ab710e42618466823b1a1c2518953051e197c08e88208aa30df447889b88a07140c46e88d311860d8c481411d9186047425a448b8562229202ac0df00aa226a237c2af0cbd116e1258550881b229c48b43a988f2095c2ae411d88520ae408e868486e3122c237851e829b24d432f41238246176c0a6881e84770dc411d804086f30ea42004043881a0662020c04302a201041bc41a788b6228a0a3c1a703c5000e0a38003032d156612584a08aa7092c46345418562239a08ec0e9014e047229fc2b9114914f624086768a630e8445145278552149a28cc37d0fd1142615882da822b041c06c829f022913a60ae899a89bb23144dc44d786fa0e7219ac51311860cd2269c85310b205844274337857a005a19ac337066a0d9c47b44c984c623ea05fc51f118626e4291847901ae0a6c05f449f84f6127a250c2951201124e14e81108917041c253891507390446461889d022111de2a989a285ab0e1416a42f585ea0d9c49d834088df041c461889d094e22ba20fc29d0852043a143c28707350f3645e83cc87db0a7446541118222044c1c88898821f227446184b5096e0e4408743cd8a3e0e6a1c9c8b907350d9647180ec867f128c257432985da1e0a18fc8d7116d0bb61bf82e285870dfc4e142bf897609940d142a781aa044a12ac2b304aa22ea13fc37d04fd05f61ac817c82970df40a58398850f0d3c342414b8a3e230c1c940458296011213fc48b09b909560a781e681cb098c05587f101a201ec07242398a4a158210ec1f30195084e12f80d101ed08061f7891083db0f0444541df83be209a0f2c1490a6104ce1e08132831f011c0c741df8992206a0e2c51903d9065617b85150a3e144c4a04193884a032e15981e48187032c061414d857e0b0c408414180fe0f32091c5db10510436097812d050d005e09280170f5903ee04f833e815f07cc05a4095853e138a00bc0950132005c068853c812b005c0688095002e23d404a80af002d039607280fa815f1f94137866f021202bc169829306fa259c1cb89cb0a3d03ee12f80e101ee03ec10e4095802e049406889c88067011c4c380b4802f00cc00b8247024a123408581950d6d00ce0198017048e0494246810b021a053404a84390baa0824100410d84b20944092876f024a0502019c01704a200cc08681230ef6091c4e3412384a2091c45b851f113a271c09189a30ec9048e149862a821b04940914033802e09641288247024a12340858099116e147c44e810d029a10e40c9803305a624ac3b3419384060824391410d813222dc28f889d024a24e43c24017802e1b0c086896f002e049424686b7012a) (q (ReplayFast.packedGroup 6 0x7fc04380cb0b1905261a686030c0217fc1bd823d0a3e148c461850d11c207fc216842b05c617bc0a489b30b21052614e837b0ad610e416f80d5138a11f41828047009617140a482690c65047e25d834d023e276c300411f89760bdc1bd81930c0608f428f889d0922164406a817505260ab448f85ef0716120428b40ab869a047c10c81a3041612ec12482f706f6065415480ab0b320e6406a82a90a3e227428981c51245092625d820b069a187c15480ab0b2e0e5428f851312fa071604381828347071430881a3073507160ca81c50c2508661a6821880e70d3431080290c86109408f8073043316cc0ca85b080e70d34039861f084a18840e281930c25071628a81a3821e147a039c0730c85064e25d89da80e710e40c985130a3e08f41bd80728327109421c84df00e5047e301860106f6137c289811e828f051c032406f863a0d8403784b10a3e0d8c1cb418f856e225c3af416987ea0eec1dc8324828f00a42be857702d216140a384bb031e0aac48d418f8afa190c1a383930afa05a42c281470c860d1c01485770ade12ec0c78425032615d424082a5111a0e440d184b904f6158c2b688d70729064e1a38961032a15ea0c7c1fd005215dc154800b001a02a40c1c1e702a312ec1d5800b03460afc13c8150828f190c1a380290aee00340058579028e15bc054839b0a3e15cc0fa88bd021e064c2ba4147805215dc3218579068e0e6c28f88c3028e16220b4c6430afa0cc42c44147815a22b42ba41278852120425840ab84f60b6a032c587005218340328653091e23642e080ab0c5a05a41e685fa8157190c2c3864100521834329837b0156195c2148146815707fc1bd82f7063a08f428f8523113a144c19984df010e109405585fb01b2120419c890a8157032c2f540658c82194c32185a106fe161c014860d047a148c47080ab0c3615242d08587005218342e080d500ca1684062855301de17ec12981270ba502ae321837f047a148c4708587005218342a485c103f60aa41698247121a0314032c7e50bd500a6014806506360712032c1c500ca1cf42ce4065830602ac0e28183031e0ab403240ab84de02aa0e2c5b70306190c0e282af094e25bc3238219054217da10cc47912be0d1c31d41c58916060a0c7c9350ae905a61c3826702d1060e32380290c2a190c1be8009001e003400584dd047a1912014c0290c9905c604c863c828f255429284de810b03740b840738c960d34313402980e6063c25380290c2e164c2bc837f010a16bc47685f109020a8430b8643130a18641a6862112bd047e28f823c810b01cc0c780290b26047c30b40298012003c006800b028e00a404287eb071a16a2042c575055e15ba014c147010a060c0e2856f005212ec13882d88053051c0428183038a15bc15882a10c860ebc1d584370b0a10a4014887c838b0dfc32182a10902129c3f585b3068e257a0c1c1470b061fac2dc4147810a041c06a81471122047c2fc414784ca021408f89c70b05047e151814c810b01cc2b68073071a163c04287eb0b150216039810711be168a039c2c9049201cc068827b0502003c1d882310432042407b82270456060c24a82dc80e70b2413d8281001e0ec41248231043207141c48009075e00341d583a7001601cc21b811f06ee037424e80a90cde03443f88227010a051c0a889a1027d051e1d7800d027205e40a34073897601cc24f42c9838a063c2bc4249838a26cc2ba41c5831e124430a418f838a063c2ce82c9049226cc1ff42498b72071632182c904920b2c2e182970c860b2412482cb06e20d3c0e2864a859712941658297020e2332165c009001e003400582cb0a3e230c48b89b30b510b2e2b0839b0b620d0c4db856e84930b240c7858b020e25e40c782c90b160a5c12483708593063c143859a8493190c1a7859f038b190c1a5834312ba18c20c7c6430c9e071414c818f020e138c323418f8492094c12384a5051e135414c848d05be15942dc85a506fe0e6447984ad0a3e148c295836908fe11f423688c30a1a2384283889f096a13ec16585b1085616fc0f4830502920fec0c7424985320a3c25289bf059215742dc82490a090716321864f038a191a1a6c35d12b9071614c834d051e129416f83990ab223cc256851f0a4214ac23f847d118622cc28384b509f612bc16482cb08560efc129836b0ad207121b5c52b0a0e0b24129852b0a0e0b2412382b906d623bc2b8430585ee0d2c20d80f3060a0eec12983f486230c4442144fb894e24a226ac009001e003400584d50b5215642dc44d5851e0a5c08388a909c6092c2fc44a1914a1266149824c842b121c0748214892309ec055448f868626dc310441b86f6247220cc41b083111c62538933118a2632237c39906c622aa206c293130107861f7840c825707ec096812b01360ac40f0440d869e14621fec42900dd0f6e0ab8862873f027408b438d84ca271a1c1c1270e45029e053852886df074c0e8811a86d703a424384d486730e2c1b542d983fa1422168c05d11f6015407b80db131d05ae42f816b10b50ad615a834b12310ad63a683470e8d0a561b98498849f212c421848f104d08fe0f781b8821f0a740874237813624da104c20900b602d2106c37d0696083419985130a9908361be8479071a257a0c3c0dd02c905c647683da82cb026c08b415f83f6) (ReplayFast.packedGroup 6 0x67403a415d901e256c46a4107820e1c0414c86f2820f0a741518786818f041c063415b8d8a1a5c04c86d082ab1edc00b87048097122402541518b9a02e208fc3d50c51037e17380de81cf04b407341018202047a0a4c239063a052206fc3a70762037a03bc2e700ed05261a2892e828f0cec0034127800e261a092c25d045103fe2428483083103ce14d82990ed1037e0798957000d013606f804d01fd047609c819b047d04661c3805d059d03a62248838818711740e040ad85320a3c08e4095879e0f6424e40778682001a037c0770f3a01bc074878e80ef01dc386809509161b0a04ac06f0f1e01dc38682af0ef20a8424080950f8901de037878f12a61f12037c0ad0c7618dc037870d004a0aac08c406f80de01dc3e4406f80de02b6092879c812b01843e5406f812a1b0c061838904e21f1431d8637015a147c1cc839b06f60d0c3dc806f0f8e0d3c3e1802502fa0be447c82d1062502b604a86c311ca1c3445e8146812b09c43e2837f02a2147c46181490e1a02b404a877909761f2c3e384a3024e15043e1415187321f120a4c7c512ca0bb43bc40e98f960a3c074414792ca1de2074c0e90f1e0496092870d056e225c3a840e9804a129c092870d02921ee43e281470f8602741cf80e301d21b0c22d8778828f129c092870d0696145428f88c3117e051a0a4c1250e1a129c31d8637080e1b0c22d8147846e1de2092c7cb028e04943bc41478f8a0a7417684c509021b0c3e480d104ea1f2c479837b0f7205164a58024824b1f140a2870d12a604920a2c145024b04943c7414585720a640a288a50d85051631c8635051e04743e2413f8566258a092c2350ea1047625183a906fe12b41cc88f30a3e148423e847f118622cc25a833f077e102c08e411f854613ea010c0bb004202e208dc3f3022711ec28c411184ee232207dc2e701f6001a081c36d052903de15a87570e9e0d443a440f38866001c21740a5814a046a06ec74105461b6a06cc2f5060d015e02b80f68197203c1aa894c81830a6c4b440ab9186235c23740a9887a111440b409585560b5a01ac06b02b200d2045c1070129022607084c8810b0f1409b4053804e10c201ac40f006a13bc0cb404580a60112039c0c104a901be25d82d480cb0a741f3404b829e0912024c04b0092134c0ae816310ad012e025816b02ce05bc42e404b909e21340b98850809305540ad83da801b07ac27a8144801704e423440078092001c005804b001a259426285f68097002c0b880068093002c0038049002e15e2024c00b024a001a005c6470b6e002c014c7eb004900360148604801716dc006800b005217fc2c8800706fa0e6405f88ed0bdd003601485b70016001c32180dd114a045c1498087001a0834300400d8b6e0e1c003848d0109002e0c78643000e0df4005823d0a3e230c4838293112e178a005c2b7112e1762003c007009216e4014860900ca0ebc00683ab074e002c037861700e6022c0558651086e032c02587ff015218ac31e841d04ca10542fc82a510f5012e32883af074e02242fc82a50c7a107402540cb800e01bc30b802905521822055c00700de185c014860905520194003806f0c2e12ec0ba85828117001c03786170052182402480650c86003400584250852194425d82a902a207f40ba80a903cd0226043858303f6032c2f34073800e1952037c007009200a4304806f046a179a037c5b90bf2160c06c85e71322066c2ce828d04960642024c0070092160a025c41510f5012601480070a921822003c64300ca051c0038049005201cc037804b0852182c1a686010ac2147c46182370bde0a6c4a2860e80970d1c18e8361009612dc14d85ef042a0e140ca860080df190c01483470bfe0224440806e81130eac21284290c160ac410584bb0136242416c81e706ee09e411d4073828e1524003404b868e0d8c1b383970a4a152a024c0290a92180a003c63b00ca051c0038643009200a41d783ab086e012c30580730c320224248859e811301cc30c834706fe03541ca851f113a230c1c6877d054a242c240811307160e444b8851680e70d1c14e839b0a06147c24988bd010e1df44d9859f00e617440fb81e480e7094c16681e9019617a2025c3af075610dc32180490052012c03983470736147c20f83470736147c289897d010e17fc45e85f1043a1d12039c4290c85012e1d783ab086e0124321834700520cc4214839b0a3e07ec19a88bd010e17f430780cb0bd901262df86430b660cc42e14007828e019401486430012003c006800b069a01cc00385b30b5a16c41bd81ff047a147c28988c31026021c02485a90196169a024c0490b5e22b42e1404983fe0aa40c140078c8600a40328147069a188403980ab023e05240038065028e0d343108049079a17ca024c34d0c42145428f88bd0bed001e1a6843902220dfc09f8007073a147c249808703f1001e06a837f05be10b4215829d13520e7446e831f1382147c29085230ac6124c1f685110a1a2714043808b01120cbc196810308fa012c2e585c90ace05a41828049000e0bac181404b84a603cc166804b03d2032c2eb413f81aa0dfc0758009074e002c308861305ee08f428f8523113a144c28681ff1246021c0fc80cb0b8e019c09f804b09b624840b9816f0fcd044608882410b2504461a689b30b2e145414e851f0222)))) (q (q (ReplayFast.packedGroup 6 0x3e60e0802c81ef04f401640f1837200b2019c4a7006503be097812901a209d411340c3818600b206dc7f104ea036a076c0210e0101164c8802c800713b40014007800e0112063c007018d030e00380c281cf001c08b40e5800e03fa071c00708310166003805881bb001c07340db800e03e2047c007011d0366003847281af001c45a40d5800e0ed2008c0070021033e0cd802c81930bf420040b183aa02d2052c2e5005902760dd802c8107020c0164095800e04b44ac40938fca00b2044c02d03e60092007c1ef0059001e0128007001307cc0164007800e02241d783a70839001e012802d010606f404a8093013a048c0038009001e0ecc173811512d5027601080890c32184c20a861c812b00940168083032e0422049c025005a020c08481c1102e20b404982c504422092049c0210c29022607d8024804300840164073837a00b202bc1bf0059015608a80b4809711d404a822e808b0acc02588ba805b1d64022802d0db601362a48024808b1d04022869f0bba17843af804d015a1d12026c025009a0116012802d0db6038c04385e30bbe101c04e874b00de05243aa402d805a1cec176869f054a01143ae875f13020dec3a580d104ea0512016c055008a1d742ef8057005a1d1202bc0570d3e0dfc1cc851f01aa0154022875d053a124c0878087084a09841c182110a56141c29188e104a603bc16680c503d2089c11583d900e5015e02a80450eba121c1c480e104d608440688319048603f4113847502f225da02ac9530e810116012810b002e011415280dd12ca1cea022c01704fe1a7c022873b00aa1fc2022c27f0d3e11e41be8089008a03dc02b404584c6011202ac7eb0db601bc2f185df05da0a94240869f00aa1d541a3805706fa1d7413d80f880af257c251875e80ab01bc03f80450232091c13d82770e961d74391835102350136052869e808b178c2ef80550e9601bc022875d071203e43ac804d06f60d4404983970e46147c29188c30a1a032402b89b101b602c2064c5df0bc601543a580450eba1d641bd806f06a20e5c291850d0a3e230c07c8389009a024c39180cf019202c62e6875906f607ec058833d016a1d043ad804707e2129c06c40458bc6177c06b87230222033c06485cd0412011428e40d78bbe178c02a874b07e60e04037875906a20e5c291852d1222039439d405580aa252c0be88b4812709f410480931169029605286db05da19e439d40a58282178c2ef80a4805307a40148076818f04b40d040818102219c436843d10dd02060408447088221ca040c08110d101de3f684450896221a014c443089a2212010c029004a271c08f802500ee00a410182dd097600843ed80d701e1008608f8077004a00a432d82931322080c16e84bb0fca25b4062808305ca03340a086cf01da00840588115018e1bdc10384790325047e0128029138e01dc012802904060b7425d811f00421f4c2a18712823f009403b87e50052196c149899104060b7425d896d018a020c17280cd0282008408a820706860e5c28f88c3025603b408f89450dcd04ae4ba88aa823f128c23c895f00de16dc1a18347040e173438840ab894602ac2554077823e0094041820305ca1f940a080cd022a02e405a807500ee04ac0b1817506bd047e012820300520b4c04181db0842047c0dc412b86b20144003816281db0dfc4e088b701aa03b428f8047113a060c05a41278692051c214853b089d045604f8126822701f403a40d7805207c415e40c782561c82019c0c7134500a6014825b004a09bc13880330fca03141fc82470e2e035c09d86cf1126065206bc6b30f320bb43b5403384b600943f280c5010600cc10283f9048e09bc4b681130dde1c4c34a86e5094a035c1508481128a257c2af834311c2062a089c033004a09bc3f2896d018a0fe41238113022a150c3e9411582a20a7c24089451306158c1a184e1040e021c08a411382be044a0cbc2210381044e3cb85470de100ce138802904b600ca078c71b01321f32019c0330fa600cc3898543006709bc1fc82470226065c10187e50282031401986a905861b9a019c0c5033e03340cb808305ca25b44b981a30b821a640d2852311c200cc07841a58e3a255438741a3818a224c366419f8d620b0c37a419792da0e6428f889d0cf619c449f8662822709bc13683f9048e009410180830fca050417280c5019a044c372815185861a9a089c197033e224c23d87150db216dc1f781e102260544388419f88f61b2c34d859b07de078408986c702a30d0c0a841978dde057e16186ae829f13143be413b8e361f3404c87da82570ca436a40df86fe03541b288b6818707040de813d033d00b615482710a8a08d4468814f03ae00b40ea81a500ee11ca022c2fb0089029615880a4810310ec43540218256037c158820502be029404d80810276030c010415f8562057a0a3c34907f9037e1d980de80e701dc0394021828e00840474193894e064a0cac6e90e7a1e0a055c54f015615520c9c34312bd019636f806483231cbc00b86d6831f1a4400b86ba80cb01940c740a592fe0292080c1011271063e37586e0815f026c0574183810e0a9a0a3c2e7028d05d601e834082e3089424d41179226045a001c4f1000505be17e82f082d70f8c0c284d882cf059c266416985361df20b3c4f109e5058e0a0852e80eb) (q (ReplayFast.packedGroup 6 0x6d2057c03b01f1015601d810901a603340448054812f022404b40ad81f6001a050c03b0112008204fc0090ddd026e0048716800f00240034025816e0092049c0bb004901fe03f802480bf017c012405d80ba0092048c0b30049023e04f8024809f013c012400980120092041c2fd05dd005e184801681030c2c00b407f86b2005a02fc05f002d012e1c2801680670a8c01940078fa2012c003837f0732147c461811d00fe16ec2de80ad115a023c379407f823a012c3e8807f0105001e025807f0fa20204048871d000e05a412640918fa2020e0a587d6810301fc3e880ed028a001c0a7404b80fe1f440ce87dd0e3e1314116804a80ff1c543e880db0d9601fc176877c80ff036c36587d1027e041c0a68794802b0b143fd87f5002a218202dc05b00490116022802480b30c540dc40098106026c477816506ea016400480810681016604d8925010603ec03f80a5016a028402c408183b610d41b780768013026c0048083080601fe041802080eb024c078406986221f8a033c815107a20e4405813d1005018e01d80f080a320ec41e843f1029012607e8020807b0c5c00b403b81060092011c0f907a206da010c1090122008c05280cd01a2008408a806280430094073810901a201a40488047018a00840b3818f02e604ac06f81408043024408480b901a20084040803d007601a405281710092014407c807f08a6104c07283e9015d01460848069014a089410f849b08d60fdc0614049821201a405c802102e2024406880810076039c05f845508be089410f850b03ce033c0a840218172042406880690122008c01080ff009205f424d4049861e04ec033835f01ea00f41a0816b01f1008605c81090122039c03480a50272077c089802100ea0042010c13903be055401084150322101401d803d00a2012400b835f01ee0fc41a086291111039e08480910046029403a80e681ff11d411281b6812b02e401240698212088407880910046033404a80ff044601a401280910212008c066822101e2025407c81bd017101a640087f9004a01444028069076e0f141e382f110fd03fe084822101e2029407f8010837b11740be41bb83b203c205ec0bd004905c603980f108ba11640b84091812e029401280b5021202440084097812e009202ac0a500aa009205ac0b50049012602481df032102c6058802483730c0400b41b781f216d407841b582fa20ba0b3c18303bd03be0ee81d301e100560b3801480430084077408b8042022a09ac0210269044e0108112832300840c8418f8042063a032c02100c9041e010810682ab00840aa41b380421dca0d8c0210f3d06be01086b4835b008437d41ab80421db20d4c0210f45069601086b6834700843d341a180421eaa0cfc0210f49067601087b4833700843d8419780421eb20cac0210e59064e01086bc8317008435c418780421a8a0c1c021098105f601084c282f30084381417580421bfa0b9c0210df9058e010870482bf0084348415180420aea0a4c0210ee1051601087b2828300843d7411d80421ea202ec05d002d0366421884105fe20da05fc35b01f101de03980f107aa1072030c415105900b614b8076802f02fc0308017005a1ef205fc0bf0042018400b84c10f8213f43c540bf80c21eec3c486250c461efc05689530d7e0a1c383408f827e1df2030c0210f35005e00b8061066e061c38340618f76018432e814b0d01018600b87bb114a0a4c12680d908e21e3200bc025004201843dd837d002e02fc35685950d2614cc04786a5081a1b0205fc7bb00c202fc3dd822d0f1a18bc38582b7011d01862a887ba805b04fc3dd80db009a0184334802d01060472030c4810536018438582ed0d81018603086be81b7036c01240d9828a036424681410d01051624680210f7a1eec0a584c5053a1304233877682831ef42a48021002e1c1a06cc0d90e12093414c829b0dda04fc37140d98f76036405fc6bf0c4a188c23c88b7015a018405f87890526258c3ba40d989421eea057c0d9093501f603e80ae827b0ef41ee85350a6e13c427389990002146a057c0ff01e1028603e80a100e9024e10d828c805b00843b7802d008a1c94372877b0d4e094c04982c280f700843b7402d8bea04f403d8023013600b203dc07b015d04f603d810882770e8c1bc4139804212fa016c02d01cd03be3d080170df1036e07780da81171e143d3876f0d6e022c37e401580d60052047c141011d04d635e87050ee60bb43d840b1838602c2093c4a3082a049a097c179133d04360b9853880ff118422c80f880f701ec03f809b01cd038e00f84f88147028c01640d5856604341448951042e0352049c0c50125030e07180fb018504b607e80f8812b00e404a401181a6033400840e1819a034c04a4081804626d41ab407786fe11da014c0810052112403b404b8efa001e3e886cb000e14fc38a40078fb2001c25e87d702961ea413189cd0499001e243826b0712038432480d10096254c00387948257008400b4113826a1eca016c113005901d603a802c818f031c01640af815e00b208ec11d00590396072802c824b0494016400b801600b2071c0e3005904a60d7802c824706d4016411f836e00b208dc1b3005904660d8802c822f06a40164111835a00b2085c1ab005903fe0ce802c80fb01f401640fd827200b207dc1f50059) (ReplayFast.packedGroup 6 0xec00681aa804701bc251803f00960c74053809f07d6143c2a7832509560ba423681030079000e00d8002803b01bc007803500ea0002007c173001e006c03f8002801f01bc01a801b004e00043ef803b02121fe400b883700d20c8c19088470066014402183c900ca00dc041821f001e0202006c0890017004c018806300ed00160c1800d104e0074005800500121c64022815b013a092c129877f0e6a003c07e802300d50076005800504ae0264004803b0fe21a5a005c02f000b00144a98048800b00340c18005003a00fc41388470016069401c825104b201ec0358194801700e4127805301a2002a00ec005003a02dc0a4401d809200941e6400580920a7405285210a22147c4618025007e024c4bc84931156043c055838f020a11fc232804f064a0c9c170801d078601e426784cd08461344002808c80930024012804909ae1484459804d00fa05ca026c03b0092004c04480770932018a024c025001201140bc8699012a004c044837f0076011c03b84a3018201441d1806d0dcd0036003800d009a02140d0802502e6012405b807a8093276426b400d800e06840d1802509ae0df4291852d001a09cc12f8195011601ea006c007001201c412e800d032900be0048084800f006c02a84a5051e001c03e80950a9e155c46185070092018401788768093006c123826104ba014c43c8299096a01241634055807602240098054805303e401480f0804700ec0114047825a0082013c0010076011c00480910042042402d80c50346069406f8172800f009c00340838106001a03ac075000d008e011800681030204003407780ee001a054c0b3000d029e0938006814b058400340a18202001a04fc147000d02760ae8006812b032c00340938662001a02bc057000d014e029800681170804003405180a2001a021c043000d00e601c800680fb203c003404f884e001a024c443000d00fe20a8006806b0d4c003402586aa001a00dc035000d00464a980b6800f02b4043803b02120124003807d0021001e05680f90042006c0278007004a00fc05a4049807602b40244085810a05d2043c03b014902160d88099028100be004802e810710e406440758872265202ac07500a9008e21c8022810310e40db4077887201da026c04d00a901c6140808a80db035402a406b824a0152033c0a700a90196063805480c7254402a4061850203ca02cc8d900a9015e21c80f480a710e4298405188720e82021c439074900e621c83ac800f11640034035887205f2018c2b300a900be1408150805721943f9830110e100a608880b10049009e1478060803f10441a04017803e0204018803b002e028400780b101e1005e018801f0102005c01d8089004b0634010401f811200ec01880f907a605bc01781088037013c05e4019809203c2009c0cf00a90036044809e80070224041803b021202f404a803900be009c06c818501c203c2000c841001a004c4058003013e006c00084e509e2007c41180191286073401d883d0212228403887fc8033007c4118019092e04e200fc00109ca13c4001809f001a004c401880b02ae201c0e6883d039622843fe40018026200c00080e31069006e001809f02a600640098803000220d400f87e1005205640b6880710460f9424b81a7079620ec41f80250109000e006880b1056000c149828305160152001c01b102a20c400181d11079000e0098803000220d4006812109ca202c00181c9100d006e009800d03d2018a00cc013001a03ec04f809d003221042288067091a060a00cc013001a03ec04e845710810006000800d0026200c18687e10032006c04e883b078204dc012c4e509e20034405882b133a083c03682830ffa073c418401b80020c343f0800d0026200c405801b023e1fdc01287fd0396201c01a81d31079006e00680130035000600680130002027400dc9a701e10006009880310720ef4006880b105603ec00080570fee0f4c035801b026e1394278802b050620c40298025039e1ff2015c19908121072000c0fb023e20ec0038839087620f4000802b05e5000600680131006202c41583d7107e12a40e8883105060a4428084ff098e13c404280010085004e0098123001a20ac084821f015200de1468054805320e43f080591069004e07e8082801b003401b8029000e03ec04a80bd0106077400940378112003440187f71056027c40a8095017a06ec04180ef03aa20c4098883d100e0b0427284e707c213b427b84e903d6208c22184b2804b021c0124029801a045c08c8815017a20ec04181850175004e08c8185005100360498815013e046c41d81291006003400981ed09ce13dc01b81dd00a202fa006c093102a046c094809f006e033c0ee81d503b2037441e8051100e20c41f080b9001a08c40324093838e00de08587fd013e205404980830252046c401883b0266139427384ed09ee030c4038037132e0f7c0a1883d10720624411823303b620c2061c82b02fe060441188390176043205fc09f019e02e40f540bb889603a205cc055013a027c415880310760b0414783c1106204cc27584cb082e102c0ed883c8153202c142881c80a3014405488190896211205bc13f00a9027e0a98082805300a4231800680ab00ec3c980b70212031404f80df008e0152041c03b0041009e0138082816f011435740b38872))) (q (ReplayFast.packedGroup 3 0x1ba003c08900de0014003801b03bd002601d81090112021c06b805b012d000601a8000800b0014004800d02be003c4a9818a800b01bc0cb8005002200d402e893c802301bc0cb8005004e24f2007c00f00b200740b1806f001e00740cd8025004e084c037801d03360094008401d801e036c00e400f80de003405b8187001e057c45e851f014a062a007c067001d0076002806e80230f340d9400f80de00340c9818b012606ba006c00900de03ac006848d000a02140b180110269003600e800f01d606840068163033e04d405080b6801b01bc00681ad012605d2006c01b00060d0c0068027004500360d4895305da) (q (ReplayFast.packedGroup 2 0xaa000c00f002a000400e8023000d000600a8009065601d40004009801a00ec00880a30112002401040158112005401d8018802b005408c8129008d005605784130236015c010805f023600a2003c0070135001600a8004804700b4002401d806a01ba008c0070f9d003e00387d4801b001c36740018002) (ReplayFast.packedGroup 1 0x890002000c00b803b002a01d4047800b0026006c03980f100ee014421a801f03c60db41b9812f008205ec0548177000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13952 : (runProg 6 (evenMask 217) (s13952,get4 s13952 0) p13952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h63 h64 h78 h80 h87 h90 h94 h110 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13952 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1238,Z2677,Z4520⟩,⟨⟨Z285,Z7833,Z285,Z285⟩,Z1466,(R u63 (R u43 Z3018 43) 63),(R (R Z4874 u8 8) u126 126)⟩,⟨(R Z617 u80 80),Z1853,Z3601,Z5273⟩,⟨Z1025,(R u43 Z2250 43),(R (R (R Z4028 u8 8) u42 42) u106 106),(R (R Z5700 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7354 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z1347 90),(R (R Z2785 u102 102) u126 126),Z4596⟩,⟨(R u87 Z340 87),(R u63 Z1585 63),Z3104,(R (R Z4961 u22 22) u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1950,Z3759,(R Z5310 u126 126)⟩,⟨Z1077,(R u113 Z2506 113),Z4112,(R Z5765 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1409,Z2846,(R Z4640 u102 102)⟩,⟨(R u65 Z434 65),Z1627,(R (R (R Z3313 u112 112) u126 126) u127 127),(R Z5027 u126 126)⟩,⟨Z936,(R (R Z2048 u101 101) u111 111),Z3854,(R (R (R Z5458 u22 22) u42 42) u106 106)⟩,⟨(R Z1147 u94 94),(R u49 Z2529 49),Z4244,(R Z5814 u126 126)⟩⟩,⟨⟨⟨Z187,(R Z7596 u64 64),Z187,Z187⟩,(R u90 Z1443 90),Z2885,(R (R Z4779 u8 8) u112 112)⟩,⟨(R u107 Z548 107),(R u49 (R u1 Z1688 1) 49),Z3465,Z5248⟩,⟨Z996,(R u43 Z2212 43),Z3884,(R (R (R Z5501 u22 22) u112 112) u126 126)⟩,⟨(R u87 Z1195 87),(R u49 Z2588 49),(R (R (R Z4347 u22 22) u42 42) u106 106),(R (R Z6773 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1244,Z2681,(R Z4536 u112 112)⟩,⟨⟨Z315,(R Z7845 u64 64),Z315,Z315⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),(R u107 Z3045 107),(R (R (R Z4890 u8 8) u42 42) u106 106)⟩,⟨(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),Z1875,Z3620,(R Z5280 u112 112)⟩,⟨Z1035,(R u107 Z2278 107),(R (R Z4044 u8 8) u126 126),(R (R Z5719 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u90 Z1355 90) u94 94),(R u63 Z2795 63),(R Z4604 u112 112)⟩,⟨Z348,(R u87 Z1600 87),Z3176,Z4999⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1969 u46 46),Z3763,(R (R Z5367 u42 42) u106 106)⟩,⟨Z1122,(R u113 Z2511 113),Z4206,(R (R Z5775 u42 42) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R (R Z7396 u16 16) u64 64) u80 80),Z156,Z156⟩,Z1418,Z2853,(R (R Z4678 u42 42) u106 106)⟩,⟨(R u78 Z486 78),(R (R Z1648 u16 16) u64 64),Z3325,(R (R (R Z5042 u42 42) u106 106) u112 112)⟩,⟨(R u87 Z967 87),Z2052,Z3863,(R Z5474 u22 22)⟩,⟨(R u87 Z1179 87),(R u113 Z2549 113),Z4280,(R (R (R Z5825 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7674,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1448,(R u113 Z2928 113),(R Z4840 u8 8)⟩,⟨(R u107 Z557 107),Z1731,Z3491,(R Z5256 u126 126)⟩,⟨Z1001,(R u43 Z2224 43),Z3926,(R Z5658 u112 112)⟩,⟨Z1201,Z2626,(R Z4356 u22 22),Z6788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1281 90),(R u113 Z2708 113),Z4556⟩,⟨(R u87 Z329 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z3075 u64 64),Z4927⟩,⟨(R (R Z748 u16 16) u47 47),Z1884,Z3672,(R (R Z5292 u42 42) u106 106)⟩,⟨Z1041,(R u45 Z2311 45),Z4080,(R (R Z5727 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7371 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1360,(R u87 Z2820 87),(R Z4616 u126 126)⟩,⟨Z392,(R u87 Z1606 87),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z5009⟩,⟨(R (R Z904 u22 22) u26 26),(R Z2017 u47 47),Z3769,(R (R (R Z5403 u42 42) u106 106) u112 112)⟩,⟨Z1128,(R u113 Z2518 113),Z4220,(R (R Z5781 u112 112) u126 126)⟩⟩,⟨⟨⟨Z174,Z7406,Z174,Z174⟩,Z1423,Z2868,(R Z4696 u112 112)⟩,⟨(R u90 (R u78 Z497 78) 90),Z1669,Z3382,(R Z5048 u112 112)⟩,⟨Z986,Z2060,Z3874,(R (R (R (R Z5482 u22 22) u42 42) u102 102) u106 106)⟩,⟨(R u87 Z1183 87),(R u113 Z2553 113),Z4300,(R (R (R Z5853 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7681 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1452 90),(R (R Z2970 u26 26) u42 42),(R Z4846 u8 8)⟩,⟨Z589,(R Z1780 u102 102),Z3517,(R Z5263 u112 112)⟩,⟨Z1005,(R u107 Z2230 107),(R Z3988 u8 8),Z5669⟩,⟨(R u87 Z1229 87),Z2647,Z4476,Z6824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7340 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1306,Z2764,Z4576⟩,⟨Z333,(R u63 Z1576 63),Z3099,Z4934⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z1888,Z3719,(R Z5304 u112 112)⟩,⟨(R Z1068 u23 23),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z4092 u102 102),(R (R Z5745 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7383 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1391,Z2840,(R (R (R Z4627 u42 42) u102 102) u106 106)⟩,⟨(R Z403 u80 80),(R u87 Z1615 87),(R u63 (R Z3237 u47 47) 63),(R Z5016 u112 112)⟩,⟨(R u90 Z920 90),(R (R Z2043 u101 101) u111 111),Z3817,(R (R Z5446 u22 22) u102 102)⟩,⟨(R Z1142 u94 94),(R u49 Z2523 49),(R Z4236 u112 112),(R (R (R Z5790 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Z179,Z7448,Z179,Z179⟩,Z1433,Z2878,(R (R (R Z4745 u8 8) u42 42) u106 106)⟩,⟨(R u43 Z531 43),(R (R Z1675 u80 80) u94 94),Z3434,(R (R Z5202 u42 42) u106 106)⟩,⟨Z992,Z2082,Z3880,(R (R (R (R Z5494 u22 22) u42 42) u106 106) u112 112)⟩,⟨(R u87 Z1188 87),(R u113 Z2557 113),(R (R Z4340 u22 22) u102 102),(R (R (R Z5858 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R Z7790 u64 64) u94 94),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,Z1457,(R u63 (R u43 Z3005 43) 63),(R Z4855 u8 8)⟩,⟨(R Z613 u80 80),(R u107 Z1815 107),Z3555,(R Z5269 u102 102)⟩,⟨Z1018,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z4012 u8 8),(R (R (R Z5681 u42 42) u102 102) u106 106)⟩,⟨(R u87 Z1234 87),Z2671,(R Z4496 u112 112),(R (R (R Z6931 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7301 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1241,Z2678,(R Z4524 u102 102)⟩,⟨⟨(R u78 Z287 78),Z7834,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1468,(R u107 Z3028 107),(R (R (R (R Z4877 u8 8) u42 42) u102 102) u106 106)⟩,⟨(R u45 Z631 45),Z1858,Z3614,Z5274⟩,⟨Z1027,(R u43 Z2252 43),(R (R Z4032 u8 8) u112 112),(R Z5705 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7356 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1349 90),(R (R Z2786 u102 102) u126 126),(R (R Z4597 u42 42) u106 106)⟩,⟨(R u87 Z342 87),(R u63 Z1588 63),(R u63 (R u45 Z3108 45) 63),Z4992⟩,⟨(R u49 (R u1 Z846 1) 49),Z1962,Z3760,(R (R (R Z5321 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1082 87),(R u113 Z2507 113),(R Z4116 u126 126),(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1410,Z2847,(R (R Z4652 u42 42) u106 106)⟩,⟨(R (R Z455 u77 77) u105 105),Z1630,(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R (R Z5030 u42 42) u102 102) u106 106)⟩,⟨(R Z957 u23 23),Z2049,Z3858,(R (R Z5459 u22 22) u112 112)⟩,⟨(R u87 Z1175 87),(R u49 Z2530 49),(R Z4248 u126 126),(R (R (R Z5817 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Z188,Z7647,Z188,Z188⟩,Z1445,Z2889,(R Z4781 u8 8)⟩,⟨(R u107 Z551 107),(R u49 (R u1 Z1694 1) 49),Z3467,Z5249⟩,⟨Z998,(R u43 Z2213 43),Z3885,Z5653⟩,⟨(R u87 Z1197 87),(R u113 Z2602 113),(R (R (R Z4348 u22 22) u42 42) u106 106),(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7326 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1247,(R u49 Z2682 49),Z4540⟩,⟨Z318,(R (R (R Z1516 u77 77) u94 94) u125 125),(R Z3047 u127 127),(R (R (R Z4891 u8 8) u42 42) u106 106)⟩,⟨Z724,Z1876,Z3635,(R Z5283 u126 126)⟩,⟨Z1036,(R u45 Z2308 45),Z4056,Z5722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u90 Z1356 90) u94 94),(R u63 Z2801 63),Z4608⟩,⟨Z380,Z1601,(R (R Z3179 u46 46) u64 64),(R Z5000 u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),Z1996,Z3764,(R Z5368 u112 112)⟩,⟨Z1124,(R u113 Z2513 113),Z4208,(R (R Z5776 u42 42) u106 106)⟩⟩,⟨⟨⟨Z161,(R (R (R Z7397 u16 16) u64 64) u80 80),Z161,Z161⟩,Z1419,Z2856,(R (R Z4680 u42 42) u106 106)⟩,⟨(R u90 Z488 90),(R (R Z1649 u16 16) u64 64),Z3328,(R (R Z5043 u42 42) u106 106)⟩,⟨(R u87 Z968 87),Z2054,Z3866,(R (R (R Z5475 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1180 87),(R u113 Z2550 113),(R Z4284 u102 102),(R (R (R (R Z5826 u42 42) u102 102) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7675,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1449,(R (R Z2942 u105 105) u125 125),(R (R (R Z4843 u8 8) u42 42) u106 106)⟩,⟨Z565,Z1743,Z3496,Z5258⟩,⟨Z1002,(R (R u43 Z2225 43) u47 47),Z3930,(R Z5661 u126 126)⟩,⟨(R (R Z1223 u22 22) u23 23),Z2628,(R Z4360 u22 22),Z6794⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7335 u16 16) u80 80),Z35,Z35⟩,(R u90 Z1283 90),(R u113 Z2714 113),(R Z4560 u102 102)⟩,⟨Z330,Z1572,(R Z3077 u64 64),Z4928⟩,⟨(R (R Z749 u16 16) u47 47),Z1885,Z3680,(R (R (R Z5298 u42 42) u106 106) u112 112)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R u45 Z2312 45) u46 46) u47 47),Z4084,(R (R (R Z5738 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1365,(R u87 Z2823 87),(R Z4624 u102 102)⟩,⟨Z398,(R u87 Z1609 87),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z5010 u126 126)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z2018 u47 47),Z3773,(R (R (R Z5406 u42 42) u106 106) u126 126)⟩,⟨Z1131,(R u113 Z2520 113),(R Z4224 u102 102),Z5783⟩⟩,⟨⟨⟨Z175,Z7424,Z175,Z175⟩,Z1430,Z2869,(R Z4700 u112 112)⟩,⟨(R u90 (R u78 Z502 78) 90),(R (R Z1672 u80 80) u94 94),Z3385,(R (R Z5049 u112 112) u126 126)⟩,⟨Z989,Z2061,Z3875,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩,⟨(R u87 Z1184 87),(R u113 Z2554 113),Z4304,(R (R (R Z5854 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7682,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 Z1453 90),(R u90 Z2976 90),(R (R Z4847 u8 8) u126 126)⟩,⟨(R Z590 u16 16),(R (R Z1782 u102 102) u106 106),Z3519,Z5264⟩,⟨Z1007,(R u107 Z2238 107),(R (R Z3992 u8 8) u22 22),(R Z5670 u126 126)⟩,⟨(R u87 Z1230 87),Z2648,Z4480,(R Z6828 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u90 Z1335 90),Z2773,Z4580⟩,⟨(R u87 Z334 87),(R u63 Z1579 63),Z3100,(R (R Z4946 u42 42) u106 106)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z1889,Z3735,(R (R Z5305 u112 112) u126 126)⟩,⟨(R u87 Z1070 87),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z4100 u42 42) u106 106),(R (R Z5755 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7384 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1394,Z2841,(R (R (R Z4628 u42 42) u102 102) u106 106)⟩,⟨(R Z404 u80 80),(R Z1621 u127 127),Z3308,Z5018⟩,⟨(R u90 Z926 90),(R (R Z2044 u101 101) u111 111),Z3826,(R (R (R Z5448 u22 22) u42 42) u106 106)⟩,⟨(R Z1143 u94 94),(R u49 Z2525 49),Z4237,(R (R (R Z5802 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Z184,Z7502,Z184,Z184⟩,(R u90 Z1440 90),Z2879,(R (R Z4746 u8 8) u112 112)⟩,⟨(R u107 Z542 107),(R Z1676 u80 80),Z3460,(R (R (R Z5216 u22 22) u42 42) u106 106)⟩,⟨Z993,Z2085,Z3881,(R (R (R Z5495 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1189 87),(R u113 Z2558 113),(R Z4344 u22 22),(R (R Z5866 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z7812,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1458,(R u43 Z3009 43),(R Z4856 u8 8)⟩,⟨(R Z614 u80 80),(R u107 Z1828 107),Z3575,Z5270⟩,⟨Z1019,(R u43 Z2247 43),(R Z4016 u8 8),(R (R (R Z5693 u42 42) u106 106) u112 112)⟩,⟨(R u87 Z1235 87),Z2672,Z4504,(R Z7000 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1242,Z2679,(R (R Z4532 u42 42) u106 106)⟩,⟨⟨(R u78 Z290 78),Z7837,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1471,(R u107 Z3033 107),(R (R (R Z4883 u8 8) u42 42) u106 106)⟩,⟨(R u45 Z633 45),Z1859,Z3618,(R Z5275 u126 126)⟩,⟨Z1031,(R u107 Z2276 107),(R Z4036 u8 8),(R (R Z5711 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7358 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1353 90),Z2787,(R (R Z4599 u42 42) u106 106)⟩,⟨(R u87 Z343 87),(R u63 Z1591 63),(R u45 Z3115 45),Z4993⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z1964 u46 46),Z3761,(R (R Z5357 u42 42) u106 106)⟩,⟨(R u87 Z1083 87),(R u113 Z2508 113),Z4192,(R Z5772 u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z7392 u16 16) u80 80),Z139,Z139⟩,Z1411,Z2850,(R Z4656 u112 112)⟩,⟨Z459,Z1636,Z3317,(R (R Z5031 u102 102) u112 112)⟩,⟨(R Z958 u23 23),Z2050,Z3860,(R (R (R Z5467 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1176 87),(R u49 Z2531 49),Z4272,(R (R (R (R Z5823 u42 42) u102 102) u106 106) u112 112)⟩⟩,⟨⟨⟨Z190,(R Z7672 u64 64),Z190,Z190⟩,Z1446,(R u49 Z2895 49),(R (R (R Z4793 u8 8) u42 42) u106 106)⟩,⟨(R u107 Z554 107),(R u113 (R u65 Z1714 65) 113),Z3488,(R (R Z5252 u42 42) u106 106)⟩,⟨Z999,(R u43 Z2214 43),Z3906,(R Z5655 u102 102)⟩,⟨(R u87 Z1198 87),(R u113 Z2605 113),(R (R Z4349 u22 22) u112 112),Z6779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1254,(R u49 Z2688 49),Z4544⟩,⟨(R (R Z323 u8 8) u23 23),(R (R (R Z1517 u77 77) u94 94) u125 125),Z3052,(R (R (R (R Z4892 u8 8) u42 42) u106 106) u126 126)⟩,⟨(R (R Z746 u16 16) u47 47),Z1879,Z3654,(R (R (R Z5286 u42 42) u102 102) u106 106)⟩,⟨Z1038,(R u45 Z2309 45),(R Z4064 u22 22),(R Z5723 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u90 Z1358 90) u94 94),(R u63 Z2804 63),Z4612⟩,⟨Z385,(R u87 Z1603 87),(R (R Z3181 u46 46) u64 64),Z5003⟩,⟨(R u113 (R u65 Z875 65) 113),Z2012,Z3765,(R (R Z5376 u42 42) u106 106)⟩,⟨Z1125,(R u113 Z2515 113),Z4212,(R (R (R Z5777 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨Z172,Z7399,Z172,Z172⟩,Z1420,Z2859,(R (R Z4684 u42 42) u106 106)⟩,⟨(R u90 (R u78 Z491 78) 90),(R (R Z1650 u16 16) u64 64),Z3372,(R (R Z5044 u42 42) u106 106)⟩,⟨(R u87 Z979 87),Z2055,Z3868,(R (R Z5476 u22 22) u112 112)⟩,⟨(R u87 Z1181 87),(R u113 Z2551 113),(R (R Z4292 u42 42) u106 106),(R (R (R Z5830 u102 102) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7678,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u90 Z1450 90),Z2946,(R (R Z4844 u8 8) u112 112)⟩,⟨(R Z587 u16 16),(R Z1755 u42 42),Z3498,Z5259⟩,⟨Z1003,(R u107 Z2228 107),(R Z3976 u8 8),Z5665⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z2645,(R (R Z4364 u22 22) u126 126),Z6801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7337 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1286 90),Z2748,(R (R Z4568 u42 42) u106 106)⟩,⟨Z331,Z1573,Z3089,(R (R Z4931 u42 42) u106 106)⟩,⟨(R Z750 u47 47),Z1886,Z3684,(R (R Z5299 u42 42) u106 106)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z2456 u46 46) u47 47) u64 64),Z4086,(R (R Z5739 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7377 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1383,(R u87 Z2829 87),(R (R (R Z4625 u42 42) u102 102) u106 106)⟩,⟨(R Z400 u80 80),Z1610,(R (R u63 (R Z3235 u47 47) 63) u64 64),Z5014⟩,⟨(R Z906 u22 22),(R Z2020 u47 47),Z3793,(R Z5409 u112 112)⟩,⟨Z1133,(R u113 Z2521 113),(R (R Z4230 u42 42) u106 106),(R Z5784 u126 126)⟩⟩,⟨⟨⟨Z176,Z7426,Z176,Z176⟩,Z1431,Z2874,(R (R Z4704 u112 112) u126 126)⟩,⟨(R u43 Z519 43),(R Z1673 u94 94),Z3412,(R Z5054 u126 126)⟩,⟨Z990,Z2063,Z3878,(R (R (R Z5488 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1186 87),(R u113 Z2555 113),(R Z4308 u126 126),(R (R (R (R Z5855 u42 42) u106 106) u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),(R Z7747 u64 64),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,(R u90 Z1455 90),(R u90 Z2987 90),(R (R (R Z4853 u8 8) u42 42) u106 106)⟩,⟨Z605,Z1784,Z3545,Z5265⟩,⟨Z1008,(R u107 Z2239 107),(R Z4004 u8 8),(R (R Z5674 u42 42) u106 106)⟩,⟨(R u87 Z1231 87),Z2650,(R (R Z4490 u42 42) u106 106),(R Z6847 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7347 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1336 90),(R (R Z2781 u102 102) u126 126),(R Z4584 u126 126)⟩,⟨Z335,(R u63 Z1582 63),Z3102,(R Z4950 u126 126)⟩,⟨(R (R Z775 u80 80) u111 111),(R u45 Z1892 45),Z3756,Z5307⟩,⟨(R u87 Z1071 87),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4104 u112 112),(R (R (R Z5762 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7385 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1407,Z2843,(R (R Z4632 u102 102) u112 112)⟩,⟨(R Z405 u80 80),Z1625,(R (R (R Z3311 u112 112) u126 126) u127 127),(R Z5019 u126 126)⟩,⟨(R u90 Z927 90),(R (R Z2046 u101 101) u111 111),Z3830,(R (R Z5449 u22 22) u112 112)⟩,⟨(R Z1145 u94 94),(R u49 Z2526 49),Z4239,(R (R Z5804 u42 42) u106 106)⟩⟩,⟨⟨⟨Z185,Z7507,Z185,Z185⟩,(R u90 Z1441 90),Z2880,(R Z4775 u8 8)⟩,⟨(R u107 Z545 107),(R (R Z1677 u80 80) u94 94),Z3462,(R (R Z5217 u22 22) u112 112)⟩,⟨Z994,Z2094,Z3882,(R (R (R Z5496 u22 22) u42 42) u106 106)⟩,⟨(R u87 Z1190 87),(R u49 Z2576 49),(R (R (R Z4345 u22 22) u42 42) u106 106),(R Z5869 u126 126)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z7816 u64 64),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1459,(R u63 (R u43 Z3011 43) 63),(R (R (R Z4862 u8 8) u42 42) u106 106)⟩,⟨Z615,Z1837,Z3578,(R (R Z5271 u42 42) u106 106)⟩,⟨Z1021,(R u43 Z2248 43),(R (R Z4020 u8 8) u102 102),(R (R Z5694 u42 42) u106 106)⟩,⟨(R u87 Z1236 87),Z2674,(R Z4508 u126 126),(R (R Z7062 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7314 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1243,Z2680,(R Z4533 u112 112)⟩,⟨⟨Z300,Z7843,Z300,Z300⟩,(R (R Z1514 u94 94) u125 125),(R u107 Z3035 107),(R (R (R (R Z4889 u8 8) u42 42) u106 106) u112 112)⟩,⟨(R u45 Z634 45),Z1862,Z3619,(R (R Z5279 u42 42) u106 106)⟩,⟨Z1032,(R u107 Z2277 107),(R Z4040 u8 8),Z5713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u90 Z1354 90) u94 94),(R u63 Z2789 63),(R (R Z4600 u42 42) u106 106)⟩,⟨(R u87 Z346 87),Z1599,(R u63 (R u45 Z3121 45) 63),(R (R Z4996 u42 42) u106 106)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z1967 u46 46),Z3762,(R Z5361 u126 126)⟩,⟨Z1093,(R u113 Z2509 113),(R Z4196 u22 22),(R (R (R Z5774 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7394 u16 16) u64 64) u80 80),Z141,Z141⟩,Z1413,Z2852,(R (R (R Z4676 u42 42) u106 106) u112 112)⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R Z1647 u64 64),Z3322,(R (R Z5036 u42 42) u106 106)⟩,⟨(R Z959 u23 23),Z2051,Z3861,(R (R Z5473 u22 22) u102 102)⟩,⟨(R u87 Z1177 87),(R u49 Z2532 49),Z4276,(R (R (R Z5824 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Z191,Z7673,Z191,Z191⟩,Z1447,(R u49 Z2902 49),(R (R (R (R Z4807 u8 8) u22 22) u42 42) u106 106)⟩,⟨(R u107 Z556 107),(R u113 (R u65 Z1720 65) 113),Z3489,Z5255⟩,⟨Z1000,(R u43 Z2222 43),Z3910,(R (R Z5657 u42 42) u106 106)⟩,⟨(R u87 Z1199 87),(R u113 Z2617 113),(R (R Z4352 u22 22) u112 112),Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7333 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1279 u26 26),(R u49 Z2694 49),(R Z4548 u126 126)⟩,⟨Z328,Z1523,Z3067,(R (R (R Z4896 u8 8) u112 112) u126 126)⟩,⟨(R (R Z747 u16 16) u47 47),Z1882,Z3671,(R Z5289 u102 102)⟩,⟨Z1040,(R u45 Z2310 45),Z4076,(R (R (R Z5726 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u90 Z1359 90) u94 94),(R u87 Z2817 87),(R Z4614 u126 126)⟩,⟨Z391,Z1604,(R (R Z3182 u46 46) u64 64),(R (R Z5006 u42 42) u106 106)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2015,Z3767,Z5379⟩,⟨Z1127,(R u113 Z2516 113),Z4216,(R Z5780 u112 112)⟩⟩,⟨⟨⟨Z173,Z7401,Z173,Z173⟩,Z1422,(R Z2861 u64 64),(R (R (R Z4688 u42 42) u106 106) u126 126)⟩,⟨(R u78 Z496 78),Z1658,Z3375,(R (R (R Z5045 u42 42) u106 106) u126 126)⟩,⟨(R u87 Z980 87),Z2057,Z3873,(R (R Z5481 u22 22) u102 102)⟩,⟨(R u87 Z1182 87),(R u113 Z2552 113),(R Z4293 u112 112),(R (R (R Z5841 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7679,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1451 90),Z2957,(R Z4845 u8 8)⟩,⟨(R Z588 u16 16),(R (R Z1779 u102 102) u106 106),Z3500,(R (R Z5262 u42 42) u106 106)⟩,⟨Z1004,(R u107 Z2229 107),(R Z3984 u8 8),(R (R Z5666 u42 42) u106 106)⟩,⟨(R u87 Z1228 87),Z2646,Z4472,Z6821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7339 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1293,(R Z2756 u22 22),(R Z4572 u112 112)⟩,⟨(R u87 Z332 87),Z1575,Z3096,(R Z4932 u112 112)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z1887,Z3716,(R (R (R Z5301 u42 42) u106 106) u126 126)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z2457 u16 16) u46 46) u47 47),Z4088,(R Z5744 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1385,(R Z2834 u127 127),(R (R (R Z4626 u42 42) u102 102) u106 106)⟩,⟨(R Z401 u80 80),(R u87 Z1612 87),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z5015 u42 42) u106 106)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z2021 u47 47),Z3794,(R (R Z5410 u112 112) u126 126)⟩,⟨Z1137,Z2522,(R (R Z4232 u42 42) u106 106),(R Z5786 u126 126)⟩⟩,⟨⟨⟨Z178,Z7429,Z178,Z178⟩,Z1432,Z2877,Z4712⟩,⟨(R u43 Z522 43),(R (R Z1674 u80 80) u94 94),Z3432,Z5198⟩,⟨Z991,Z2066,Z3879,(R (R Z5489 u22 22) u112 112)⟩,⟨(R u87 Z1187 87),(R u113 Z2556 113),(R Z4336 u22 22),(R (R Z5857 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z7775 u64 64) u94 94),Z247,Z247⟩,Z1456,(R (R Z2993 u106 106) u126 126),(R (R Z4854 u8 8) u112 112)⟩,⟨(R Z612 u80 80),(R u43 Z1789 43),Z3546,(R Z5266 u126 126)⟩,⟨Z1017,(R u107 Z2240 107),(R Z4008 u8 8),(R Z5678 u126 126)⟩,⟨(R u87 Z1233 87),Z2659,(R (R Z4492 u42 42) u106 106),(R (R Z6926 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1341 90),(R (R Z2784 u102 102) u126 126),(R Z4592 u102 102)⟩,⟨(R u87 Z336 87),Z1584,Z3103,(R (R (R Z4960 u22 22) u42 42) u106 106)⟩,⟨(R (R Z776 u77 77) u111 111),(R u45 Z1899 45),Z3758,(R Z5308 u126 126)⟩,⟨(R u87 Z1072 87),(R u49 Z2505 49),Z4108,(R (R Z5763 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7386 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1408,Z2844,(R Z4636 u102 102)⟩,⟨(R u1 Z414 1),Z1626,(R (R Z3312 u126 126) u127 127),(R (R Z5023 u42 42) u106 106)⟩,⟨Z932,(R Z2047 u111 111),Z3842,(R (R Z5452 u22 22) u126 126)⟩,⟨(R Z1146 u94 94),(R u49 Z2527 49),Z4240,(R (R (R Z5805 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨Z186,Z7526,Z186,Z186⟩,(R u90 Z1442 90),Z2883,(R (R (R Z4778 u8 8) u42 42) u106 106)⟩,⟨(R u107 Z547 107),Z1678,Z3463,Z5247⟩,⟨Z995,(R (R Z2096 u102 102) u112 112),Z3883,(R (R (R (R Z5497 u22 22) u42 42) u106 106) u126 126)⟩,⟨(R u87 Z1194 87),(R u49 Z2579 49),(R (R (R Z4346 u22 22) u42 42) u106 106),(R (R (R Z6289 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z7832 u64 64),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1464,(R u63 (R u43 Z3016 43) 63),(R (R (R Z4870 u8 8) u42 42) u106 106)⟩,⟨(R Z616 u80 80),Z1849,Z3598,(R Z5272 u112 112)⟩,⟨Z1023,(R u43 Z2249 43),(R (R (R Z4026 u8 8) u42 42) u106 106),(R Z5699 u112 112)⟩,⟨(R u87 Z1237 87),Z2676,Z4516,(R (R Z7065 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13952 ok13952)
