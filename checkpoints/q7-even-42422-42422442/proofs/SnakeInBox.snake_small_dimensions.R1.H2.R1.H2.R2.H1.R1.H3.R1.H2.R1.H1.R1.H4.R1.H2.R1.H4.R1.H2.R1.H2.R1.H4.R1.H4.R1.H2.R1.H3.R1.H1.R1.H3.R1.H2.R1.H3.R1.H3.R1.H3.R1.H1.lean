import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s41511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 1153035864822644772) (lf 57349)) (node (lf 103915460059277) (lf 837764092583575568) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 1135039055815114792) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574823) (lf 17181597752) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5033271307) (lf 3359103) (lf 1071971073140834384) (lf 5033271307)) (node (lf 99517816152213) (lf 98959536488476) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 7822338320538517733428) (lf 729159) (lf 729159)) (node (lf 68727329300533) (lf 7674728314962298044424) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 945853788618653843) (lf 1008913529518686238) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 140200551866527) (lf 1135020364117164060) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1008922871206674496) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 7674584203072756809742) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 9298059819944828796958) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071984270166769830) (lf 950352989393338382) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3490077) (lf 103366039699506) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8781587019075087368230) (lf 1597579)) (node (lf 1564839) (lf 1008908577555300368) (lf 1564839) (lf 1564839)) (node (lf 62127843434513) (lf 7822257251347178405932) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 140751650029648) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 24740957921293) (lf 13086752784) (lf 1153049061915164752) (lf 24740957921293)) (node (lf 12752142502) (lf 927836086473162780) (lf 12752142502) (lf 12752142502)) (node (lf 761931) (lf 900822184887844922) (lf 761931) (lf 761931)) (node (lf 16443416757) (lf 747685508469276684) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805747849) (lf 1008900885470511148) (lf 10805747849) (lf 10805747849)) (node (lf 1613893) (lf 900806791724859422) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8855392028460266979400) (lf 876647) (lf 876647)) (node (lf 17249067261) (lf 1044923084413141012) (lf 17249067261) (lf 17249067261))) (node (node (lf 1324114368224616482) (lf 1008922877850550356) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893197963) (lf 9371954882630858309662) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 116012436684880) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309863) (lf 134153036365940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 855787295239290930) (lf 11074084997)) (node (lf 1974445) (lf 1144024264971190288) (lf 1974445) (lf 1974445)) (node (lf 132505178595529) (lf 7822338316140471222316) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792527921232) (lf 1044923083607834632) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 112161729912964) (lf 94568939094044) (lf 112161729912964) (lf 112161729912964)) (node (lf 138001394393267) (lf 102258876825628) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 9371864826031473524794) (lf 2056403) (lf 2056403)) (node (lf 8389615675) (lf 846767998806310924) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279038238836817932) (lf 102265520652346) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 9297933719155262193694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9298239989218691383372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 936852086518841364) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 98959536390160) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 1135006070465789992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1098994318561935396) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 7674593222366639472676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 140750642249784) (lf 13355835527)) (node (lf 31339638579237) (lf 1144046255204073488) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 7600896326860307644468) (lf 1990867) (lf 1990867)) (node (lf 17248952553) (lf 7674611221371986198536) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892837519) (lf 139648916504604) (lf 13892837519) (lf 13892837519)) (node (lf 103916332548268) (lf 139646432968732) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389369885) (lf 954873077803057216) (lf 8389369885) (lf 8389369885)) (node (lf 1711436586065690716) (lf 1062952875548573708) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 999903581619609754) (lf 112161125400640) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120437257) (lf 7822257243650597011486) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 950352988990685192) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 1071946882005975076) (lf 3211535) (lf 3211535))) (node (node (lf 129205167038635) (lf 900806791724777488) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 139646432968744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 140751649718314) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195205) (lf 1044925280483213348) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 1153051257985663012) (lf 90119)) (node (lf 15906218149) (lf 1144008871808172048) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 810742495222071340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 129756533588076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403029131) (lf 3473791) (lf 1071984267280367720) (lf 10403029131)) (node (lf 134702859460773) (lf 112155286634524) (lf 134702859460773) (lf 134702859460773)) (node (lf 974931) (lf 8855364995867386429492) (lf 974931) (lf 974931)) (node (lf 112434676543674628493180980) (lf 9002947931467330224136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 1144003926154002462) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325151) (lf 1135023662652096540) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1080987063388209216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 936852086116188174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 936859236700815496) (lf 8855355976573503766558) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129453998121) (lf 950352989795991572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 12617777208) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3473761) (lf 801734195918815274) (lf 1089541)) (node (lf 1958079) (lf 112155286831120) (lf 1958079) (lf 1958079)) (node (lf 62128917192781) (lf 900814488306450476) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 846753704886501384) (lf 17114718439) (lf 17114718439))) (node (node (lf 80999653353768227677749252) (lf 116553870237712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 1135001672419213340) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 1008908577555349562) (lf 614427) (lf 614427)) (node (lf 9298262528114529304756) (lf 882793497290637324) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1310856) (lf 837768490630152227) (lf 1310856) (lf 1310856)) (node (lf 97926681115943860034904130) (lf 1008893184392364062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 9371954905720602493000) (lf 1925349) (lf 1925349)) (node (lf 17249067233) (lf 846766899831537684) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368199) (lf 1144037463741677664) (lf 1368199) (lf 1368199)) (node (lf 44535388921869) (lf 810742494416699432) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 129757338665068) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 1062957274937262148) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 140750106279986) (lf 13221601413)) (node (lf 11289920815357093109794) (lf 1080976068271767568) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 132506252353741) (lf 8265096202707324796972) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 846766899026231304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43432789811215) (lf 10939269148) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610987) (lf 954865381221548060) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 8265096210403906191418) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 1153014972490792972) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 954865386523361338) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 7379508364282998194206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 9298113889528636407886) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 140750106034196) (lf 3514795) (lf 3514795))) (node (node (lf 10920940888539839889416) (lf 112155286536208) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 112713566560397) (lf 954865381221548072) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 116009617260582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391803) (lf 6567806592340562624548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293829) (lf 3309941) (lf 140753326932024) (lf 22541129293829)) (node (lf 64324987412517) (lf 810734797835190300) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 9297996781644673400884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 855758700152291336) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 1135011022429913260) (lf 1008916274136809500) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832804045) (lf 1144024264971190336) (lf 14832804045) (lf 14832804045)) (node (lf 141304224768237) (lf 7674701295563557027852) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15033704606) (lf 113262784528448) (lf 15033704606) (lf 15033704606)) (node (lf 99135164195684672269221896) (lf 9371783745845017919518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 950340894631034892) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 103365234393126) (lf 3375377) (lf 3375377))) (node (node (lf 1417261) (lf 1134993975837704208) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1135019264605519912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1098994319501459506) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 855787294299766820) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1044926379994841126) (lf 1204357)) (node (lf 103915460010125) (lf 1008905279020367888) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 8264952087519248678956) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 17181696188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 13086457872) (lf 1099008064067895404) (lf 11476787339)) (node (lf 1098981675319574692) (lf 131948911853596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 581655) (lf 8855392017465150701620) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 1153049057083326472) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 107214866432040) (lf 12147925139) (lf 12147925139)) (node (lf 21475369022) (lf 1144037459110920220) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564942032) (lf 1144046255204073536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 8707800029585975410702) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125906229436549) (lf 1144026463994478627) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8265069173412979130398) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 122606553661476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195173) (lf 134151156957240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1098971775351849002) (lf 1409392645)) (node (lf 16040419495) (lf 131948912050192) (lf 16040419495) (lf 16040419495)) (node (lf 53331750363153) (lf 1008900880973955116) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 7010402333927667777544) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098436) (lf 131954482479120) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11585104749883086422042) (lf 900818886352863260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 7822320309438543102010) (lf 1810643) (lf 1810643)) (node (lf 17181868264) (lf 1098966279404814348) (lf 17181868264) (lf 17181868264))) (node (node (lf 3959660571) (lf 107214463828020) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 6641602572536254922782) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 8265069198701746569292) (lf 1925351) (lf 1925351)) (node (lf 141304224686305) (lf 846774596413046804) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 31338833174565) (lf 1144046257687216240) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 918828887084204072) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 17181696160) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 140751448309840) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 127555966140472) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 1080977167783411728) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898670284) (lf 9298167914032467279916) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194321) (lf 1153011673687425032) (lf 16175194321) (lf 16175194321))) (node (node (lf 9961593089371192508422) (lf 113262784528412) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227824150620029082) (lf 1144016568389681180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 8855446063959214129210) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 103363488710668) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399830) (lf 1080971125435793466) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 8264952079822667284510) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 9372081009808703979598) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 801730904363253796) (lf 3293449) (lf 3293449))) (node (node (lf 10994736881380184383522) (lf 131948911755280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724033677) (lf 1144016568389681192) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 116011094589482) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375425) (lf 9002776810074652622884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 1098982775300456510) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 918821190502694940) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 927840484519837748) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 882808890184990728) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250851336) (lf 89620801388574) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 69823350956091) (lf 927853678659469340) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 1080976068271767616) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 8707800028486463782924) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 417827) (lf 123158389325888) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 954849988058808350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 116011094343692) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 93469226237994) (lf 3490065) (lf 3490065))) (node (node (lf 59926403915789) (lf 4295294992) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 1144027563506122792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167116) (lf 116011227922488) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490121) (lf 1071960076413943844) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1062952877293404198) (lf 1204359)) (node (lf 1400999) (lf 900822184887795728) (lf 1400999) (lf 1400999)) (node (lf 62127843434569) (lf 837764092986343468) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 140751649931332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 107213926793232) (lf 8707800055974254477374) (lf 1155085)) (node (lf 12752142502) (lf 837764092583575580) (lf 12752142502) (lf 12752142502)) (node (lf 14899888326) (lf 9371954894725486215220) (lf 14899888326) (lf 14899888326)) (node (lf 16980549845) (lf 8781289767206029213708) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295670933) (lf 810742501865848876) (lf 14295670933) (lf 14295670933)) (node (lf 614467) (lf 774706000279437342) (lf 614467) (lf 614467)) (node (lf 843877) (lf 8855355999663247949896) (lf 843877) (lf 843877)) (node (lf 1153061709118423230) (lf 765699907515662356) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1026919682161262724) (lf 1008919579315667022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 9298113863140357341214) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 14966587448) (lf 15638257865) (lf 15638257865)) (node (lf 3326245) (lf 114361827065936) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 140750106214442) (lf 4630683653)) (node (lf 16040583335) (lf 927851479636181008) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 7822320301741961707564) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 738678308946083848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112159649513604) (lf 139651063988240) (lf 112159649513604) (lf 112159649513604)) (node (lf 105016045559963) (lf 1008905279020367900) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827019) (lf 7600977394952135344186) (lf 1827019) (lf 1827019)) (node (lf 2097384) (lf 846766899294666764) (lf 2097384) (lf 2097384))) (node (node (lf 12550660251) (lf 1135014320561684532) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 7527046288075924013086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 9298113888429124780108) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 855765297222058004) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 1080958476085461032) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 116009483042852) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 1099008062188847212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 17181409336) (lf 2617368583)) (node (lf 16308986035) (lf 1144030862041055248) (lf 16308986035) (lf 16308986035)) (node (lf 942163) (lf 9372080991117006307372) (lf 942163) (lf 942163)) (node (lf 141303419347153) (lf 8560036922513145774088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706443) (lf 131952334995484) (lf 13892706443) (lf 13892706443)) (node (lf 103916399665325) (lf 116553870213148) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369941) (lf 9372026955618059157562) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 855787292689154060) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 1144016568389754938) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 837756396404949022) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 9372081013107238862932) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 882795697656070180) (lf 3244301) (lf 3244301))) (node (node (lf 12550774955) (lf 774706000279355408) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 116553870213160) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1044951123436044330) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 9002812838871671652388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109960357789828) (lf 3441021) (lf 1062957276816310340) (lf 109960357789828)) (node (lf 11363716796102272647188) (lf 1080950779503951900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269653364884) (lf 1135006070465888308) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 1098981672299167752) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 927848736225869854) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 1135019264605519900) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 1008919572671742016) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 738678309348737038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 139648916504640) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 1144001175226941470) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1098994316951322636) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 1062942981286101034) (lf 3375389) (lf 3375389))) (node (node (lf 11611234445) (lf 123151745089552) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967751) (lf 1144030862041055272) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 127557509644344) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375437) (lf 8560226089090658467876) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 8707908128071660404772) (lf 90117)) (node (lf 130303739125901) (lf 94562295316496) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1144046255204073512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856897103) (lf 17181696056) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2885804043) (lf 3383707) (lf 1098992670905106512) (lf 2885804043)) (node (lf 134702322573477) (lf 102258474024988) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 9298077846437966217268) (lf 974937) (lf 974937)) (node (lf 68727329169461) (lf 8560226073697495678984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 1564831) (lf 1144027563506122780) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 1080980466318344256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872510601273245884) (lf 1153011674090078222) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88255274414894044227608610) (lf 927853686511222860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 9371846796239801221150) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 116008006647822) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1044932980823097394) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1153035864956862502) (lf 1335443)) (node (lf 1368207) (lf 1135009369000722448) (lf 1368207) (lf 1368207)) (node (lf 53331750395977) (lf 8264979109117012951084) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1099008065611399276) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143965709) (lf 112163272884240) (lf 1153051260938453072) (lf 42333143965709)) (node (lf 35737953542185) (lf 954857684640038940) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 918836583665762362) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 765699906978791436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10738630792) (lf 1135001675037114412) (lf 10738630792) (lf 10738630792)) (node (lf 46734412161093) (lf 918821190502776862) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 9298113886230101524552) (lf 942183) (lf 942183)) (node (lf 141304359002353) (lf 1062937482922655764) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10847144904496058220550) (lf 1080980471888609364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 9298239963929923944478) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 122609506451536) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 17181409440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 1062952878098710578) (lf 13221568645)) (node (lf 1966252) (lf 927853678659469328) (lf 1966252) (lf 1966252)) (node (lf 132506252353743) (lf 9298077842039919706156) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 1062937482117349384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 107213926793244) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 900822184887795740) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 7822347331036307374138) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 7674593209172499939340) (lf 8523833459) (lf 8523833459))) (node (node (lf 10478164980977407000588) (lf 107214866481210) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 9371720695450234617886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 9372081008709192351820) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1044938477575929876) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999369) (lf 102258473926672) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 1144013269854748712) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930661) (lf 1099000915631702052) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227961) (lf 8560036937906308562980) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13356032135) (lf 3359091) (lf 1044949469739221048) (lf 13356032135)) (node (lf 31339638579221) (lf 1144052852273938448) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 7822257255745224917044) (lf 1728659) (lf 1728659)) (node (lf 16175145169) (lf 7674647250169005228040) (lf 16175145169) (lf 16175145169))) (node (node (lf 927828394254614662) (lf 139651063988252) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1135011022429913260) (lf 918844280247222300) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305045) (lf 1008916274136809536) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 1071960074803331084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 999903581619609742) (lf 112155286855744) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 8264979101420431556638) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 950373879711924232) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 1098968479770247204) (lf 3244303) (lf 3244303))) (node (node (lf 12550758539) (lf 954849988058529808) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1135017065582231592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 116010422566962) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227973) (lf 1062939679261130788) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 1153055656032239652) (lf 77978150488493595035746308)) (node (lf 12684992653) (lf 837768490630152208) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 7379508371979579588652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 129757338894444) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11476770955) (lf 3506559) (lf 1099005865044639848) (lf 11476770955)) (node (lf 134702859460757) (lf 113254932480028) (lf 134702859460757) (lf 134702859460757)) (node (lf 679959) (lf 9298086853637220974644) (lf 679959) (lf 679959)) (node (lf 13724936101521842143284) (lf 1153035862943596552) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190509573) (lf 1144021518340046878) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028280) (lf 1144030862041055260) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1135030259721961536) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 1062952875682791438) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413499013) (lf 954875284275494988) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 9298077834343338311710) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 116011094409236) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 104464342564920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3490145) (lf 9002812842170206535722) (lf 872488965)) (node (lf 1958031) (lf 113254932676624) (lf 1958031) (lf 1958031)) (node (lf 53331750395921) (lf 918828887084367916) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 7010393326728413020168) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 116561319460880) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576115755) (lf 1144008871808172060) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 1080966172667019322) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 1044923083876270092) (lf 8523800691) (lf 8523800691))) (node (node (lf 10738630792) (lf 837768491234181172) (lf 10738630792) (lf 10738630792)) (node (lf 97926681079912863791333380) (lf 1080950779504033822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 9372026963314640552008) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 9002749779680795328532) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1892519) (lf 1135039058432458864) (lf 1892519) (lf 1892519)) (node (lf 59928551710789) (lf 837764092583575592) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 134154579869812) (lf 7449960523) (lf 7449960523)) (node (lf 3244331) (lf 1044949473497514064) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 9003074055346641010738) (lf 11074183301)) (node (lf 11289920812058490978322) (lf 1144026463994478608) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353737) (lf 9298113870836938735660) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 7674584199774221926408) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789794827) (lf 13086752796) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816351084699) (lf 1008908577555300380) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 8855392020763685584954) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 801717703244398604) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654419468) (lf 954870335869190202) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 7527082316872943042590) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9371900865823608832078) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1153055654958497812) (lf 3178761) (lf 3178761))) (node (node (lf 10920940896786378440712) (lf 113254932381712) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130305886871693) (lf 1008908577555300392) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 140751649685542) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506491) (lf 765702100364902436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 140753863868472) (lf 40134926016521)) (node (lf 64324987412501) (lf 837756396002066460) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 9371783757939645825076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896947) (lf 936823494652919816) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 810734798842003486) (lf 44531361882121) (lf 44531361882121)) (node (lf 138551150149804) (lf 1080973869248479260) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353237) (lf 927853678659469376) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768189) (lf 1153025967607234572) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 303139) (lf 116559171977280) (lf 303139) (lf 303139)) (node (lf 99135754491495030974873608) (lf 900806791725056030) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9003074085041038983332) (lf 950352989259120652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 936839992696242214) (lf 3408145) (lf 3408145))) (node (node (lf 24741897609229) (lf 1144001175226662928) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1144026463994478632) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1099000916571226162) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375433) (lf 936852087592583204) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 140748628885542) (lf 1335429)) (node (lf 130303739076749) (lf 1135006070465789968) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 8855247897879028072492) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 950373883335802942) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 107212987154448) (lf 140753327587436) (lf 13624270987)) (node (lf 1098981675319574676) (lf 138546786926620) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974871) (lf 9371900851529957670964) (lf 974871) (lf 974871)) (node (lf 139104664576213) (lf 846754804666581004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 10939269160) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028280) (lf 1135039055815114780) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714698912) (lf 1144052852273938496) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358985919) (lf 8781587005880947834894) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 810742502000967812) (lf 1144026463994478659) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302231115) (lf 9371873817837565493278) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 116009886548010) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227941) (lf 17181179960) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 855787294702420010) (lf 2483134469)) (node (lf 16040583339) (lf 138546787123216) (lf 16040583339) (lf 16040583339)) (node (lf 62127843385361) (lf 1080958476085624876) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 7674485120582419595272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 138549404860432) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124557991190806554) (lf 918833285130780700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 8265042167208377647162) (lf 1810635) (lf 1810635)) (node (lf 17181868264) (lf 140748226920460) (lf 17181868264) (lf 17181868264))) (node (node (lf 3959676955) (lf 927848737702264884) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 6862963501421172195358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 8855365009061525962828) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 9002812830075578630164) (lf 17248952545) (lf 17248952545))) (node (node (lf 22542605918217) (lf 1144046255204073539) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 927836086473162792) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 950352990869733412) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1062977066146562152) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3342703) (lf 129754989428792) (lf 1105927)) (node (lf 102816485367955) (lf 1008922871206674448) (lf 102816485367955) (lf 102816485367955)) (node (lf 1080987069898670280) (lf 9371954890327439704108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347177) (lf 747672308692598792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9961593097067773902854) (lf 116559171977244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9224227824150619963546) (lf 109955995140124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 9298167921729048674362) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 1062926485121597452) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399822) (lf 1135009371618508858) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 8855247890182446678046) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 9298167936022699835476) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 90170691354660) (lf 3326217) (lf 3326217))) (node (node (lf 10994736873683535806474) (lf 138546786828304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 109955995140136) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091627) (lf 950363986388828202) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 801730897383931940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 140750240579646) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 927828389891653660) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 954862082686713908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 936852085713534984) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225023080250834952) (lf 107212987432990) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 69823350956063) (lf 954875276826345500) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 1135019264605519936) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 8781587004781436207116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1351843) (lf 131952334995520) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 1008893184392560670) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 950367282910494732) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 103365502828586) (lf 3522833) (lf 3522833))) (node (node (lf 1351139264859242508) (lf 112155286634512) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 100949364644900102929465358) (lf 1008922871206674472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 122608297689144) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244363) (lf 1098981674178215972) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 140750106181670) (lf 1597575)) (node (lf 1564843) (lf 918836583665713168) (lf 1564843) (lf 1564843)) (node (lf 44535523123217) (lf 7379535393577343860780) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 1044951125986181200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944059559947) (lf 107214463729680) (lf 1153035866567475262) (lf 15944059559947)) (node (lf 1556658) (lf 94562295316508) (lf 1556658) (lf 1556658)) (node (lf 6510288981) (lf 9298239976024551850036) (lf 6510288981) (lf 6510288981)) (node (lf 16980549813) (lf 720657313635139596) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087049461892) (lf 94562295316515) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 810734797835272222) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 7822347338732888768584) (lf 876645) (lf 876645)) (node (lf 9445881521099197104318) (lf 801728704534691860) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113556504708) (lf 1135020368882270286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 9371900839435329765406) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 14161510560) (lf 16175145189) (lf 16175145189)) (node (lf 3162407) (lf 127555966599272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 103366038847538) (lf 4630814725)) (node (lf 16040386703) (lf 954873077803057168) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 8265042159511796252716) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 765699906710355976) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891447050372) (lf 89620801110044) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001528627387) (lf 1080962874132037660) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056415) (lf 7822338323837052616762) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 7674584201973245181964) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1144013269854748707) (lf 12550627475) (lf 12550627475)) (node (lf 125907571875973) (lf 7822194193255813709854) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 9371900864724097204300) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1098959680723943444) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241161) (lf 86863432089616) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 1135001672419213352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 122606552809508) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 140753327358060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 936853181466918968) (lf 9597689991)) (node (lf 16308920467) (lf 1080987063388209168) (lf 16308920467) (lf 16308920467)) (node (lf 679955) (lf 837768491032854580) (lf 679955) (lf 679955)) (node (lf 17248952557) (lf 8707610875103090622472) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671480967) (lf 131954482479132) (lf 10671480967) (lf 10671480967)) (node (lf 139100906021045) (lf 123151745286172) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820701) (lf 9372080998813587701818) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 882808890453426188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 7379535385880762466334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 9372026976508780085344) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 936838893184614436) (lf 3293453) (lf 3293453))) (node (node (lf 11611234443) (lf 810734797835190288) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 123151745286184) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1062965521945559082) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 1153019372147982372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3473789) (lf 140750643232836) (lf 1138699)) (node (lf 103915996995749) (lf 1134993975837704220) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 1144013269854847028) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415221) (lf 140750105935880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403094675) (lf 954852741804097566) (lf 10403094675) (lf 10403094675)) (node (lf 17114325179) (lf 1144026463994478620) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 1080977167783411776) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 103364831592462) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 139651063988288) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 7822320294045380313118) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 140746884276236) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1098971778305130538) (lf 3391773) (lf 3391773))) (node (node (lf 15906218155) (lf 131948911853584) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967695) (lf 1080987063388209192) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 129756532932664) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391821) (lf 8707800041680603316260) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 8781695104366632828964) (lf 155653)) (node (lf 12684992677) (lf 954857684640038928) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 1144052852273938472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 116011631607876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5033517067) (lf 3408255) (lf 140751448539216) (lf 5033517067)) (node (lf 134702322573461) (lf 4295295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 9371864822732938641460) (lf 729111) (lf 729111)) (node (lf 13724936101522781798452) (lf 8707800026287440527368) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190509587) (lf 1134996726899245086) (lf 46731190509587) (lf 46731190509587)) (node (lf 2089151) (lf 1008922871206674460) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 1135023662652096576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 7674593210272011567118) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 954875276826345507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 7822338308443889827870) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243881) (lf 122605076414478) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359007) (lf 1098976176351641650) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3408225) (lf 8707908129171172032550) (lf 1597587)) (node (lf 1958055) (lf 1144016568389681168) (lf 1958055) (lf 1958055)) (node (lf 62127843418185) (lf 9297996777246626889772) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 140753327775852) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217707533) (lf 116553869975568) (lf 1153052360450097232) (lf 42334217707533)) (node (lf 171528109367348) (lf 1008900880973791260) (lf 171528109367348) (lf 171528109367348)) (node (lf 761883) (lf 927843783054721082) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 801728703997820940) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1310868) (lf 1135014320024813612) (lf 1310868) (lf 1310868)) (node (lf 55531042054213) (lf 927828389891735582) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 9371900862525073948744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002337) (lf 6567779561946705330196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10847144904496058220550) (lf 1144030866671910996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 9372026940224896368670) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 127558315409512) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 1071961175657136190) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 1071960077353467954) (lf 10000375941)) (node (lf 1466419) (lf 954875276826345488) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 9371864818334892130348) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194349) (lf 6125057697579801018376) (lf 16175194349) (lf 16175194349))) (node (node (lf 17043571204107) (lf 102265520603164) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015911276715) (lf 918836583665713180) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 9298086856935755857978) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 765688906225369100) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654468628) (lf 900827140340645946) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412634141899923931268) (lf 6862999530218191224862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8265096221399022469198) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1062952876085444628) (lf 3326211) (lf 3326211))) (node (node (lf 10920724715757726105608) (lf 4295196688) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912724082829) (lf 102258876825640) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 140751649669156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277113) (lf 8781397866791225835556) (lf 3277113) (lf 3277113)))) (node (node (node (lf 891803995215036551) (lf 3178869) (lf 1062963868517138488) (lf 891803995215036551)) (node (lf 64325255864371) (lf 86864103194652) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 8264979113515059462196) (lf 1744981) (lf 1744981)) (node (lf 17248952529) (lf 9002812823478508863496) (lf 17248952529) (lf 17248952529))) (node (node (lf 9346855575561) (lf 107212987236382) (lf 9346855575561) (lf 9346855575561)) (node (lf 138551150198964) (lf 927851479636181020) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101305037) (lf 1080973869248479296) (lf 15101305037) (lf 15101305037)) (node (lf 1711436585663037532) (lf 1098981672567603212) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999903581552459918) (lf 112163272884288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874249) (lf 8855274911780210950174) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1004417075240370184) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 140748495519780) (lf 3293455) (lf 3293455))) (node (node (lf 15772115115) (lf 1008893184392282128) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 1144024264971190312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 122607492333618) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260741) (lf 1098968476816965668) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 103365233541158) (lf 1106053)) (node (lf 15906349229) (lf 98960341893136) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 7527082324569524437036) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 134154580099188) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624254603) (lf 3539327) (lf 140753059151976) (lf 13624254603)) (node (lf 134702322458773) (lf 116553870016540) (lf 134702322458773) (lf 134702322458773)) (node (lf 778263) (lf 9371873829932193398836) (lf 778263) (lf 778263)) (node (lf 16980549875) (lf 8707908112678497615880) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801187861) (lf 94568939094056) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028280) (lf 1080987063388209180) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474209) (lf 1144037459110920256) (lf 141302345474209) (lf 141302345474209)) (node (lf 14093884494345342271550) (lf 140750105985038) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125906229502117) (lf 1080976073842098252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 9371864810638310735902) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282160193960349040680) (lf 1062965520469164052) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 114359947362360) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 103365501976618) (lf 2483101701)) (node (lf 12819194023) (lf 116553870213136) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418129) (lf 927836086473326636) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 7674476113383164837896) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 123158389325840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909018) (lf 837768490630152220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 1135009369000771642) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 1062937482385784844) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 878304193998700596) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1134993975837786142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 9372081006510169096264) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1153011674492731412) (lf 17249050865) (lf 17249050865))) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 94562295316520) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 134155385176180) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 1062963872007028816) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 104466221613112) (lf 13221666949)) (node (lf 12550840499) (lf 954876376337989648) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322191048) (lf 9371900847131911159852) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363537) (lf 8560027915313891016712) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 43432789794823) (lf 109962102112284) (lf 43432789794823) (lf 43432789794823)) (node (lf 7010609527555859234970) (lf 1080966172666970140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 9298113878533520130106) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 846774595876175884) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 7600869293167915466782) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9371954909019137376334) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 747687708834709540) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 116553869918224) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1080966172666970152) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 950357389318963242) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522875) (lf 846770199440212004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 936853188714823742) (lf 9740061023700435124228)) (node (lf 31339638464533) (lf 86865713807388) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 900818886352961588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 1044909887320424456) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035389073414974177288) (lf 878300893987373086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564735) (lf 1135017065582231580) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 954875276826345536) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245757) (lf 7674728317161321299980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 319523) (lf 116561319460928) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 918821190502973470) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 950357387305697292) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 1044926383753330726) (lf 3440913) (lf 3440913))) (node (node (lf 59926403964965) (lf 94560953106448) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 954876376337989672) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 140751649783858) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408201) (lf 1044938478649671716) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 936852087726800934) (lf 1597573)) (node (lf 130304812884109) (lf 1144013269854748688) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 9297969755648862617644) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735783) (lf 950373883738456132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 13086556176) (lf 140753461805166) (lf 13624500363)) (node (lf 1098977826827436180) (lf 139646432772124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 8855446060660679245876) (lf 1728711) (lf 1728711)) (node (lf 139104664576181) (lf 7010402336126691033100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 123158389325864) (lf 12147925125) (lf 12147925125)) (node (lf 21475369016) (lf 1144046255204073500) (lf 21475369016) (lf 21475369016)) (node (lf 1153045214564941984) (lf 7600977402648716738632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887615) (lf 1153035863346249742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026919682631049378) (lf 1144026468625399884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7181295691) (lf 8265096195010743402526) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960214593576) (lf 122606956314666) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260709) (lf 104466222415934) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 936852087995236394) (lf 4630618117)) (node (lf 16040419471) (lf 139646432968720) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192721) (lf 1135001672419377196) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 846758102933078024) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 138551552344080) (lf 112711552835717) (lf 112711552835717)) (node (lf 105016045559987) (lf 927840484519739420) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 9298059835337991585850) (lf 2056413) (lf 2056413)) (node (lf 2097396) (lf 6567779557548658819084) (lf 2097396) (lf 2097396))) (node (node (lf 10671579283) (lf 1008913530995081268) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 774706001621647390) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 8265096220299510841420) (lf 1892547) (lf 1892547)) (node (lf 1157564759124345056) (lf 1153019371074240532) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 57727112241189) (lf 1144046259834699888) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 954857684640038952) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 950357388916310052) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 1099005863165591656) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 130854501072952) (lf 1006706695)) (node (lf 133603213615283) (lf 1080980466318344208) (lf 133603213615283) (lf 133603213615283)) (node (lf 1080987069898653896) (lf 9298239971626505338924) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 846767998537875464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480971) (lf 116561319460892) (lf 10671480971) (lf 10671480971)) (node (lf 9224218816401005428890) (lf 112155286831132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321693) (lf 9371954898024021098554) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777367054) (lf 1135014320964337722) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 9297969747952281223198) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 9371954912317672259668) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 103365100175396) (lf 3178765) (lf 3178765))) (node (node (lf 90068884532266470469812234) (lf 139646432673808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323533) (lf 112155286831144) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 950367284923760682) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440961) (lf 846774597486788644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490004103) (lf 3391869) (lf 936856487249707076) (lf 13490004103)) (node (lf 11363446580124630417428) (lf 954849988058529820) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098999269653364932) (lf 1008905279020466228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1126034063570387122) (lf 1044938476770623496) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 1008918473160097820) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1144026463994478656) (lf 1040479) (lf 1040479)) (node (lf 139104664527037) (lf 1153035863212032012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 138549404860480) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1080950779504230430) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 950373879980359692) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 882798996190953514) (lf 3277077) (lf 3277077))) (node (node (lf 11611234469) (lf 113254932480016) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 1080980466318344232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 116012436029496) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293515) (lf 140750106165284) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 8560226090190170095654) (lf 1204363)) (node (lf 1400975) (lf 927843783054671888) (lf 1400975) (lf 1400975)) (node (lf 62128917192783) (lf 7527109346167288709164) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 1062965524495695952) (lf 17114734831) (lf 17114734831))) (node (node (lf 42333143932939) (lf 107214866432016) (lf 1153035866970128452) (lf 42333143932939)) (node (lf 1458342) (lf 900814488306286620) (lf 1458342) (lf 1458342)) (node (lf 5973385289) (lf 9372026952319524274228) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 846758103201513484) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563219) (lf 94568939257900) (lf 2080563219) (lf 2080563219)) (node (lf 1630403) (lf 837756396002148382) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 8855365006862502707272) (lf 942181) (lf 942181)) (node (lf 1153061708313116862) (lf 87970862792724) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1368103) (lf 1144027568137027662) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 8855446048566051340318) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 14966816928) (lf 15638241481) (lf 15638241481)) (node (lf 3211559) (lf 129754989854828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 1098976173398360114) (lf 9463472261)) (node (lf 16040583311) (lf 1008916274136809488) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595533) (lf 9298059827641410191404) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662171728) (lf 103364831543304) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 112161729912970) (lf 107212987154460) (lf 112161729912970) (lf 112161729912970)) (node (lf 103916399648939) (lf 1135006070465789980) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 8265060181606887161914) (lf 1826971) (lf 1826971)) (node (lf 8523849851) (lf 9002749775282748817420) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627467) (lf 1144013269854871604) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 8855446073854818779212) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 140747420925972) (lf 3227907) (lf 3227907))) (node (node (lf 31338833158153) (lf 2684583952) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 1144008871808172072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 950373881590972452) (lf 15772246187) (lf 15772246187)) (node (lf 3506485) (lf 747687701855387684) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 140750239547448) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 1135030259721961488) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 7379535397975390371892) (lf 1745107) (lf 1745107)) (node (lf 16175177937) (lf 8781397851398063046664) (lf 16175177937) (lf 16175177937))) (node (node (lf 113810124955783) (lf 138549404860444) (lf 113810124955783) (lf 113810124955783)) (node (lf 139100906021037) (lf 131948912050204) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 918844280247222336) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 936852085981970444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 109962102112320) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 7527109338470707314718) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9372081019704308629600) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 1044925284241702948) (lf 3326221) (lf 3326221))) (node (node (lf 15772000427) (lf 837756396002066448) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 131948912050216) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1071972721200316458) (lf 130307900154029) (lf 130307900154029)) (node (lf 3547567) (lf 103365099323428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1044949475376562256) (lf 1006739467)) (node (lf 103915996995733) (lf 1144001175226662940) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 9298059832039456702516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64329148440629) (lf 7674701293364533772296) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 12819325087) (lf 1008919572671741980) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 1135020364117164096) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345000124) (lf 936836692953399310) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 918844288233209928) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 8265042151815214858270) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 140751649472524) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 140748898172970) (lf 3440925) (lf 3440925))) (node (node (lf 95119232770189) (lf 138546786926608) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 1135030259721961512) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 134154579509304) (lf 1957999) (lf 1957999)) (node (lf 3440973) (lf 8781587017975575740452) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 8781713118765142343716) (lf 548869)) (node (lf 11611185293) (lf 1135001672419213328) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 6862999537914772619308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 116012436914256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9597722763) (lf 3441023) (lf 1062977068025610344) (lf 9597722763)) (node (lf 103915996881045) (lf 109955994943516) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 7822347327737772490804) (lf 680007) (lf 680007)) (node (lf 13724904574675183108148) (lf 8781587002582412951560) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801122323) (lf 1135014319085289502) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325151) (lf 1080980466318344220) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1144030862041055296) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 936826793187803150) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 954875282128011340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747652) (lf 8265060166213724373022) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454227497) (lf 116009215361044) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408159) (lf 140749435043890) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 1564815) (lf 109955995140112) (lf 1564815) (lf 1564815)) (node (lf 44535388905489) (lf 9371783753541599313964) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452495) (lf 720652915320127496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42334217805837) (lf 116559171977232) (lf 1153055658985029712) (lf 42334217805837)) (node (lf 171527639564328) (lf 1080958476085461020) (lf 171527639564328) (lf 171527639564328)) (node (lf 1007691) (lf 954865381221597242) (lf 1007691) (lf 1007691)) (node (lf 139104664330421) (lf 103364831576076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1212552) (lf 1144021519279570988) (lf 1212552) (lf 1212552)) (node (lf 46734143692805) (lf 954849988058611742) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581)) (node (lf 17249067249) (lf 738671706507608084) (lf 17249067249) (lf 17249067249))) (node (node (lf 1324114368157466630) (lf 1135030264486920288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 9372080983420424912926) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 129756533358700) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1098982773421408318) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 1098981675117740082) (lf 11074117765)) (node (lf 11289668610479358230546) (lf 1008918473160097808) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178579145) (lf 9298086849239174463532) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 738665109437841416) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 17043571204103) (lf 107214866432028) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015911211163) (lf 927843783054671900) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 9371873833230728282170) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 846770197829599244) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072873654468620) (lf 918841538850160698) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670170696942895236) (lf 810734798640676894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8855392031758801862734) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1098981673104474132) (lf 3350935) (lf 3350935))) (node (node (lf 10920940896786378440740) (lf 109955994845200) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130305886871749) (lf 927843783054671912) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 950352991003951142) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 1153012775078117412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3277173) (lf 140751447654456) (lf 1122313)) (node (lf 29140480991253) (lf 774706000279355420) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 8855274923874838855732) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 103363220275208) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 44531361898509) (lf 44531361898509)) (node (lf 138551150198956) (lf 954873077803057180) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980386013) (lf 1135017065582231616) (lf 16980386013) (lf 16980386013)) (node (lf 141304224768245) (lf 140750105968652) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 15100813471) (lf 113260637044800) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 9297996769550045495326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 140751649439752) (lf 16443547813) (lf 16443547813)) (node (lf 3326223) (lf 91270202982438) (lf 3326223) (lf 3326223))) (node (node (lf 8633913990596238000266) (lf 1080950779503951888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 954875276826345512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1062965522482430002) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293509) (lf 140748494667812) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 936839987327336486) (lf 1138821)) (node (lf 15906218125) (lf 954862082686615568) (lf 15906218125) (lf 15906218125)) (node (lf 44535523156041) (lf 7822230229749414133804) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182222) (lf 17181597884) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403045515) (lf 10938974224) (lf 1071986466303623276) (lf 10403045515)) (node (lf 846776247694688404) (lf 123151745089564) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974919) (lf 8265096207105371308084) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 8781695088973470040072) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981059645083369476) (lf 107213926793256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028280) (lf 1135030259721961500) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345375905) (lf 1135039055815114816) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457101795695841518534718) (lf 7674701296663068655630) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565637) (lf 1135019269370642508) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249731208) (lf 7822347315643144585246) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807456308923179341512744) (lf 116009483894820) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 127554087092280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 1062942977796014122) (lf 4630585349)) (node (lf 11476983951) (lf 123151745286160) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 954857684640202796) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 846754804398145544) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017453136196747268) (lf 131952334995472) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104751532957843482) (lf 98960341893148) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 1144016568389730362) (lf 1827037) (lf 1827037)) (node (lf 17248985321) (lf 1071944681640542220) (lf 17248985321) (lf 17248985321))) (node (node (lf 2080612379) (lf 98966985769012) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115943859833552900) (lf 1144001175226744862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 7822347340931912024140) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 801722101290909716) (lf 17249050849) (lf 17249050849))) (node (node (lf 15503515783) (lf 1144046255204073507) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162629) (lf 900814488306286632) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 17181597856) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1098992669026058320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 114361826410552) (lf 13221798021)) (node (lf 12148170899) (lf 1008919572671741968) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360118984) (lf 8855446056262632734764) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952559) (lf 8781388844198808289288) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961376916589078724614) (lf 113260637044764) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9224227824150620029098) (lf 1135009369000722460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 9371900854828492554298) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 9002812825677532119052) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960965571011592206) (lf 1080966176089964602) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 7822230222052832739358) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 9372026966613175435342) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 765702107344224292) (lf 3227913) (lf 3227913))) (node (node (lf 10994520700901422022666) (lf 123151744991248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323589) (lf 1135009369000722472) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 116009885696042) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3350935) (lf 7674611236765148987428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 1062953978281427006) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 900806791724777500) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 918833285130879028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846332147) (lf 140746615619592) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023080250851340) (lf 878304192522305566) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35738356244511) (lf 1144024264971190300) (lf 35738356244511) (lf 35738356244511)) (node (lf 1135030266232471756) (lf 1008918473160097856) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224719037) (lf 1153029266142167052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 123156241842240) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 927828389891932190) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 103363488931852) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 801734202898137130) (lf 3457297) (lf 3457297))) (node (node (lf 59926403964941) (lf 102258474024976) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 1080977167783411752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 14161510456) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424585) (lf 1062952877159186468) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1044938478783889446) (lf 1138823)) (node (lf 8707709974640019669132) (lf 102258876825616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 9371756731943835041836) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 1062965523690389572) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7453250302387237781643) (lf 94568939094032) (lf 140753864458356) (lf 7453250302387237781643)) (node (lf 1098981675319459988) (lf 810742494416699420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 9298167918430513791028) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 8707502790911056789516) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295408773) (lf 139651063988264) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 1144052852273938460) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 8265060189303468556360) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1153061709118554334) (lf 738678309751390228) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1026915284114751620) (lf 954876383787122766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8855392005370522796062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 116010423418930) (lf 16175145191) (lf 16175145191)) (node (lf 3309861) (lf 107764757299268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 1062952877561839658) (lf 2483200005)) (node (lf 12819161231) (lf 918844280247222288) (lf 12819161231) (lf 12819161231)) (node (lf 101553901350691461298487368) (lf 1144008871808335916) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913489) (lf 7674512142180183867400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567463469188) (lf 139648916504592) (lf 94567463469188) (lf 94567463469188)) (node (lf 105016045559979) (lf 954862082686615580) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 9371846811632964010042) (lf 1810587) (lf 1810587)) (node (lf 1999080) (lf 738667308461096972) (lf 1999080) (lf 1999080))) (node (node (lf 10671579275) (lf 1135006073083625524) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 7379472335485979164702) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 8855392030659290234956) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 103364025581588) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 1144052854756982908) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 1008900880973791272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1004400584444756004) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1071986464424575084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 134153036005432) (lf 2617319431)) (node (lf 12550824083) (lf 1135023662652096528) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 9372026947921477763116) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 7674593206973476683784) (lf 16175177961) (lf 16175177961))) (node (node (lf 113810124955787) (lf 123156241842204) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227823600260169882) (lf 113254932676636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 9298239979323086733370) (lf 6241820749) (lf 6241820749)) (node (lf 16846250171) (lf 140746884055052) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 1144016568389681187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 9371756724247253647390) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 9372026969911710318676) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 855774099891798052) (lf 3195149) (lf 3195149))) (node (node (lf 10994736881380117200906) (lf 86864103194640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 113254932676648) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 950373881993625642) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473729) (lf 7674647265562168016932) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 1044942878306795588) (lf 13490004101)) (node (lf 11363716797751741530132) (lf 1008893184392282140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 990909030104334484) (lf 1080962874132135988) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 1062952875280138248) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 918841536971112478) (lf 1543675923) (lf 1543675923)) (node (lf 1564859) (lf 1080976068271767580) (lf 1564859) (lf 1564859)) (node (lf 778271) (lf 954876376337989696) (lf 778271) (lf 778271)) (node (lf 139104664395965) (lf 1153051256375050252) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1400995) (lf 138551552344128) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 1134993975837982750) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1062965519932293132) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 1044928582776586282) (lf 3293461) (lf 3293461))) (node (node (lf 12684992683) (lf 116553870016528) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644899552838074382) (lf 1135023662652096552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368015970476) (lf 122609505796152) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342667) (lf 1153029267752779812) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 8707800042780114944038) (lf 1335435)) (node (lf 1958059) (lf 954865381221548048) (lf 1958059) (lf 1958059)) (node (lf 53331750412305) (lf 7600896322462261133356) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 140751447679056) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559941) (lf 10939269136) (lf 1153051260133146692) (lf 15944059559941)) (node (lf 1556646) (lf 918828887084204060) (lf 1556646) (lf 1556646)) (node (lf 6510288969) (lf 9372080995515052818484) (lf 6510288969) (lf 6510288969)) (node (lf 16443547829) (lf 738678309214519308) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563207) (lf 107213926957100) (lf 2080563207) (lf 2080563207)) (node (lf 1663171) (lf 86865713889310) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 9371873840927309676616) (lf 827459) (lf 827459)) (node (lf 1148555359906676926) (lf 103364831641620) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1324080283297005574) (lf 1008922875703066708) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772278987) (lf 9298167906335885885470) (lf 15772278987) (lf 15772278987)) (node (lf 16175145161) (lf 122608298491966) (lf 16175145161) (lf 16175145161)) (node (lf 3227943) (lf 130854501482606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 140749434191922) (lf 10000343173)) (node (lf 1071961176328683662) (lf 1080973869248479248) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573321) (lf 9371846803936382615596) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662138960) (lf 936836692550746120) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891447050372) (lf 10939072540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916399648923) (lf 1144013269854748700) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 9298077849736501100602) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 1153011673955860492) (lf 8389615723) (lf 8389615723))) (node (node (lf 837756402512576650) (lf 1144021519816441908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 8855211861385427648542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 9371954907919625748556) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 855787293226024980) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 94560953008144) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939107644646129676) (lf 98960341893160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1004417077119418404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522869) (lf 846768000416923684) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 936856480001851448) (lf 13355786375)) (node (lf 1482805) (lf 1144037459110920208) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 7527109350565335220276) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 1153012773199069192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706439) (lf 138551552344092) (lf 13892706439) (lf 13892706439)) (node (lf 139100905971885) (lf 138546787123228) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241755165) (lf 927851479636181056) (lf 6241755165) (lf 6241755165)) (node (lf 1711436586065756252) (lf 1044938477039058956) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 999887088878043278) (lf 112155286831139) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729796874309) (lf 7600896314765679738910) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 9372081028500401651824) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 1062939682751217700) (lf 3162383) (lf 3162383))) (node (node (lf 102815948431499) (lf 86865713807376) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132676) (lf 138546787123240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1098994318964588586) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 936838887815708708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 1062963873886077008) (lf 2885787659)) (node (lf 134702859460787) (lf 94560953106460) (lf 134702859460787) (lf 134702859460787)) (node (lf 729171) (lf 9371846808334429126708) (lf 729171) (lf 729171)) (node (lf 68727329300565) (lf 1153025967338799112) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 1008895937332641822) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 1080977167783411740) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 1144027563506122816) (lf 1826975) (lf 1826975)) (node (lf 9445872513899808129212) (lf 1062937482520002574) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741763391493) (lf 927851487487967304) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035269) (lf 8855337962174994251806) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 122606285078542) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 97867272749106) (lf 3473693) (lf 3473693))) (node (node (lf 130303739125925) (lf 139646432772112) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 1144037459110920232) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 134155384815672) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457357) (lf 9002947946860493013028) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p41511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68e02c816b0a36068c28c8521030645848b5451b82d61e6c3ce886f10e21e3c3d481830a3645aa8b7ce730a3b07a40c88e4b02d608341058e850a3a38b28b6c0fd050a441a8b5c08303a545a62718478a2c707dc73941a182d606c40d051478322392c10c8e570362451a1e4c317076a0cba05fc4cb215a0f2405f5161a23a1e3a8afc8210fcd43f60c88e4b03d643f28a5d1350f1d07463c7886f0f4e0644725816b0452452c0e8484b87960f74265451d8b5201fc425851c8ba316a42e8515986aa009a8a7c07f015d44c618b846706591cfe07e81790322392c0b5825d05520af40cf8e610f3a34cc0e745d79d0e15cc2d6914e8a3b01fc0c88e4b02d614740e985a90bae3a1228ec7ab0e7e1ed428e8e570f1e064472580330bae3a142a790ab036239aa2ebc20d1ce514763ef878f0322392c0198e7d02ea456474185790a3a398c2eb825f22be458474091311d0a458c74086710cae155c18b85a106ba0e24196831d08ca42dc3545131862e06447258033108a1f7c2d49137076a44c4318832b1d120d748b3c5590b41458612f81911c9645847448e6b04da38dc07e9165809a11cc08d51618322458472551639d1245861378e6a8c87190c2d0515f84be064472585430a9e154c2aa8e851d123a04338831b216e1aa42398e6b04da38da2ebc57902ea0644725816b1ac635940c485430a9e154c2aa8e851d123a04338831b0a82175c8aed0ed0b4114763c781911c9600cc0b582ab22ba062428e8248a2bb0644725915b84c239aa8acc78f0322392c0198549215606fc7355157809a438a41fc86b107d45562d885f2a2a704f409d8026a2a301fc2d481d2a29f05bc3cd87a7034600240e9475790e21d5a8a6c7ab225234528a5c5ad1d0d1cde39b800a8e771cec00551498ac617ca8a3c16d0342067c2b980591d0e08d4719514590d6211a8a1c3170aa2119c197486982e6012c143819a8f6721bc3d94743898a0f92381c74310d11bee37d84b50e050d2618d8348a28315d42d0513f8fca219e42888668e7303e433481710fbe1ce43d9824aa27b01fc0e987ab0e7e1ed4125513b82e6011c1088192a26f16a40b79136a2731e9c43787dea26f01fc1da9136a1f705cc87d51378b9e2114425c7390f4e074a3a3c747109544d6437879aa26705cc0278569033144c62a58317006a0ed419786830ba144be42285cea25b1e6c39c883b0b1944a639f879e907344642d487af0a4a1d1c41c511f863a0184200857b06b543f687e8e60a23316a40e851178be221962d985b5099506be2a08027035e0a7a0c8c86504be0642888c79d1a6721c43d448659a664464699911703224444432511782de44aa888c19122560aac88b4191a222440c7408173032a06440c95117a23e398a432d1172222440c7409129223e38dc74484670aa2398c33482470f661ce44328686a2570864730424781f2091a699cd331d1244a62b3911102e639cc1448194a24f1ecc43787c0a24b44743aa51238636013c2b48344a2370c6c0278569068d34ce72b91171c6e444473591031d020c5c2a8803908ce446c7418571037234cc34586d922461e6c39c87df10760cbc2c683a70c6217142fb8e84a24739ac0dc8571224305b40d04777821e1d0e3a187769a6706e42b8816d1a66219288dd1112236398c0b9855d032a447e13d8e72a23b21bc3d3511b82da445c71b911101f219a412587b30e7221948818e810aa2119c3435119844239f288bd117050e39ca88bc04b222244560b9819b222715741f4c5670d6d0f8e1f484b307c544461028e72a21f1744057910d90921d6e410875aa2171d64884c86b0fc5441e338825c8323012c71b80471c5a00a418b85430aba158c2b381911d063a1474483b508ce0cbc3ef87e30e721cfc3cd87a7108e441c730816f0b5201fc0f781d50ba20aa436c82e91ce5441e10f821d04323a1c7198e570ade441602c81a782da069a881c173009e15a40cb510190d61e4a87fc54f006e062287ec2bd1ce543ee2b3867104ba00440cd4d338e721e6c0d048358e7e20d42924d1d8f4e21bc42245fb89c6144a2fbc5f70a5217ea68ac16f00b2068a528c7691487220c3c24a39947234cc5218425081e294251ccd15148628fc2098a389a2b345468c84151a39345621684211a2934ce2198427083634ca521ca431492106451b4f439fda09cc7a150e580ae439287cc4f921ef117424c50f589f21ccc28a50f389f210ec1cc8404a1e313ec86550ef811607e405b50ed86ea1262875c5bb0c5d43a636b86d50a81439e85c8165026e009a872c5710349438e18d84730aca0d222ddc5bb0b72132a870c8250b2b21dc40845938b2a14642c950df89b611ac0a190dd902621b43be50db89aa050c28290d98ef6435e43b8824a1ab0e4c1dc50d38742102a404c4fd09311d263a48808891b124c2468708a1a313ec1a8839908721012867c6cd03b20b7416950cd89f210fc865c351081143261a884f9087e1012863c4f9088a139428850c58d9a1c02861c39907bd430627e86d30e3e42fe11a82d2a17b1c243c5882d11150b3e09882ac859b0b3c26482cca17715bc2d6860ca17304d40b245d98bb217a42a050b78bb617ac2a050b582720582859c6370c6a421a858c4f10936133c28350af89a210ac1dc50ad8112023426550ab82d60612854c0450171) (q (ReplayFast.packedGroup 6 0x93414d519f94fe04348c050b585f213fc85a50f5904642c2266c4f50cee1a645dd86bd21ea133427484e317622edc36f887510ee2094871d0e30a1143d634c8bbb0cee43d40968139163229fc270912b175945ce0f28540a1eb1a645dd90f5176e134c34e868f08ba13d487e8677121a243c5d68e57233221d458c887709fe0be441284990a0e127c5d7835321d2150426585bd05a543d634c8bbb0cee13e453f8bad22e643d458c919d85f242d28b9c4e102ce2c64097912b85e645ca87ed12b176a1a6487e519b8e12220444187d1061d43d65d69199176e43d4121519985e613dc8cbc4d31cae45dc43a848310ee2094283519589f23a028c9c303053546461a8838ca31f21dc43a518d89ee0bbc0998150a31721e48b8846ca31320948585187902e20b443e86dea30b0dc48c1c81110ee1fb28bfc6df21ae42c28b8c86d102544ae8958bbd14fe2eb48ba8b1909fe29fc8958bbd175a45d458c917105f242d48bf82eb04fe0a6a8bfca7f22562ef48ba8b190cee1a6c8bf8ba8a2eb0bcc8ba518189b645ea8bfc10d09b645ec8bec167176d45ee22b917aa2e345c4173517b893611b48bcd0e1216145de27a86bd1cae1c2443a8877110945d627a84db08ae19dc097917317761a6c5d4810d028a1dec3be887710da1e1c4098151090a11b28b9c4f50d7a395c43a88770f0e22148b7c15109261c22895c4fd22de1b4c8958bb70e5245ca895d16f0da613f4895917385f61c62895c6ef22562eea8b7d16f177645c634d82e0a2df1b64173516d88da204c436877d0289458e36f850721af435c43a515b89fa165c2a086d10c221c5a895c4d30cee1b64895887710ea395c36f8bbd0d822eac17d829b049a0baa8a8c0c901e1451e22e869d0b761502895c82521622ed487ec6a105d5438e21589ec9f4f19dc36f4f918d1a1a5c2a04833906629fa3c5c82d0f1520ce27b812f09aa049408181450ef621dc3c388252162141c5da848510660bb40a84e8989fe04940818119176a136c7408bb721623a1e86c81449d0b21dc3bd4e8189ce1cbc28a4e7385fe0a6a735c30f0f0a398644187d09caf1af436f4e37852a1adc716c0410aba065a6b1c7851767220c3bc483382322eb408b890d032620cc5d98d911eaa0bac1708f65216a1c8458c82f317792ece08c8117121a064c53f8bad10662ea426a845d09e2040c6b18f891b320bac17084eb0d9a38b47c882691efe0afc2658391216a2c6409782f3028a2ef43bd87930e461c7c3168877177212642fe8bb3100a0d2c20e83ee9c5b1bbc7c94d6382322ea408b811308ba2434487826f02520a6c14f805d004e358c6ce8fa10f36441c338869d08e21504874813d0746132a6b1c05d08ba0bac17082bf09d61a6436684751b5a1adc26584990f360e0c1d0835a90672ea47c58f951eae09bc17586991f4d17ee27c85fa8fcf1a8435a4185807606123d4c4e9066211da3cfc3a121911e6e2bf84988f271b4c38c45d78a6e14ec07f825c8a33064472580c122b6398a101c7b30f1d001e2ab85f48007000c060829a800739ac6b181911c9605ac10d8e61000e3a142a785a903da080c43587ab03a6000c00481852296067a101c16b0f261e7c0c28001033d001e739821b1cc20644725816b000e0aa411382291c663a1c04185ad0ae645340eb40078182398c0c88e4b000e456c10d8e610322392c10181a30f1e38cc437823d0bad001e10d8e610182398c0c88e4b02d607a411382291c663a1c2d685731a2a1e6c3ce886f10e21e3c41985190f523a242a98669030e001c29247a98dea0b9a28cc0c11cc60644725825f04d20b8c37a8e8884070644725816b0302060c014803b006e00cc2a785531d0238dc7168e851d120f6c87141d18b6e022c10181e6834315cc0d040c1818207448b787a883a3064472587e71c5a00cc8a880c102d6146415482c521fa39840e881808a3339cc28c916d0322392c3f38e2d02d638dc7458e571d0a07c487f878f10de1e6c3d391469caf146489547e7a2a2030428c81911c9645c43d4821b1cc2395c0f68e731d0a0b8413f916304fa3a243cb8e37104200dc3f380bd074e0f6c8a18e809caf03048b8821b1cc21ea48a881911c9608841138e57034638ca8b8c0c122df0ad47395151818239ae73581911c9606c46b1c2211cad1f162af86fc81831f148a890fd1c5a14640c88e4b1ac6359473982bd05820afc73081ed1d0a212c05ec0bd001e03028a8c7c51cfa146473581911c963594126915118122ea40d88e731cae0b0415f822302ca0894598871f05e6305a8a8c7c5049a14647358e731d160644725826f1d121bbc17551478322392c0b5914722a239828b1c1911c9605ac13f827d1d1238dc2a98037030d1f1673985190f8a3a14745912b8de20b9a3e2c7a90322392c0b5854f22de458c3e087c510de21443cd87950306061c8958001033e395a8b7c1911c961ea428c8e6b02d606c472b82231c6644ac10c8e610b52020c0e987ab10d61e4c87f8e3722db09f4170512b8322392c0f6912aa2c71ea41538e6aa28f451c73547a99cd60644725826d04de38dc28e8e888a331464739473f809a049a28ec17922d9146e2d6916a8a33146472b91631cc2088428e4519a2c639840f48e6b0322392c0d8916f044e38cc04180590346097c136826f1c6e3a2473986710e7d) (ReplayFast.packedGroup 6 0x1b3416d91bc9d0313e40b38e80a4671cc4857519d89f2059c8ce48e78d9a48cc9288b3d05b62cc42668b350546135427888e911ce0bdc14d829f057e06a40d59259167e48f418a52598e5a380c35a86b91c02126437b8f910b3e132c1cf835aa4af48dc59d471b89fa1c6a92ac4ab09460512929c103021a48dc624525185f2493e911924d84460a7a925c26b028948de22e9236a3e711748f952498146105407747a988ba1ea238dc7230c3a1c6a42dc85d10b5491e051814aa48b13b42f186f8a487165c35852418d9a0bec91a523f866e11d291ac4fd0e421c62919d23524661334473890f16620a8c0b48f88921f093434d82930522243c35b523d8fb220b441585092162140c2148b3b166e2ce491dc45d0d3213ac8f952398d361ad291bc69913d911e622e84eb08f148d659a923382721b3417e923185a6488c117829ea33f1cb48cf522f89da1bfa916c82b105a1f6418a522b8fb60c4a902c4f7240948a622e8478a44f463c3e9522585ea42f627a90bca33713d48cd522389fe04e40b252218146050a90fc3990995487626383e6a437086414c51c58f0220b443e50bda17a05423c9c2fb0f2539867308310a2e7040c0a2516f896e12bc0b047c990ee1f2287ec457064611a2857c4f9089614423edc7dd0fb538de444880790ba201a716d0af177b12a40a34bbb8d4e13ac37e4bb9817a028c7594bb781463ab223cc11908f12ec68748bb08a07127c2178502976711842654bb185ee0b44169825922e52ebe2bc85a0975b139422485109757174c36586f8975315740ca4b19825e1af417a8145176645ba53fc49f086214124f6c4eb08f124368e2916e9067091414d44cda1fa2eb453f8bb9177a133448686b710662c64179812f13da2eec35e84e1225645bc44187d10ef20c3c0a2810304e2049c5d48e37049a0b9c716829693db2ee45de84f505e604bc3978bb709aa0c443c2c7d10fb2220c416878510562ec40a8490f8aba04540cb4833899a1adc41990fd175a2ee45de890d121e059c5db89ed1d121cd432f859f0b36165c5d7843124362eac17382f1060641b290dc4ff05f204e4874829b053e059412682eb045e0b4a744c72d048520ce5d68a7f17722ef44198bbb0d7a13847448b1905e604bc8b788830ef248668d98144a2d311748b44e89975a20cc5dc8bbd09fe46745d582e705e20c0c7ca4833a1fa1cbc5db8e8910662c623c6c7dd0f19485e126921585ee0a6a909c8232423220c3e3920f855a483612291929d1329fc27f919d175604c4266890d02520494744803f17520b840c9920b9f123e841378f54a4130c3c36281330fa2220c8b752078fa21f64441882d0f0a20ac0a884a50a0d481673581509cc339844404bb997722eb28d8d1b10f09480e36886cf0a81480623086cf0ce947fe22e847aa3fb13f436983010e3d47e622e91f8a3f70d2c24c51f989d211e28fbd04f04da3faa8fac45d08f147ce1988474a3e3155c2f951ef8d6e47b62c1863ea3d702640a351e988ba11d28f3c82d105547960988144977347045dc51e385da0c425dccbb91632090c8f0c4fd0612187438e51df86aa12628eec4fd06121c628edc4e70df9475e17791d12319456e2cd915aa3a31e148e2c88322eb1f4418846438aea155c3214bb9899a2ee45dd90e38e421ad25dcc9ed09ee438c5dc90fd0e522edc26984350a1220ac41687d910be13f4266831105da0bbc5d586b70da6160c38f85fd0c7d43f626686b4a1c713f4266890d121e1c9c358859b22b61b3c8e344cd899a475c58c4bb5860a41ca5d8c4850a0d13362668bbd23a21b1c5dd86d31756130487e867702ce29fc5db89ed22ea04c427891c510ea21f443b882d104a1e048718509216205145d88431176a040c3d48baea3af13345de91d1175a1b4c5d586bb05de04cc8eb87d111061f1c156824523b30c1414d51d786222eb28e8d1d114fd4756112829ea3a347448ea8bb5121a1a74347845d099a2ef4487830509fa1c7c14f879b0c4615028eac4cd177a1c845dd8729176e134c33b84572162126c4128877102221d423691bf021a2eac5d48e73849a39ca8e8c4cd177a13f48e88718a3a7160c35c51d1899a0c145de51cf8d1e1a748e6c6230c5215028e5c3050e314726348869f0a81471e30e8716a38b1aec36f51b58e4e13f434686970d8e46d28b6c45722d9470e12682cca1fb43f47d184cd177a47063938242a37f1b0436f51bd849a0b428ddc6df237321d443b91b78fa60c428dac7170c23184430a8540a367040c092519789ea465a8d8c883104545be27a916ea32f141c411888322df1e14440916ea2fb13d48cb517589b613845da86991775133653f84cd175619dc8be8ba9175a0bc48d88bb508ae136c086917523022c645db84ff02ce3a045dd8e5722ee21f4241882d102e11b28d8c4cd17560bc409886c50cee1a645dd84e11cae21cc44187c7059e091414d912b06062c62895c4e1225546be4168781028945f653f8bad0d422ed422b84cd17561a6c5dd84d90d3e04c436290fd0cee24341788e5722ee21cc43e8483110620b43e38817055a11b41228103024e0a3c0208196899b45f458c8bad099a2ed48ba8a7ea35b42c48d5c30f235320ac41687d8a34f167c35c51a5910622028cfc4ed0bc61bfa8bed0b522fa13345da8677233e2ea48d1c2f92343))) (q (ReplayFast.packedGroup 6 0x384435c86b5093215dc33b869d0d1e168436f915b0d7a30da929c37d0931471e17c829aa28b3e9c35b4bad8b820f8a408c68317591dee3bd8811048630be39991a6923713e427284450a2520461218c31032630d4617877b093613842788507104a21dc43a859f10221c9c61b86bd2316494a3f1d1450fc52046408810d1812167c24d84e109e2141c412887710ea247448f86b3235619dc48d48118b3e126c27084f10a0e209443b881108ae11b48c5c6770d6d1ff627091e48ef730bc3bd8c29032630d426687fd048530fe3418c3e90b321643f74c1990fa20064168800975b115c270918a9027205c43e47fd89c21ccc501806b0f4e30ac05e8323084e028c409886d0ffa435477a84431859204e24e84570fde204c1b884690b0619dc35947a789f22eb23bdcc31185212740c98c3509c213343d38c330b1230ec2178825104e21dc436877b10ea1fbc8e38c1902621b040a286df08ce0dc40358a02a38f064c61a87a7238e1a0c6048e7325294a5e0978144a52b1cd489e51c7832630d46148c3109c2127461d882510ee204422b846d021a302473991c6a50b4a1450152938aba16828e3cc3509c230a424e8c311876209443b88751237395c61b47a7986213c4614849d08ae064c61a84e1123618c42838823104a220c43b87c710361dec43a91c705ce306409886c1095a051436f86e1028e040c08686770cfe169c04083ad1812173c422829310de09143d381d30561471e8e38c37251b1c9c3c9526f8d7a494e27086dea38f064c61a8c29238e1a0c90b8c08a443160c35b51c7832630d435e8c31093a13848b1c4f122c5462e36f810d231546ae35a86b90d22456a89ec6770d6931268c18366987f13843a04c3b89e2141a61cc4f90a2611245018c2b017a028c7534c238732139421d83de983f21dc43a86de983b04640924c1b882e30325d4c1731751303e08191f48327064c1214c0b8d961b242a04a01896e1324380492190da1fba0c9c72d238e064a2efc5df2519064e0c989198b3e1cb435c466b90ee040c3bd91e4832713340c989210cd628043968919180f13e42739220923304c461d92390d6a304434c92531892127448c4a018e5a309c611913d09ea13e42738511025e0bcc22184491402307c6078c1c8cd71cb46038c1b0546302c3359239182d302e24d849f187211e46054c1b8e5a301c60d813109aa0bc461f849f24721ad49378c169837306c26a849f0cd6282427891ab14fd306e61f86c50cd6120c8cd4c0789aa13c43968c1b093e141c415882d0fb20c541519239180d4a466df830aa51f20bc8f287838fba1e0a919c4e724654a362e98540a517187c8654881910613d44408708a27b308c599873124cd19ae09884d509e21b14178850710462094415888310ee20b43e388810ef61f6415682af0e121c2c8f2814724be05c407c866b0b5a44f23dac86b0f694a26363830524694a1e39691c78d8e13f48e349219242090a942c435093e01ac2c4836f01e218fc1a5834d018617f424c8c2d097e102a941c4d50d8a04c417a9197a32e42f62428483217945b6033812892431334396916d186213e4273851124ce2cd44908a02a2db13543968193183204c49428c290b3e4a0460492830d6219dc34c8c2f093645b2942c4d50262127c35a86770d361a646048c2f22da4a0e081810d246e30ba940c69b0d6549fe3969238a4fb1b1c8e5c4fd239549c627e861b0e2d49a627f830902c1432e27f80e1219511ae22b846aa4cf13fc27381670a2911d623a91f3066e17d20c9c1932492090a930c06b01e5492627c84e70e5e488628892058cc61ae26fbc4990aee16826dfce850fa535960788c138fde21b43b64c0f8192054c5289248981b0d341b74921881a13dc8578443089230a46168c2b00d603241a68393014603b41f888030ed1239e26f922090b321b442c419391ce49842668193124230349338c10981b494c151812f2482314c179925f240a1f4c249887723361dec92a49198cee1a64624890f89b645b20c9d26111ce1334938849b093e49a493e890f1232303c60586b50d6e1174275923723e6045c23a872d181a064c1bf838321da304c2148dbf1aca06f46fb527d8d361a646075269854649a49208c3f189a117434c84eb23e611d435b8c4506fe43b42cf8df70852315a938c4d511ce498427b84cd248249c493e8507105620b43ec890f182e0bcc188490f85b609344878173052149f60a686770d361a64607927ba30249e6081927782d2049293ac6b924e715dc24c527189aa13dc151922d0a0d49be33b86990e823132936c32306cd49ae39686b4a4d3135409784f705e61e1492f5261923a4984933c2db121d4986473812f186230249308242a4cb04340a2526385ee05a47c5526189aa1cb435c86b50b3e19dc34c8c29185e127c3a04b3185222cc41494741821a45b238dc00b10421d02353c6cd0e3511e63538478a4bf0a8c18749ed88ba27b292ec2f3061d1c6e17f871a8f2713f43c9525b88ae040c2365257904a2cde43b877b028d2cc6025819691cf133447384f909ce3a04397923d0a222cc44ec9257048610348578449166e2ce403584df014603cc0a592599d0a1daa92bc103021a495a923c4df248d205e41688169cbb1f743b94e4f9d1e393c0da8e5c9007220c401523d8d9a0b6c34d86fca37b) (q (ReplayFast.packedGroup 6 0x4614235532d80920d12995c08701754ca64908370a64f24841b4532586060582991c69923d14c86183829aa63f13141f3531d8d3a0cdc8f4531b860e1c7a98cc0c302c94c5e1de87fb0efd29fe0648a7ea62730ac2fb80bd0b8a4c4a98ac3090da61c62989c0a31ded4c464038788a61f302c265525b8cee496a986c6bd0e0d4c2e021803d07c54c2626f8e850fee050c25483b8a60f011405b530587361502981c2510ce94c062538706a5ff12ac38452fd83c60b4a392c72524f94bee33b91f49de330cc5018c2b085a2a6c6198c35140630ac05e85f70146171477852f986e2460e8c18468a5ef170431e4c0f8cee303a1ffc5bb07fe0e9297ad24318161bf2979c39d07c14bc61a683f0a5df010c1a152ed86120592975c39b09954ba63998516a5cb139c97252e78e661442972c72f0a214b8e30f8406a1c3438423452e188d616544128c3aa5bf0c8c23583b725bb1fec40a52db81860fca96cc46b0b2a4b5e41285049893135c1918c4908d51d263a4885ea5ab1af438452d3a4aa1b7a968c5c50c794b3e1849234a59b093c08052cb8aca0d12964c5fd258f0e6420152c5869a0fd2961c39307e14b0625483f0a57f152485552bd8a0a438423652bb85da059240dc71b10354ae63928792a56f156c1a252b589c246fa959c5c50c754ac6027856903354abe3638716a55b0e4c1f752ab849a0a62954c6b70642160c1b352a7876e129c37052a5a3d24a2e0268344a47f1a6435b52258ef20512903c5c107c9477e3948792a357156c1a0517f873a009a8bdc351070d45ae051882f1cba03ca8adc7330485451e33b86daa28b00fc0218476a26f017c24c5119867a47a287fc55f0d61439e2718510a1cb0bb443750df89d20cc48a183e307c2157c1cd85f2a1b71b648a250c18d1e451a58cc727235529fe279923e88eb117423a483982de20e23a0c4db0e81220e269917e90ef138458c487189e2481a3c2c4f10f091ce6132873890df13fc873486d88ae437a435c4f121b5218e393915a90bb133c8bd485383de44da428c2f7218121362788a7e830b15540c2484389fe477a41bc16d22d50f262a683c8848f05c4123483183764392416c16f22311ffe0b590fe8fbb059c536415389ee054a0cfc16d033d142e278850a849705c4125424982e209220e9c16f03a5073e0b781ce83ab05bc0ea41d782de075a195c31706550cb618b832c86530c5c194432f862e0cba0c1c16b030506260b5818887e313cc1f8446d88ae11b2234c45708d111be22b846e8a1313c4284470989ea1c220abc4f702ad053e27b814e82ab13dc0aa470b89ea1c2a383c4f50e0d1c3e27a870e87ef13cc1fb43f589e60fd21f7c4f307dd0fce27983f2830f05ac0c3418182d606023e6c7dd0f991efe3ee87be8ee320b43b84781905a1e023f8c82d0fe11cf6435873c8e9f21ac3a747c390d61f0a39dc8710e751f8643887e08f2321c43c847fb90ba1ffa3d8c85d0f611dbe42e876e8f4b21b43d247bb90da1eea3fac8770fe91fde43b87fa8f7321dc3dc466d910619b23e7c8830fed1f1e44187c68e8b1f3c3a248218f9e214a40fc7cf10851fa63e787e8872f20841cb476590421d923a8c8210ea11dd642887748a4b21bc292473790de1cda40ec86f10991d7e437875e8cdb218c33645259062149240dc8370a4912b640f84ac8fef206c25647f5903a12b21cbc7f5072d1fce3f983968e8b1fdc1cb400b8e8a002a39ec73d001547ce3628133244906960b681a48a0713c4281415189ee0542282c4f10a09450e27491f28e1b13d4386450789d6141a883c441251543ee01c91428a3705bc28d50d382f2441a731c28321f5392e27d90d2833705cc0cd419982e606621a0c31b06810d1e18d83468ceb118433a410188c604020cac1730329065e0b981968a2b13e428a451389f2144a288c4f90a2111f622e847c88ef117423b43a5863e0e921a1c31b06850d1618d8344880b13ec202451789f2145a1adc31d06b5079e0bb81e6880f13ec203440389f6100a204c4fb0811102e27d840a8e3f13f438f471789fa1c5a0c8c1911c9503060608e6284bb05e412e416389fe058a0afc4ff02bd058627f81608e3313f438c471d89fa1c72951c2f9244548d6363923483a305dc0e850b989fe42e2950c59f0d6d185636886cf0c2a456c8e486b2a53f0c0c0b2c4ff02c94a761a98498a5330c8c1b4528588521714851523f829e12a41f851c187320f928c5c72d1863167c358450788ba1a8c91f447b88f61dec22e88750a0e30b243ac4fb06a21262283c77b186211ec0c98c350a0e13c42708a03083e1424412887710ea45148e08c36a28b1c1435e87350dbe167c8c5450788ba4a6412f82eb1c221ae424c859f06f20d446199085083a30b223dc77b08ba064c2838c090d42046423d9103052a0a5c12682e6923b019c415c6b70fdf160c1b84507832630d46188c2909c224743bd845d099a4a7428381688ee709c41398fdc8a0f127c2788507105e1f743b9882710da1fbc415882d10be209443b887509fe4a1424c8a0318660d2c218806b0e4e0dbc61b85830d7a451294ec19304be0bac3bd845d1b3a0494094929b8932045c02f8078923b30a424f84f10ef6064c61a84e10a0e209443b8875123a4a663f38c08923f019c1b8491d8ef611740c98c3509c2247448f825f05d6) (ReplayFast.packedGroup 6 0xf7a987c4ed261d50ce1c1855b00860d1a736c11923f239b48ff4c29882a30a29c1c49d270543fe2ab90fea863127c20b8504a75303ec0478026a363127c28550118902124428291b102a1222e20e860511161c1c241848f0a0a4d0c1f7488b9112222c40391e707de12042824fc3893e10bc9d44e6d8d6e049c72cc0430ab60e0c1a24e4d9cb23f847e181b71c99396673681b1037a3962736ce6d03664042a17c4eb09da0d2200fc013003e02daa16c5610aca1bea96bce411eda06cc7ae4fcda5ae3fd2763d42d1f9a3b1c0f68eb89f9b07bc7e6542d9dc23fbc0f59036a85707bc83f5033a0de40cc0f78ed8a853158c0cb5427a202062295ec49b257950961559038a84739744175421814603caa0fc43b0a214b5e77381eb207106562b381949f9b07c47e651afa15a4c1a81ec1310e813f6674292d69fa709847b24f2383da3c8a3dec277235e1ef2799c01d02353cbe85693ff016d3c967978f331fb209c47924f3384de09b47994f2fa07a3cbc1398fd2a83b011408d414b89c614520a0c141094a052aa0dc3f309421412a0cc4d10a09505e26884290a0950560249413810e02e2716c8250fee3a1426a8e2ca823012c23e540f8096013c23b540d894e0fbaa05c32106e1502685b86fea80f12d425b82d2a80b0e840135403880e50062638164a7ff01140248476a77b011c9de53fd8b1e4fee40f8798a7f31fdc96b53f78d8a4ea29fac4c507bd4fce25b90cea7e304d40b053ef8d062172313c62706554fb609a8100a7d713b42f786fea7d31d4442053e787f611429f2c03d01714f8e20893e187260fca5decbbd07794f7e2f286fea7bb076416653d98b8a4f629edc0a309be051a9ecc6c10dc14f5e2258516a7ab0e94265538389ae0c8c9c15187a30e11b29e9c6d10e3d4f468808758a79f172c37053cd80964f2e2b3819aa79301341a453c7894630ea9e2c37909314efe9df8404a787133c23653c1884a46129dfc23d08054ea69d48504a77b158c109819aa7770c8c23553b98106073a9dbc1d905a54ed60648f0ca76704c42708146a76310d4284529789aa4a5a9d7c131028d4eb61918eeea757178c9a553a99102208a8c4ce8523114e9e27685e307bd1efe23688190f7e09da435c42b014621aa9d2c0e121a14e8e9a183f4a743167c1c346158e32185438e539389b64e4c858539f84b2093435452df893a4b7a918c13924614e7602380b681230244013539b906a1fca9ccc0e108154e5e3d781d2a72b1af440851498b6e45229c9c8251d0a4a5a9c8c4b30a214e3e18f84caa71b187438e538b80d603c299cc82f1cba03c2998c4cf0a094c4e1cc83e6a37b15d490150df8d721b4436785750ab2150261cc139237930de09982f50d8a465a61ac3990456100a619c23b053d30b6064933907e530ae0f282d2985303240764b358192053a54dc5c5153d189e3f487988c43189c3108540940715841a2477b86460434436447b8e2e1c642fe82ed26260fd2030c47b00c246543bd40d7826e035c0af477b8ef6437c54d811900c211ec27182eb140630e46194a038ef6437c08c8c3505d6280c61580610c6217142fb8f9c9407018423d9195186a1dec86f8a9b09c211ec03085fb087630b42248c331406246c614810309c614542068729186e1af49c58b3502524e343f58873271e3e9c998538f80ce0d341b5858909994e3630286bd234a4cd438580c305da058a9c5c4e1025e032499a9224a71304bc0a8538786b612629c2c0c925e14e0e23492dd07814d0636087cea627202c3c68152a1bf01840924ef18ef2290c4018c09a682053a59bc35901be43ca030ca9b032611ec030873300c211ec3bd84e3153630d42708167166a04bc50190e70f4e42bc2068443185630a461680a3072603241a683f1166e2012030c77b186a11ec54d8167166a04bc5018c3300c230dc35e8c0921ce4c4c206843b218e30b4614860501920d341fa880b100e1e34444814f09261c1a604c47b02ce2cd454d812f186a018461b86bd18661dec271845d09c213e42878ef118123e9c43e8781028e051404c810321be11dc093833f270344dc03c4c0988f6138c50191f523d2450c08c8117067a30a460482eb033610cc7f5908304de413a030d38126264e0c23d8167166a280c3bd90e7087630b406490c70d420bac78686b921f215dc030835aa7074dec23d53818e5211ea9bfc56506814c4e6198c3515364c4c501477b8ef62a6a9bec2ad0f9a21fa9bdc7290d694de694b90d918754dde8f38c3aa6eb032477e53738d3249aa9b8c087016d4dbe369871ea6db0d442015309a61220929b5ce85231e4b4a9b4c4a707794d9e1c987cea6cb01241a15363898e0f929b0c04926bf15941a3535d8192054a9adc34d25594d66267849b08460c8c96c5357868e15841f2535582ca4d4e06a80db004d4d4621e839925c54d3e98f8700a69b1b3416d8700a69710f4861512f8a4a44ba2d3c5a70f9d4d2639386b888f711ec54d52af8e424aba9a3c2590ce93bb60518eec80171d1400553458732102a7d5c56906913dae7d58f6b036a3d6a9a1c80710514d0624883f0a67f1044956533d86420e2a99dc60507ea0fcc24893398952053a99bc35108a14cd68d288030d7a1814383848f07e94cce31486231f214c260519308a6630c848f4532f898a1c028c2c32309ae)))) (q (q (ReplayFast.packedGroup 6 0x10541f843bfaaba0efa9c2c42707264e12ab6c351087e0e228acc31d22b155ae17b82d2a7bf1cc49ef55698ed203baab3c5fd255955963ab874caac71314ab0c3050e3d4e36182938caa430d44a90555f8e564e32a85c42d014a17241de4a5194a203ba243c4f70726032420a950b029e121c3fa8786aabb0c8433b8e8eaab70c1438e55598d7a1b0465755578d4a1a548e646a38d4617ac3805555aaaa32a41798cd4aaab0bbc17a8d0caaa7011ca9355519fba40ec1338f36a6fb4df48df554f897e102aaa6c4c3093154ee293953a9f57013c7d5554ba85a0d02aa4c04b0331551e2e48640856705bc0b882b2aa8b03f412e554381be01921e0d169259652f20f3c5b703cd06be0bc8257035d0eee1dd84a10781535ea6b887aa56f0dfc95b554183520a82a9fc0fd053516d62b085b50be154f6316936eaa7714c42f8553981920fc2a9bc7c7055952d62b38207296954d610485f6aa6706a414f552b83f254aaa98c6c10d7a3362a97c52b0a6e17c29a0c4f7268154b633b92bca8331044a0c552b811602eaa94c1df05a5549e2b38198aa4b0d64205552389f60d4487b5521a9c21024a8fc0df004d54762638404aa37435c8df53698dfe17049b455198b9602941de54e38882538aa8bc41119f54cde1c59337071d545602e8078a1c3108c19190e10a0950d6203840b06a211529e9c55f286a4f4c2f855138b961b72a88c173051d28fe2118a3ea7ef0bd49fb550fa28a048aa86c85b0fad4f6626e91b927b1464621f9190a0db3e54287906c9f173e2c287905aaa170e4c064814f26220fc2a7dd4fb1f1154269138314aa0f4da43705505a9fa3e729b4c4a326d1540e12e82a0aa030d5c87c54ff8b8a1b72a7ed0930a1e41fa955c2f7255553ee827850f20b153e617794d8a9ef200442f54f5a0de40dc1559042a9e7172431e54f1844a088438f54ef8436086414f425384a60402a76c17902ea0a72a75c46104ba0a72a74c2f305e22d12a73c55b0691361602d803d00f1360e6c28d830931293e21684290826293aa72c7c90559235622b84d70fe9234e46988d5004d1d269f087490c7d460e8c18366a9c7187c9b6534182664d02a70c0d91c95537e4828907004d53761818162a777135c9dd54c589ba4f629e0c49d2781461624e91849893127462448838d06220aa44c5b72989510e0ba9488a57b133c95e466d84e2510a22cc4590cd90e5e18c83968fe70c643f9474586321d12895c12f2255437e2b290dea83f1394a0f54db8082445261cc2f9187106160b58184879300d41e452d98936133c96c53cd851a4f32a67c6cd05b62eea900c25524015036302940d0e154e4e08693928f971af417991968f170ab43e587c90f162214a6754d9a3a2054aa02c409080e0d64a0254d790b61902a6ac417069a0fba1ffca4309ee1b048c6813309161f3a049c4cb01260ffaa69c05f06ee0d6aa68cc3f095620428c3c13902bd409e362888aa00b1a6c37d4fc5a0a642441378fee9e771a0c8c34e8f89c647a2727ce8f1c9e06ec0e08fc49e573c9479d82611e553a3e747902703664012a67c133299b0bd4a65c7092993124c0a842c7858e132a9d3c49d0e814d7627e94c693070bd49ae497f887a4e9a4bec40d27424e9c4be8411084625fa4bec983082e25f29d3c31b063e4e9a9d0c31b063a4e8292bc4cf24ae4cc2a63c45f063a1262a62c1fb0be9411634d90e29fe3411482a82611fe1216620c8c0d10b21902a61c7270e2d5306a1a85f10b661c5a968c42d25a152fe220917aa97b138c23b4b398142028c59c54bb85ee0a7a86fc473068d16e62ba85b90a811b96394937b0e3a437c38c46dd8dba128c37254b98b8e18f230cc6190c261502a59c38307c152c6176829ea92b05e40bb82d4906316fc2a0416d82da20c29fdd3fb0b19509e2aa94269b3f367ca4a5429808e50a26cfd4b31b3e52c413e9464a96f1574a5ac047032d52ce176829b04fa52c627c84ff24ed080e1018186a95f1574a56c041032d52ae40e883aa95314c42fa54a7851a049aa50c4bb095e1c04a5054a584fa0a6aa51c29b04fa0492a50c4fd09f21cd4a4fc6610d6d52763318242a93713f427c86650e69526627e84f90cb61cd2a4bc65704855256a238d9ca9270e4c35e888aa92302cc013548f870a01e2a46c4bb0972184c2df548b85020a72a44c535035a009aa43c0c91afd52163d5857300b2520e89481a690a7153442954818b52074a966c111259951fe2d285cea8fb0fb485d547b807e01e2a3cc0e500aa01b2a3bd14b28b1367ea238d9ea8eb127c67046858aa619a43425473a7a202a2a38c6bd232d51be2678c36a8db0bd45f0546ba2524482a34c7850621519e02b9452a8cb088414e424985560922a31c7351b61518604181d2a8bf0e14229545d8b5a074aa2dc56f0b1d516602c9452a8af01640cf545585e62f42a29c573034951462ee8540a89f04bc26a814297df107c21a8beea89b142428584a109020fc2a25c6b90d6a165c8e44e6d8d4239b2998c49b2661512692b8508a88f13e427f8168a88b207c3d15161a2c2074aa21c26d1fe5510601a832b221602aaa1fc02d21554ff62b7854927fa50f601990aaa8770e048915439869a105c1f8543781c24a8aa09c03d282550d62d885f0a64713ac99146178c2e0d5c201433d89d20e6421e85e1067a) (q (ReplayFast.packedGroup 6 0x5ad6b258ce308663422b59c10d1d395ac609791d0ad5f48b49d84f3b8d063cec8bbc48322ed5ab626a8c3a976f02f45db56ab82660bbc0a9568785e65a1a38bc6c70e4218b438b56a981be5492b53d68b024d5a96a1983e69a3f347c8d38d4ead47480cad555eda36a57b29cbc59d0b32480a85ec1330d8a42f428547458e8a4e5ab43d1a514865a1ab50c4470b3e178c333569f995e181465556339006290cb19541b8f12506c403848107e95786284850b09425782b4ec4d30a115a6e1799699883e54e696088232a71446634e9118a787126c9e156478276591a234c49b08d116d61e385b4a77712749dd4f2f88ba3cba3e5c4d30f9518563938614a5f3127497c477b893a1dea860d0c122855a5e2cc86b0ad2b123c3875693873616fab48c4d32a365662b41c6710d51533609991a514861b14a6655398192107cb41850b094a12842408153262254e2af0c4852bc15a3e2528508abc30324af083f2acbb1424858965c985b032420f96830a120bb4411871f1486200c2fe8c2cab7b56f44174d659aca0dba9cfd39f24295a362cd86b6ad1750cc02183470aca1adab44c41f25815a1e0a98155095612328d8c43123615a161518314ad07107c28492c110455a0635b865f0ca60f8ab3fc2f72a2a0a7ab3ec49f0936346ab3dc353070d59e6315840a983f307c3e953c794864694385870d09565322438c2f30fa21f6443891a523ce4f1c24656778d0656cab3ac06b0b123a42b39c0e70a1159c64118508acdf166435c566d856a0a7ab35c257053506be12c81aeacd31af437056678e1a123ca0656658cee2172b10d0d1045658aaa92c3992a495856b10961519c958862179620acb3171cb2c50dba1b6469ab31c59d0d6d4b064018a43019205540a984912581206e33c867f103546a621a91a90a15032e06586091035598606193e2acbf030ca1c565d883a2932b2dc39d012d596620e863ca71f117c9c7565789a61b82b2ad3511aa1594e21a850aaca3289c20f8cdeac97592c513843519c9593e1f383e30732114ab26c431082e28aab25c431085e28c2b24c4d31cad591e12b8100ac8b06a4955551182f25442b21c075024d59061cc8406a65f17bc380447387c60f94239932eac7f435c37047e58eea1f92234c4cf08d158f636086178b8e1b8221ec067024d0cf622e84fb073210f430b833ca43f13ec90f4c099006290c25584a7181158ee19f8476a69713ec1cc843d0c2e4d2c2f085d517654d162fe834b268958c6064933aaa3f0364a8f4c2dac6230b2b1cc58f065658de3f0883c985b107c6165633819258cab1ad3430a1558ce616963189220fd2903c099240d58be316962aac5b01ac1b7562b873210e49b655758f52290219ec33d2ae92ece2a090e9176558a61c9962781923022a0dc7891486201c411941aa64f105c9939430ac2b10bcb0a4e839d063fe40d9901cac4b0c14b11d4f1053d588620e8cdea78304a4092806702064f02b0fc357093158760be8fe6a6f313549bc561ba726340aa8bc4292a2d4bf68a992fd004d58663028ad6ac2f02640a05615882e33ea938c56106911c8e39186c724e1584e0f68f72ac23012c08d50df809a437ab07c42f0a151e8e41087a2a8ab0bbca2a560d82064792965c477259647d299fc34d2362208c401933eac174ddc3ec560985de0bcc568560780964452b02c5d90e01094e0888252a7ff045c9ff5603a2e647d2b00c17902ea0a82affc22b2ac157f63c2830eab630934ad855fb8cee45a2afcc693268d57de17b8f94abeb290c8c655f382f205dc16655f198be434463055ef958e104456255ed8e461b1c92255eb8732481aaf4c1030ff9579e4128e85252d57962b0855f23d1578e0819296abc3202c3c6814eabbf030c20255dd89c2172cae295dba38a1b82aecc67723fd575e32d85f6abab0c44ae9cdbf028d5746051832310d9573e0168186ab9b2c24576832315f1094e09d8252a6af4d5c1f055cb828a57266df8310ab8f12840a355c589be029c0a355c3848a0ab2528ca5102a55706099878aaa6f1f441229536ab7f44342e7477781f21ddaa6ac39129a906262a48188ab7b1f6c188550daa1a19023bbc7770f6d260e0998982975b02645d655bb9d0a56e60508146ab6f0bbc8dd55b5894e1b7aad8c2f72b6156ce2e386dcab630b649ee55af876e557436d53ff867245149ff940f00a147468e88150ab5b171427080a3085a051ca83c77f0f061fec43f9506a6b7103c9ad55aba39a5582ad4c0670245569e198838eab4b13648df51bb8d8246eaad0c4e52b41568e06494d8ab4310ec289559f8252049414f959d835251ea993d327104d566e1cd81e50b7d56662698c3aab2f1874ab055958fb62062ac9c62d2ac156461d686e0ab1f0b947d152a789ba4a9aac6d1c5028d562e42d887a9de303241c98ef1028d4cf61a5933ca62f028c98b93daab1317145864a1d88222872961c411258554f617d953caadf0e4cab7555f81920e4caaf5587a28a049aac2c2fb26dd560e2b08340861b5434186558189ba4f3a352c6a50d2a1502abfc49302a955f68948758aaf710949364e6b9cd6054aabcc43f0a21557e0aa93112add16f6182955e874b16f41d25577882a4352abad0e90995121e064839309ba13dc09982ef0d82054c243878709161fd2ab9c2ef27b155c62fe936eaadf) (ReplayFast.packedGroup 6 0x492522ca45143e28ec41787db0c4230e44fb4a459476208c4e686c5299a04c490989e294772934310809d14a6142461d849f1476246452a965d0852588452245b98e4216e2526c09d14a613544e64a0fac160c42453c48326ed188604e862114b2295c52988a713c64bac3e548a794ae188452c86bd013a294c4e6830324a2287c178813105365b3c1229599055a120c3e488850e1118864198a55013a294c52b84d30c42287c3608305114e283c4f18a05860a47545024a0f82660bbcb674a05860a22ae92696fe914f1424281965d085228ec316962b14891886739862090671874775409d813a20cc4f188ab14b253343e888a714ae1cbc91c89f793ee283a455c8a70e4a295a14ad2b50206091433b8294914f293452c88ab114e35ba04eca1f013a295c5028a59149b20cc4f1890d139928168ef8a1e813b027495c8a58813b1cbc04e8a551066278c17992ff149a507c52283110fa63a1450282f720e5281616e89cd140a04bcae252ff8c0a5c6a975c12f13990276419809d13c545ee9758540a17b0bf486748a988765902452c16711525aea419c833233a287a419c8331d02295a419d0bd14b20bc497f88851066295439987a70d6a29144e6867709ba04c490688a4906745ec35a89cd0cee0c0c27081311066229297fd0bd14b20bc436287c9139a04c4907517b8d8a1c2c2fe8605149a0c0c07094030a1e537285ec8ab114e0c1c3724eeb8e4e556a431c8630d9e530a454d3a902c116e64548a0f1ce6287c8228a57139a138445588a70d721ad42ac86770d2246fc775830723ba16e438e4eeb9152283c8228a57139a39cc50f887d0f021ff408181251156229c0b48d6f860a1b92454c25f251218865078a2d139a295c27088ab114e22a49bd86b514a61c9c52a8d6f1dd61424b2e8503085228ec52288752c5611843104eeb905e1f6c4fbd68513ed35be35b859d13ee28ec151922d0a0522a64e68a5709c219dc45485590aca4d2435c8a550e52294c6b788251d0a463c8df86df143e4954ac282fb02060a7c092816904764a8a6b7c5092cba140c206917b147522a6354867123b12296360937c90e30bcc4f192a3286e030c526965d0c0a10743e6d6cb10451c6e3e888710f0a469424192fe895b127c217864110be479cb07448b80ea04a222dd0bd299a208a07bc6cd05ba1bfa04ec9cd0e62139c45588a709ee04bc3d38511148a10342218a4d072602746b78a050bca4f7c37d86cb1f2203362cb86b8813b27345228393246628ec1a684df025e1cc445288a91dd6281416e8a1f05de12b407b848b08b64e243c387891d0a1f24403814723ca0abc9ad83f10062027406644ad8d8a4e3452c40f785de0e4c26f812f09ee1f3c25687f50ef21e343e68805028e4794b55918d055e4d6c018809d01ee0336066851b0e361eb2775d369148a273439881e9014e02f417092b914b20bdc1798eeaa6d329141c989cd09be04bc27b873126d2287cb8e82df140a57143bc878314864634245938d095a1b1452c571d939a291439884e71ade28142f290049adf07a46b75369948a273439884e70d9a0b6c9ef8a051adf02f40538d6f014e137cae287790efe1f3c3fd86bb26d15c6e17993c722e917862f08540a64f127c1a69326a597451496543c189c645141e0571981665c5e05a8026a29b453441b571580ba0e14b89d47b024920c622f8461097e130441857119e3e3e841388f888d171544345570fa72e1c7aa30c5a928c144fe1d7836106551a2e2339131227e1a2a343c467226244fc34342ab9f2a0aac7b941d58b520752a3bd477030d1ffe0f687fe8d133a6c3448ea4ae1b0834a4b570b802e003c03c57098c6a51fa877c03d21dd092e334824aae0f020c28d970581a21d943d657038a92061ab80c1b1030d00260d2800903a55056a0a941307115bfe38f84c902c95bf60709402a2b34564013807507115bee09a815eadf3016ca3d56298a660972ab4c0c92c6655a281fc803148604bcb14470383da1742344c0f908ce19a408787030d111f9608787e5065d3cd679a826d04ce40fa79acf3d04c23cd299bd33708a95bde73d836320f502ee010801501755bd61cf840a827f03ec09f56f38c0a5b2ab78c4cf09a21354579544f89aa513cb77ce85104a1422b76c42b014a5bae83596e9a84603bab73cfa722d15b9686c87fca75304a4092805b007e4ea2b71c0410aba0662b70c46308ba046aa87c1172a1d3f6626e80a31fb24ecaaa4c28d2a915b7e02a802b01ca01c2b6ec5450ae20d9431c858eadb7151c0b696d986565b5e3f0879cadab107cb4e50bf8f060502248c48509220dba823c1390da642fc8fe4ff3a08e3fcc1309056ada7032478956d19b42368c26556cf90461f1cb66c8330559243635e82f3025e2432b65c803234a4c02afdc77910e61ff495a81032bf55b262db85b305a55b1e23b86a8ad8b01f40564f279e4e09ac7f256c38f364e1a802c2df20095b064018a432c4d41ae268842b0a11142e42a885f1006479c284850b094212041f7500b89e613449b34f4b9e9641ac136900aad7b1174b5e56bf90ea548cb5ec4610d515a3e17d86e4a6030fd41f9848f2601578617883108e1f12dc0af43f7883e58cc411968f2bc105560aa81530922124c25484ab07ee38dc38756bb82ce058ab5cc02b0a8a0ed4b5bc3630655))) (q (ReplayFast.packedGroup 6 0x90a2c9cfa104be07a42c9852380721534433868b0d0e457c2e385230f6721042c543c9a96a3e840f48047296e3e6c88a825f05023e247c083c90b270d741b1817f1c790f262a681e90792164c342c6310485164e2c9858b037215bc7b482251f3d0f26334854d062e16a40b7883b0f661494124856f1f2a08a47cf42038d0a3dd42a6820306ba00147a781e91ee60f2488a80410251219e01c913087930f2414380391e311a160028f4f0cdf07a488143c9850e0a2478c8f7b079244c2101c0051e9e07a4101804b222a0a1c7b94203840604aa1e4c2891ef609ec7b787391ee1080e0028f4f03d201042e094db295a159c2b48f7b1eea05fcbbf8ea304f60a1c1e4417fae1602da002c1ed0b82584c0bd979b040619bc002803702fe3c64145827d1f7229647b7466f83da07c4751916d1c7600f46ca85c12f2a07a405b866f1eee494cb85466f8b82584c10181ed23663c641458fb904fa3dbc0f88ea322da38ec01e81e9016e097c0bd979b0a9e06fc0c387950f32219c40f86850b8e164c174c35d2e15080e0bd979b0b82153c0f681f11d4645b471d97a3040600f46ca97952c2607a405e80b705d20f6485682eb0dd63df2174c1ed03e23a8c0f4916d1c7602f401e80b7073a1704b0983df09da0baa101cf23007a3654bca961302f607a41018fb9017a02dc1d383d107a60074856979321f61ce47b782c12ef5080e01e8f2304da00dc6ca97952c2607a405e80b707a20f4c856866f0dda0ba4b6382a9058215647b78fb3037e080c12357a383da07c4751916d1c7600f46ca85c12f2a584c0f480bd016e007408d84e9215a5e8c1e891e90dda0baabd1c1ed03e23a8c8b68e3b007a07a42e080b7017a0e74b8e970aaf430d741e8932caf3f040cad4579d874e02f2bc9d7931eb15e6e7a981ed1ee15e660f48194af2f015c039874d0ea61f8440f832b0b92163abbfd77f1d4d3ee67bd81ed1f715e566c981ed1b4d5e4e7d481ed1ee93c8e7918f189f673ddc0f68fb2ac27584c7ce40078cae001a896c57122590f2678c8f6f1ee2119c39c83c8af23010c501578f857e175abc6c3b101d628dabc5cf7303d63d52aebc6f12bad5e261448194af0f0a1cbc05785a88a1642bc1d13502d95e060f49606aeff3e740f78f72aefb07a405e577b8ce60972bbcc28927955dde024956cab8f032409780a101de1da43b596c11d0a571ab61c1a92d8541b68369072aeeb4d4c437577389aa51a2bb8c75b01594f1e17993c6a893135409880a128914c063c6888d0f12201c064860526015dbe21f939126d91c3645485fd0e19123644287870d8a12348c656cf82625b3aa08c04f28215db693484c926355dae9118168a2cf1ae48b386b4aed30bccbb3d4cd22e95d961a6841b07e95d8e362870aaa330e4ca8c47cd8f9a4cc2a11d42327155d8609791d10622124c3e887d3234a3a1492a8708aebf1b2498153cf89c24f3abaec4d52eb70284b99575989da17bc07b575789aa479260ccc190dc10efe3bf87830ff621fc37086dd094e0efabaac5fd280530a6051903f0ed230a2ba9c6a123f15d4609793daae9f040c0a0574d88364bc2abbc4df014655daba5c4c902bd5d2627584caae8f04bc3e55745a38a49ba984d06b08564c22ba1c6990d695d062428c3aae7f290c9c4573d828a5cee3bc8e85234a20943848483187547ae26d91eaae7304bc17981470ef2290c8d2938909264b52b9bd58d1cad5cd63509228ae675ba4284573189621262b97c43d01e1478e06191e302c93bc609780a3082a3bc2999d333255d5cb633b9648ae5758ac11e90d0ae53156c358534f89da17bc9a755498ace55241669407050619c489996c6ae4f159caa4572589320df409456b78a8e5ada004c5730b5a0022b91d135223a34542908836ae43125c24a927306fa1682741d7211f8206ec741572182f60704741512da25a06922f2c5e50e5a03dab8fc30124695c76274833107bd5a0e18480e12dfd29661328a58acbb1ae435a85592d05582e0888124a097098482555f58b52294c03f9160abc700ccae7c5a900fe02bcaadd12503a554a60bc817705ad0ede230825c86cf0edc3198366a71b1374a8c510ba21602ba859c37b00be0d6a844c5532b9d420684090b320fa18cc83f5081a102422431c908ea6fb41647fa81b12035218e3258862a6ef04dc0af5369817a13b48565349837a06dc7df5057a0ae3cda81dd03b04ca09bc7ea503b9fba09a481d50578ee6415a97fc02722a654a2975c427255b0c8c97c5265825e30fc9079213890a57d43bc520f89b64992893c4212c6542f60b38516a00b19244314bbd8a8243a4348825584aa19d252cc2a7224e092a52ac20529b5294e2a781f12879293627080a32cd221f43c088011779291630284210d7a4b4442a8a3b900646949568a2d891e1c1a30bc4e10c2d287e214850893ef040c74349e3824a04a401f811a939b149c2bc86a90d6d027604e8a2c8f171b1409982f50f15188636082ce8b7304e485e409d8c4216e452a809d250e296204ec9cd147620bc3ed809d13ed21c62f2872d2009027651d88230f8e027450f82f10d8a5334098920f13c50276310809d18720b6c17b89e302d20bcc7ca45b98c4221c42dc8a5890e32914526809d14a60bc44388a1e948b28ec4128e85013a294c4e68a4513c63bae0b48a57abc6) (q (ReplayFast.packedGroup 6 0x299a23dc49d20790b8e3628f18827b131c1ef410988f631440848061216220bc3ed813d0ece173462c82e304851d9e7b183148b9b5784612413d827a0c0c5a0413d88f631440848a072162208c09e8c4707ee5a242fe85cd00c1193612c829a8b9b0bbc1798767184904f6084847b18a242c455484cf027a309461b8c590c5a0c14ab086bb00c20bbcb67413d821211ec62890b1105e1f6c030953d18b20bcc7bb410988f63144503813d188641ac4128e8502124f6c554410982122d040978aa8827b312c554813d0b9a309209ec1091682312c7d98c3d155211ec62884d50f52044c08b810309d20cc45038925124604f4284944f1046026452188030c9a111c21c8c55188e0fdc064933b0bfa1d9eac28c58827b281c23d8c51124a248c2068435083e456462a8c47027a4d2a084c47b18a2281c6258aa90212309409885cd18861a16751906a8b9b11ec62884d51f6630f43d4833102064a3c2e6410980c211ec6288a0718962aa426a8fb3187a1174492892302720424081811702261104621833109d217344118825105e200c74287db0282051492a809923c612a4326840d088e10e462a8c4711160fc462c834b1011193697991588b9b11ec6288a0709aa3ecc61e85092762107c3b38c548883028c83590d9028104266258441182a0bac3428108888311ec6288a0715523ecc61e81190f52049c6218067085645ac835410998aa11ec6288a071552312c7d98c3d0f52310c05e842b014641ac76e8ee71d3a209422086590c9a197c08487f7188e3b847718edf2aee16942a285cd0fc60cb27d9ca0708f631448d88fb309993ed608c91fe9f6720bc3ed8e6d182a5a140304f9facd6278a7c1c10326f13df69e390f48ecf167c3b34f7b82325d4a7bbc2f71ec60c3a7bac6d32c493dc609982ef2ee53d6661d848523190b8e49289230e4e2c64171879318490b8e2668c1505460aa4171905888f7281c8ad847a977310847ac447b95522ee45a0812f00c23dc461e8f75188e0d3420d80c90512310c3d38c551eb2316423d86d329f230927bacf71187a2aa4a0f8c43017a109c0518ef50886090a758ceb128cd3dc65548bb916823dc4623843f2ede1444259822b21913dc6863828918853dbea10979f11cd2ee60b3915b140e14542728bb918853db635091689ed30384a6e4f65a34a200c30284212ccd3d8e8d084cd05463052614c41518513d6617981549eaf104c2e286bd2cd2181451d887282ab181498080c902a93d3e2e2842d14993c8e93494dd099257fa790c62d2ed9024e049936e9e3339843854eb1a29650fa095c7b525de04aa757d40f27953aae24e8323081e0d348c14d63a1ce45a4747855b009a4adc1bf84490b41054609792971ac60542752c06b0b060aea751d0d927b53a861908e9b89da4eaa713c4d91c4d39567b681bf1e9907960f282d69c8310c4a964e3f8a66097414d4e3b810e42a23f2c5590fc938e601796b69c4f12742364d95a6923952434c14f1046219e24285048fcb1c748de87188f6b01341a14767a97e311a19ec4e906791ce6991869909d650b497a4689825e30fa291c06b0577135c9754195832a504488a428989be3bc213dc68f0c21091e2a3835f0c6e1ecc19542038b6219142fa402987a24ada002c247000a080c0f785231d3e00a47ac8f5503d236446c7827a817f012405f424981060fb4b8281d6848f001410181ef0a463a7c0148f5900923d546c88d8f0b5207a405e80b707b201ec856828904be0aa416082bb1ea23d5c0eb87ab0f6a092412386691c763c5a291c02904061a2433781ef0a463aa21e4c3c92db91a2601481e922063e5a194c57106510f26bc1883a8653163ca228d14850f18d42b983ed01a21834410876684f7012405e82e105d602dc1ec86cd215900a61948067025600a4002827b1eba080c19481e903de3a7c02293711df25274143428985ce1bac7b2428780aa00bc2a68f5b06c203a489f87e90ea601ba13dc32900520f2410181ef04f63aacad48287227509ee194802f0792153410181ef03d2157443487e51d362ea412f828904f63ac475284670d1203e439c47e583d252da39cc5cb0fc90ca601483c9040607bc0f487390652389ca5b8e40865307a4a5780411d563e3cbbc8a551f6a0a1c13d8f2106523e0a39cc1e9048600a40028f5d0cc23d920bfc81d0c1900a61e48321040607bc00281e900520d741b1835f024a1ce474f8e39008a05fa39cc287279a012c52a8e271c7e02f405b83d3003a47a408d432988ce00e42a681e90e725e741974029879200a41948523a2760a1c092432984060f24014854d03de07a41949799222a2954758804b1c4e3a6c43387df22be44d4420816d1d42089475786330ade162a194c25f050e0a2474d85231d6100a610181ef000a07a474f80bd000a07a41e4820303de3a7c6ca8f4d0a9a0e9c11082251ec23a8c1958329005200e42328f17016e0074a52811a9d4715bc31987b3a2be1eca6cac0051b2a38e42c9c1bb0b2536566ca8571000a080c0f78e9f0a9a07a452c8ef9017a0e9c02c832b0fbe44d40d34d958ae2001410181ef1d3e15340f4802926e23be4bcd81b91b2938ee1458f629b2b5e1468a4a59807a4dc22c9c57106c600bc2a69796879317040028f552efe011c10181e9222a52dca5a8f9b0792164c78f46878cca) (ReplayFast.packedGroup 6 0x237a05dc0bb1146134c20f969d104a1fdc29c48a3928e4a344ca4539aa3214e4419895a8a734a3412089268177134c451841f017654e4b4e82f3104a1fdc29c82412a32018229cc41f2a720bcc4b240bb8a7214b447b8241017623a42fc85cb014a3a5a451c41f019223dc4778907251a134448586bd048223a4a8c88918ff621ecac04025a3ce5b5200ac5350036008407185e50a02234418d831d002a11342cf838b00ce224406486d9004a23dc20f88bd22d64cc2448c6d9083e224447b802509a2126c45e85050146224e4178e5d01d9224618d93230db2107c44888d31852262a448d3392661005620f93a1002a03244888efc802b1b6418d8015004223dc01288f5064602e477688bc8a6b23442f2841f0a021e1418d831d08a2224436c8535019223dc4778903004a49041b39331121623d44148605070e216c8f6453591221404228801b0042038c46885e5083e14e429a88a31e2a1c843178f130c0a242c449899491471404481898d112705a497948918a02114400d802101c623442f2841f0f0a14e429685f11146224436988931e22231c481898d09a230b2463c41f118e54e41fb82ed2ae1231e47b85c5120d224e20f80c911ee240c48395850bfa142c96848918a5a14e42f8850108a2006c01080e311a2107c44888930e6a4a1478a80c91205228e29685390be2251c4aa88ef12a203242e28f10913b0bf444dd76b230d224e4dc87351e4a26b2448c98d0e6a3c944ca45e59146226c45888d10f0a227445091bd1126179445a88912e8e4a3445c45e588220c6c991809d266220947428891025e571444c82f727e6179244dc8d11146226c45a88c726ba22e2463c4d12925226e46888a30f0a227418d9323013a490445c88a108224cc4302882910b653cc7be88990b72224a44ac8e5237a231c450889308be0c7417b94c71012367c44a88b911360bcc1518df291cb46f447289118a0205a2472d1bd11a2107c46389110192005429694c702520bdcacf8d991b460e1447291a11b4a06640df8d909223006c01091bd01c6245a463c8d10f0a22744638951083e2444411880314864d744ad9631267d244618d933112964c8cb4e8954918f1e14468892d128a2444463492d888e4e82488c89d083e0d344a184d5109a209c4908825231e3a1424f934b125a19dc488492d86364b4c081933b129604344968d9f298d4d2e393872d12b62554ba3933fa37a23ba969c4d506364af44a5932325a62552488c6b30b0658b44884c0d8b12303299dc4e908ed4c56393931490d31354097841f0192506cb198868a633040c22052f5820619dc8eb52f3882a4dd28ebc4e10ffa1e0c43f91bea35b032473551258d8a0bc43028f18a1c3120c384503ba82e4d0c9ad4367883a4cc44138921104a1fdc267849f069a0e4c1918367267d3fce03580029f6b52f49e68e8e9eff0c1cb7f4f2b84760592793c49b21c13c9646885390a6a18c4302862f08a242926bfc6a12285223606486c5084222324d3cf2b1e4a09941348f269347208ca0c499da0763fca3c2d2eb0f0a2344010801b1142531c8de88f301c605a4a43498184da3dfa012c31b002a0094010801b11fa4c8ca6f497dabd20492476c677237d22363c6888d0f12201c30282f52d2a0fd23c2d2eb0f0902b636084e127661ff4370803100fe02b4456d12529011e168de88ed0f0a2344010801b02d2038c45680c9122f35fca6348ed8f0a4bac480478591a246f43c2831b08be0c7448b8907264623f48588823234a23b4481893f1012242a49fc2f1134123b639694c72472239470182a311d9245e8de8785127e4d7448b493f85de23448de878508b630dc20e897d099e268a48bc2ef133a531c6cf893f122e0a8c8d647858d82134c9ae898105de04cc8cb878523ae0c3c242959910462094a6387c7231e367c15691bf04ca24fa4c0d35d0d820c6c48582f122fa19dca6384af1b3e47a4476888311f925f64688417081a25f49d0898093470c6c4d193231359269639987a693431b14302870a933b0c6c4d293231371266618d899893370c0cb674999934e4c8c4d048d38636005401280210036234c99188de932f1c9c8f049698d9a4bca468c8d125d62662499d60d024923e63508fb491a323444b4831b08be0c7440494c7237a26746cf88f912665d1c9c9899b2646265a979c4ff02724e3a7f2c0a11d4d3cae7928f2b04c6099c7f252eb89f2531a934d6131ea946f627f94c6a307127461f516d9d0a5d428a5c4c109761262769c4af096249ca60dc49f1835353e5308ba50192353a762ceb71d8a07b4769513badd21412898c14701da04b498c5115840a5e2287ac4eb23d13c1e001930b00f138ce7838f01037a38ca82ec4e50a213ee605380a114953ece27385109eef20843d742878b4a0a1a7b1c26f21113b8e0fa94ac9dbf0f4405c4ea38b5a183a62cc43528910d3e1a6834f273531563bc93da98a300d40574c4b8ff60ee2623d1e72d391ce639c831b2645310e4128e85276530f6acc848325a9309693986b6982b13b490f4b418c0a28ea3e6c41d0c0a1f32554c0c31151173608485cd0e4a064c55545cd8b9a0422503c72f2471249607093508b9b064c2e649238d2a5d7a3b3c6c52b81173603085cd05e613343b38a9905ee0184397923920ba0a8c54b4767aed201822e6c1931d02))))) (q (q (q (ReplayFast.packedGroup 6 0x375414d4dd782ce058260fcc1f0629303e27086bb096a3a148c78145181e1b7a6eac6cf0da613f40bc9545298e35bc93b4dd3a266159cb634dd1a4e60d6a6e6c7c70fa1309e1118164876f118c1db48979b9a19dc2e6889729da4bac6d98d6f1686374417b8c272b6e17342708aaa9ba3225ca7692eb1ade36cc5a18dcd0cee173436c84cd1556371c27095b7184e468460b82a322b6416259cc2ed2375225e2668243134a02f43998dcd0cee173436c8c2f1ba2059c35c8dc70b06416477382a3112e2a5c3508dd2912f373433b85cd22562ce444b4dd3937e2a7c54e8523154537463998c2f1b9a052c0928129279a00fca3d801900ba046c145937c9b9f0bc48dd4dcda2b61ad26e3c2eb13b3485c17348998b8a535ca62489793b2225c44c8db3860622926c9d4c925a9229e36282f1061e466c45387d8901b203470a8e1c82bb05740b44d89876a38126c0c38125dd35aeadf80b09ac312fc22e84b11f56446c1bf83e4901b0ec470b47378af21cda3a5c7df223a52022c8d6370b1d0fa608d8126847b08f46d9859107d11cde112883087d308f46d983e92f1237421f4c3e9047a36cc02581970aba1ada1f4c127047a36cc2c8823d1b6652b4a5783e88b2308146e8458d808649c22a9c549036a15c42c7451f8ade164222fc22902c910de2ab86550b4108f611e8dce856b0d8c88c419f80ae067a11ecdd1047a371c15a858d1b26362401b845f0416154c11e8dc7098612c405e83a70446360411282211bba05940b481270a02017401e807904860d7422290af0c62375c33083ed1bb210dc0df97032202203222fc45f1ac206f46b58033056a154c11e8dc70446360402a807d0a3e42922c6c27d04420a6a28fc16b0e961d343c881872112147c6ef873704fe0a2c6e680f91b11117e15a823d1b8e05d426184c1097e117c22e8463096201742c681bf1bb2088ca1980971baa589411080271ba6059414d803f04fe09346c48ddf08ce376c32b85570d6a2ebc77e838507c1376e6ea8d6b097e11742588ddb07ce0ed465d8d3b05ea2e122c6c23d1b8e08946b58175097e11742588d93024236242c68dd90af250ccb8688311baa0f9c6ed8559076a45945f3458d847a371c1128ddd0b1a376c10682430cb637822c6c0330aa65c0c3cc881f0ade15242c6516588ce377a15ad1871ac245946c480370aa608f46e382251bba4b4c6ec8549037e5c0c2b78799103e1adc15a8ddb0b1b18cc2c652d3844a05d426184c108ba15e4a1982232e1a58946ea8831044215646e981651bbe119c6398b4f05e6324a8c3c43d22cb154c22e8463224235ac019811b007e01346b08dd5037a15540c387970ea242946c0823d0446371a2a9c25f04da09bc1308dd11b12377c6e693171bb206fc8908d6b08c645949a38dd50aa63582890c0452dc1154e15a8ddb262e37641b181f1230d0ad637a92d2847b067499f823d04be09847928dd1056a373211ec5530f1e44d499f81b12242067c2b980591bba08f46c0534788ba118c01f828502354c0625f845d09624d5c1a145538aa64c0299fc19d053d154e2a985491bbe376498bc6af1bc14c06b80802d006e35846c481211b250a1e0738286a5e715cca2c87a38f461832825c26f20954b7e33284549c2b0ed470a52d38abe5af270bc3b31c2d346621884351a3143f624e90fca50b040c9dd4d179a2e10b42148a3c9a2f28dc21a8d16a14704bca6c4f479e8e3bbc84e83b3213d415e1b0978c9e8f3d1c85183b11ded3d1e1d783b51de919b682b866d1e5209bc7a3524199ce0c8c68251ed886629428d4c43b02d1461e1da8626859316b4a33911103a50b1e16482c6850f016403e8286a2d71cd43578700a2930d7c313434186824dfcb94513f992a05f45fd471b8ca24f9a345c2f30e3500e601c868aa08f0c048235119805e5b6a7ecc42b1fb1116e177845a8c4f00ec31350a5805651e2481c4dd12053f8627096688e731cb439c4eab89ae3aaa7dec97f2bd93d8e2a6913e8e07153c3814f578e5a5a82793c4d11e4d3c9623194ea865f155419741ff83fe4522788c1bd1ec53bf610695d69de31b54afc4eed840e52da1d2c2132851025604a83a49d2f13a488c497f92fe0052065c607019511ce27584729cdf1084b18474988261d2271bc42d29e537ce26b92de9b4b127cb07432f80760cba6d1c7071c6e5d924d4c5790d71268e081972e932b10acb75498f89be263c25484a72bb64f6a4c7c4df01460ef498b87fb095621ec370498da84621324c0c12f2b7125a68e88311090a46a24b2c13309a651a24add0b7129b06ac14f49478daa4d1a313c5550c4e06124a2c54f215524d6bc785ba925b3f840dd8fbc924f13a4b1d49179cde06cc7f349158a9e50fa488c41f2891240e20a951891ef0f94229833507cd23d6133898091df531405648e98c5a5a0a472c3b520f5237e20e850b2cb1234e24d881091a318b438f48c78ef2483a451d0a1214618cc852489589ce1b3416e93de8f0b0284077447d85020a0c23e453989d625a200ad2eb002905562108154802b005429c935d135114e600a853912e1179621093008a7300548de890105e61e144a682f7298e367c6f98915054624d229ac4dd1ead02eeb6596708037127c9ad88031345005644a878511a2008400d85e5237a038c29a80150176241c4c784d11de2) (q (ReplayFast.packedGroup 6 0x1c44a614d37a20e330a69ad2a301860bdc28091a1238e0a7c11d95851a6a1cd4b2e4d3589aa16e4bad81929a5f49442808c409a43485c17b8ced824a54fc4f145e1886a107c6a345d58baa178265dc2dd29ad32060a68c4185ee468414d8be784ae05a44f149a39d0a463c4d14b8582d23e8a579c41f1a4258846a349a3828a395c08186771bb5266e623887c93171074b654989904a5ab24c2d5b90956185a438c0a102811c66676898b19761c6469d82f1131234d43628af32de204c4b9d809d2b7231044d18c81133634dc4388984933733b48d68b85013a262469a8af30e3234ec4c58cbb2de20bc4362899b2761268e67689891a6a1c6469d898b19765bc445382a317cd262e67691ad24a22e124c3c82f1cba498238cc719170a34bc67647199316261c1838af3134634dc30ac7270c2a1c624d1c9891a6a488c65d8307246a34e4269809d086a4ec4b128825105e13247428e5d02ca479406189a2a4470c049118c332b09024e18086d30272125404992229313262467651ad95e6262469a8d2f1a761354345928319760bdc8d093349a5f34bc9448d389a5f262469a91ad1a6e492c65d95850bfa18b4697841d2d3a142c41796590fb63104ad8933599025a145f3524b931234d44b2c2ef12c946b69258be7130e262c58c8c810546262469a84d3285246b2925d2871a7126264c493351a7526164c28d38a35b4a3465d4989a4962e141798af3025e02744c28d3909ce1cbc50392e50d721ad46408559235a34dc5dc89891a5e0bdcabc8baf053d46b62218be71a5e0a8c8d653359316261c6b7524b930e262c6d949899976262c4c3898905de36cc5c2498986221f443e987c71d0a463c57987131a721c9469d94cd1d022e12389c1310c42138495a87fd2766492c3894985930a56bc65d4985930a34d48ce93f8930b26145c2974715e5261626983032b5e32eca1b9223013a34bc061841f2daa208c41296cb266a463c30386092c9259a44c2975d15e526164c289891882152cad8867b190156be17895af28fe34d2ad7c98b130e36ccbb48b84a7f32e144868af291232244481533daade435424093f8a1ab55bc99e90d49ca706d47294a3b8c0a1af426e85c5072628ec3fc88732b5d0b0e1618095099556fe0b38122ab53139490f558da97a0f4487355779cf63fd40e0908caae33b9c84981ef207155067c886faa85b06d480d502f85fa187ca014fe38546229a762d42d205e3b140f58fe29c2b3854824518b8bc64c8c026918b140554e618e831f0806005200dc5fd16f6006c5c7552d89ae43f2349c4eb0d921a4c37e42498b5a092230cc61f002a1862a8cc45d2e9143d60668f910d693f9e00c800d02353f6e9a98162827f3ccc09f4f79884a0c8c1dd4f35800a3de2757c4eb25623abc87a4f2d9e6a3f6c7964f8f803a004405b4f67828e3d2ea6687789e67003c7994db584ca36d279ecf4b1e7a09bc1388f2c9e7b3cf41398fe69ebb18a4ac24e559eba39547b34f5daa323e3c0d88f5caa3306d40dc8f52a9f3019ca1054eb89ca144aa72c4350c8141c67c0907124161474a6f5071a0e23e067c48f8104c209941318fa11eaa5c9c78f545797d6300c2e28c04a2234ee48889456a9bf3e247aa826d1e3d535e366932f89da4cbaa64c87d0f020502838d0412e22434c0089410a083012caa2852b03313cfe8268fe9208209bc13690710a3a3cfa820d04d1fd2098482047198e221c62a5fc24d2a8152de27491e8a25f17bc276964e8a97152c89740ad875a02b2a54c42d0b8a0ef2930c0a124c14ace21492b2a36b46d461852bb8d8e1c8437f46bf89aa56e4188975d025a4aea2d3c6bf0b4e1b82a4ed1430f5219dc081936aa577030c95d50e581e20c4406190e49127224c998524788564cc408688251d0a491aa49c82520d5521e23386da90cf1da43b78a431052219c0a7547f86221f443ec9479a34a479c61e544f89c210b405185c5077a4f6aa22d6c305390c2eae9830aa51f135494790b0a85b3b140f781f11f9517a62f483e6a85304cc17795fc98631c9c618542586064d529b5c4e126d5508e747928b22d14ba622192e8a837059c0925419821a483ca0bd0dd277550461419526a7e718cca3f53e78a9a00d419553df87f6113a9e5c20922054eae2a481c121554e8602b81b300e1149e29394a8a71f01fc0d981eb05914de63468674a6eb13b41f24ead800a3ab47bc81eb1ebd4d6e274921e98331354b778140877b12a42558c1907794d4609895aca69704c49c481510f0e098ca72533f82621384ac692b4a62f15c48a652d38cda55144ce42ab85563e028cdd073284a41228c3c779090a5cfa7edcfe704c63f6a6e9d7271ba51b8e2e1867f0dc530fe24d8c3ea2cb1714684515babca17c288cc1730ad2446c94e8540a1b313849ed85c50146541a852d0890d3a1ac2844c55b0ab247a277ed0d90b5538762ad83de8cd3004403c45ab89aa21320b8c1710262134c2788e850f92463c3fa95b927b60abc36f86e1063216ac04281d30cd2152c3d587ad0f5e20d41cb87470c06173a6efc1670a29375631a8777a3721b82389c0f900621ddc12547118e220bb46ef47118da61b1c1728bb50e261c444558dd49c2f47945b24e1584c63d226f0c94d0a81377e2648dd51bbb309c14f4dd99bb21ada6edc6b7024e3766b71866c9bab) (ReplayFast.packedGroup 6 0x5a0e24d8a0e930b3a148c78984acfb13949f8c43b23813f6e02683e29f430c1c14f4f2186123c849f880151fb53c7e78f8f9708ce3e8216bc30102720b5ab38c03d2e1602e21e9d57709990f161e283d309954e1e00c9386acd713f4a7694c71631091e2b78246accf136c2328145028e040c04c96a5024d59969e296c2a30f04bc8c34285abfe0a12b2cd33326f5461e90791870e8147363168015239947664f180fd23b1385e63181031c2d58f6b97963d0d6d0a161429622aa0f1714a835591821a1a0c8eb4dd1821a1a0c13b4623886603c2142c62302d213f4a7694c7060a049414d829f2b3e0a1411295908c470c1c14d8251053e53b49ae88e9035206ac311931b1ba21a7c901462389fa188c11d91cd2392059435b84c30b3a5b0a6e8c71f2296130427e86b72b223742b27c245054609dab1ec1032cc958ee261815eac672d446329213825e136c0a29213121d4d062d39340ac6353fc31353418f8e04bc26d84570d8255cc9a082b30632002ab11c7112c49584e17788ef8d8204c418887d10fa61f1c742918f055e58f4477560f821a1a0cb42936b0fa51f9627e86b929da531c18287e50d69583608693eeab235c3c35b481b90361b7a46ac6c1276604c4ac888d4ab970bbc09795caabff1ca4182871d0c5a0054b0086e4abfb0bbc18855f99bbe12dc6eb40dd81ae037401342958c420a543fe48958db222542e654f7825e5c6c18894d90bfa1f4c0618e85115253daaf6c12f05de5752a22d44500c157a6180889aaa1717f445454f7a7b61c6271bce3729ee542a4c2c4e11309576e3e48712abaf082c1f255d38cee48828b6d06b22da20920f2d0e903ca1502ae2d1e720d5524e7429492a6234e149888982ab87541c0a44f4b9e964eca62ad4cd18a953062138002a1ff43fca6055c1825e04c45b0499581462652a22c0c30f09263e2e2842d131d47ce20584b3098a1bf28e2cfab20f53856446898298b31304b614af382824964079496d89c2185c8e295b8929341647a48e1504e2434c84b4911a99a208cb298485090647ca30ac3070c2917864a4871915e6244462c809d12da0c1c26a829f11d217842848825105e3a143ed8e5d23ca040cb9791e3099253c26e6cdcd0559316662c82a90a021cd46f7c30309fe1ad435c829f053614742bc965d024e459c13f837d1c1e126262cd2cf12da37bc04e813109aa064c62c80a11aae492e17895d49bdf135404e8303053e492c6f78d5717f2324c15196ae9bdf0bc44538cb12b8925b6a22896d1bdd511668184d50a02341436095c1013a4d2c4128e85231e1ff49d986e1256a040c04c85c10cee1adc093943311d25112ae0cd051a0613542808d070e6a02749a588251a77463c4cbd13d1cad25b668184d5132e20944178e851cba027421a8303013a17bc276896d12d604c414f81a923ca051c08181270132019c07880c302ca21bc626c4c700860f9a4cbd34b0139244657989490e3209044cb8c4d1a762494181809d2b822442626c2a91bb5244662689111a95570626a82f12986142420f947f1a9156be20f8508a8bf4fc47ed5445a8be0f8a9a5c4d5276146a605095d49a770184492809d122233da579c9490262135438c8d3b15e637bcae195c09bdf340cad7806095e71c644a494451a762bcc27e94ed298e37bc5cb8b9926960bb414f91a90e2253c26f7c719129251147b88deeab8b32445fac2a317e937be69d8d031a0a2dc44b6896b15e613f46f7934b05da0a7c8d4c1ab29e212d426084c50da2480c8e485ed0d6e16742ad96c307be46a4acf534b89aa3bac2848435013937be6828d0305521c441728c731bde0bb4b114def8d8213547758c3b0a12140c242841d19c24d2c67b8def10e9511638c894925122bca69dcd3b15e53ef625a84c507c134ee27e872729da531c35c8fbd1a761ad48d38b190b36186cb5e965d2889570e17794689eb31de47428a43104a3d62ae0cb97167656be62c809ca9af0bc4a3f4af38a02535c04e8169026213540928103028a3a144128509276216ac57954d78a0205a404e813109aa0aa409481250206376ca6b81451d0a1e0c412887f1876142495a841f0cee1ad435b859f0c8e51ecb3e805b2a49376ea76897f1bb5535e6ac92831731530e36282f12d9d1edebb887b6a7f304c4adc51adab860a4a775c823104a1f1c7428713a31e1c4a697c0c310dd2f2620f8504929314044a48ac905ee468414f829b04ae278c111976a92931c6469789491792333c1828ccb09aa02749d8829f104a3a146318b61044608947bf4c638a0205347754bc99996329c26a8501013a10d49d88825105e3a148c787db235a2d8435f8c2106061c14653829f17925a14631924b199a1cd499ad13d24dd492e27685ef05be1a6c38084c9184d46b66538ccb025e0bcc4b44d3785e61a2c1884a579d0a295a658d5bd276125264198d2f0e322524667494b8c12152a4a4cca709aa46b45b08949129602746588509104a3a1441787db0d7e30842f383031bb62f2414f829b199a06a4122924a996310c420f8d371961492e4a5894909aa1404b4e8825105e463c3ed8e5d24de436c33b8cb10d6a1adc035865f21ca4c2c0604ddb8e5a43d43658ddaa35b329c4a5894909aa04bcba382f3199a465c35d8ddb8bc61cb487a927f233e0e6c30985bf03ba0b8269dcb191a73))) (q (ReplayFast.packedGroup 6 0x1ad428783e5238222dc25f96c285673d3c35e84f509b6115c09882f105c646ecaea83110bfe180430286790cfe026c3e887c70f9e0acc18c939a920b22dc05a8906917301a42c28def2a1253b427c94c71b6624344ee47b9ac7644da034c7b90b0a37bc14288eb00d2241445c9700920b04c426d845709ee572c17795ed0216041418890a32b46026c3e887d3018e463c9a048b982621b044b6889726a213e4a6394ed09b6115c5c684e51172040c09389052c4201d42228077172613cc48382ed062257548dd87d1013219dc3e786b7072252ca483c29b053e094412781ab2402009c05988b6920b040c0938067024a2cbc2328b832d165c2c24e84330b122414176831123761f542339328920b13e4a6394ed05360a7c483824f03525c5a45cd351171a139409886c112da225c27c94c729da47948eb8e850f0619dc3e9887f0d6a1adc18886e105da170414d829f04a2093c0d481ab11722cbcacf8b830b42143c219806b0ab60f8c04c8af280d323ac5e88b69120a01a40868c6a80d323ac5e88b69120a040c0938125025e56b466084e512ae256427c94c729da136c23289372c42111466384212b4601a4ae382ed028e225c14d829f013209440d59201116d24de033812f2b5a33045e88cb72d16162449b82ed053e06a403c803d120e090a49bc43306225ac43ea89210921241e27c94c729da0a6c14f8251035648048b3850f07c5241609795ad1982255c4ac84db028a1df43bf8069124245c43b78cc72c4232dcb63849d086601ac2c4836f27160e6421d834b2bbd23ae27c94ed298e36ca45cc4452e3222de1f183e506664c123dcc2850b0a28946f784db0f72584c4f547b9917222dc6d945859bde0a142c287b91abe485c64d919d174604bc179920f1d0a1f4c92f8c008f7316146f7828511d624ec90b919d09b611943dc812f05e62ee449e8b23126e24e45e08c8b05ee0a7c14d8f9f103606ac12c850d0a1e241c64192012c4224148e08c7d018602648f64907885a2c84709887518f9241614f82252c811ee6232890716aa2414596810d05ee0a8cb42829f05363e7c40d87d30faa06740d481ab048a0964286850f1d0a1ee43d2827704ea5bbc0a0867702f6026405186b71716160c90083e303960f948e0943301ca03ac1ce80e31c652c8e179810d2ec12c86216849d00d61624191942118260dc249ed1a90b9924ee90b8c9f233a2e9c097920f1d0a1f4cb428c0491d7298c90b8a13021a46744f4883985e65d823f6d25b051d1ab621d92c68b0b37bc14285850d5a485c8ce890d16a6583c59546ada42e3274341919d174a04bc8c3920f05da1df43dd829b048a300c1518dd08b871394b3345859bde24ec49e921709f24674a6394ed121a3d3c154846505ee0a6c14f8f9f103609644e6850d0a1e090c0ec85850b861ab43e987ed2d0a2d2c900962107322d241ef849d08661624035940a8d5b463c301926f1fc22d2c33b85c12c420e6435b8e1d0b41170e58d8b23272a588424e8b208b0b243435e84db218616145a686830546307a2c2c1e9121a3d3c21086050d5a1f4c42b8885062a5a1431e863f261a23ac2e185830b0a06fc35586b71072374c7e746ad8c0a07a4486918f0c0649bc7f088eb169619dc33c867f0b821adc2c1863f10aa200c8d2930d091e1ab41f788390722575c81a50c396362c949ca86030c0a120c442930c927b485c8ce890d13b6583c4eb493b9bde0a14b7f84db09f2467490b94c729da119417b8f9f05360a7c40d824504b2095c0d489cd0a1a143cb80812f2c625c143e988572d0a24f449d82432186040c093917f00d23234a83835d0866162403c90d90c8200f4af58c84a2ff513c0a38c85013248048bf50c3927624f409784db028a1df40349171191a430ca83cc7f2c423214051842d2a0d430e26d849d2ba211ac64283212402430ab82c4db1d0a2614301944f028a051c44b8c8502060264900812722ff0f94985917eac63136c5e1810d0d06483c8c1877d0f061eec8b8887f04f211bcad99630ae032d5cb078b2eadff0a1490b8a150c061f4cb4289feaddf21c42e654c9816a4d5230bc0a12992185a9cfc0e12c81180e08686029bdf0a14b7784650e6a1ae435a939f0cee5bfc39a86b90d6a4e7c6ae8cd305e20c443e894cd1bde2e7ab77c4650e6a1ae435a939f0cee5bbcb7fc85d020604946f78168addf119439a86b90d6a4e7c33b84db2dde49bc43f87db06220bc46f79334addf1cd435c86b5273e19dc66a95b71bde2e829cfc559273d4ede09c82fd276d5bae10e9038add34d4c95156db85b2090ab67c90d16c95b1e66093bb196d5a0eb418b9ea66b4cd4b60d13d22554cd65b190b1104a463c99a424bae7221dca66848d0216041443987f504960eb47f056b78606530ab52c2f1141d565e2ad85a0aa13136c17888eea2ef136c341917727293e7e8d08f9e9b7f483c6df9684a3bb0bcc8d997609b9b542430b4c0985ee206eb2e829a8f931c44acb47b78e224772301c68326d501a63bc84f708ae1e0c43f85a70efe1dbc52180c9224e2cd421096c101e23024301811f023a03bc0408069103518866e6831084971b0409784f709b6115c3e4918f0fea188415791bf0dc2020412581ef0f6d5a860618a432d555a562c48370a8a31274ae852018bda514234ac69524015a2621580a324ad) (q (ReplayFast.packedGroup 6 0x42c441787db0606530c5e6968518cd24de6688c95126704c436282f1241e48443bc42758b724a8c070846504ea42c441787db1a6a107c5f783150546322213acc95189e043405081410efa471c5fd913f0f76091415182749167136c6ad8c9d216204344128e8523ca050466c80a10b72315a445c9371116485c0b484db116642c44128e851c2e0492459c16923ba2e72445cd5b174a124685888251d0a318a0e4c4db16ca07245a940c789b6124424d90b1105e1f6c0638b532d0a2caa248cb9d192a04bc179920f1d0a1f4c92f8bfa84970c0c14d964f17fd064e4598069050a064c39792e524ce281c458824b09f2136c35a86b90cee160c248810d0d7e0bb418887d10fa64694742859524aa438423646bf8d720a6c14f83b703564f148b34491881a53a418887d10fa61f547b28e8512421afc09794d923a253340a393db0186039424895f118b91afe5a28b4d026210ec9ed8b4a8497136c35a86770496043435f812f2426483c742873d8fa61cf235fc10d09b616165b491e51d0a1f4c159424b96ae31ac09782ef2bda568c0518c8d087632120c9c8b300d20a14499824b0b0a24e426d846519620bb40c9816919d9064e26d8cb105e20bb4858882f0fb6209474284350d7e53b48de829f032606a449d810d241e5a1492a812d0952059444580e1178d24ee26d8cb105e20bb4858882f1cba1f6c4128e85086a24f492b9689028a026462f8103127524f609684a90956059444580e118c1161649c893d02d247745b181310b0924f6181829b053e09143108c6517965a143e98e85241e04b4613462182621b141788620927324e48588435104a20bc74287db18c60acc49e86bf0325253e07e829c927b42c44178e5d0fb62094742843509fe136c65882ed2c02531c14f873d035204c49d791e5241e5a2404c8103190a24ee093972f09da17bc03391e3189a439249cccd5193204c49078e850fa65a145ff48b9884222e2499c8b300d20a1490b8939127624cc34d80c505be367c0b48d9b02521adc89b972500f124ce0b484db126642c44128e8523ba32c417881251666040c438493382d2477459e893316c524ee0b484db127624f434d80c505be05a46cf8cd5174204c4af695552b46366c0518f951a9a04a489b8d3f2e5601e249dc16909b624ec49ed0b1104a3a140928c63020647945b4493b99aa2e8462980a12bd924e603489378d36367c12180c5120d24ce05081312495241ea7694c70cd5241608191ac91731e1430296cb0ed122ce034828502f61cbc9338a0711621ad433b88b3026222d436282f1117240f49078881890622043bc48b985e25d9c4ed48b5942a27ac17791869167282c51289dd05e6461a458c72f25ca13e4386c2f70d720a7c0d59167278a130c867824282f70a1426d824b02f61c348588825105e3a143ed88b102d2049408191e5115d22c64128e85105e1f6c18188af0262530c9078a14915f282cb4289ee8fe72c74b428b448e7b2f44b428c6a8e1b28845088131241e3a143e9968513f116165a88dbf1651072608691e482f701a434d8d9f04960a1426d858521622094742817b039253b4a638243018a19ac4ee8169126519ae181829b053e093c2ffc1a92ee9031608a80c48393126c26d80c682f7161485888251d0a318c2c290b1104e1e944128e850d36136c51289eb23ca040c093806706061adc4ff829f0b0606740e4817b052e170e16f82428b0b136c2c285c32aaa28840b48a5f091a19ac09245c393ca16165108a5f07ff04c417886c506060a6ca9b8310849701a4232824b18810ace5ab9685165d092e2dc8242818f0bcc50740c585be062c14b409f857a486a034c069013e16141428def19ae357c17889ab135a0c443e894cd1b662e8a04fc069050a1614a988def09b6115c1598131013e13d417880c711d6243418895d523761f443e980a30cee1f3c742918f17121adc1c880c51fc1031e178917709ea04c426d8457018e092c4f340c7916222bc6d9409f8566027c53040c58b82170a04fc9af136604c426d84570bfe2e9427b82ef21465ac4af68311018e0324062811d0146027c3e887d30e7a0ffc8c785a70fe517fe4d889b51b650ace4a78cd912a236ccb67406980d216146f7828509b6115c2ff870d02620acc09884db08ca26dc4dc8db3174e0bbcaea95a329b202640518d51018603940738d4308760e64864800309ca5a2c1f0470d850a37bc2c280690bfe136c4aa8cdb12a636cc5b38bb90e1a33123a2c0c310ea12fc864470d85e604bc18894d923a257543e880c30926028c8d2870d197d17fe5318a23116622d41788db32ece27a2159c4f505e21b1417195d5062246a42ff86050146026c3e887c70f9e1d1415740698b0a37bc03488b9056624347a786bd09f253b4a638db316ba241c5a289052b42246c5af86051e320bb4acf49078566243435e84db0d06307c1518b1c920b3d3c159890d29da13e4a638db316ba1af426d89070206049c033890505da0c4478c87d70bfa18146ea876f16be2aa40784905920a090a483cf4f121a53b427c94c71b662d7427286bd0c2e225c48282ed06223c643e986051d0a463c5af81411fc20e6421d9206920b139414f829b035206ac1289201120e11144824907963a2d6c8b3843300d6143c783460189ca13e4a6394ed1d0a4dac0a086770132) (ReplayFast.packedGroup 6 0x1f3a0c9cb5116c6064c5cf449189b62ca458e8b1b02621b14178810d2e79108e23283a997ce485214ac4db16a22df408682a3093a1efa082c00b02e201a490b8295134a1ccc617810507521ad435c86770b0644ac21184912426040c09389a50e661ae4082865729de090408482e7017a52bc7634491944632d42918cbe8847136c4fe8bcf17d22f8c05190fd21ba4eba082c733020a4a021d4c9a5185e1ccc35a86b90cee160c1d48b2d171627a42918b808753136c937887d102e373c5ad90fd16b90a5690b800b00d249fc14a82f30752126c24843a9921a49fcbb48cd2852b01a40b8921700160a5426d9683052a05a4092810328fe2d8cae487fc852b0bc45b18b6721624cd4412918f24de0a1633b949e84eb05a4acf41c98cee3a92085c42324d9002e0b88069050a0724005810b134a1ccc61786b50d7219dc2c188d5026222d413a82ef230e31fc5e18523190909d65ab8b8d28322e0a085c1c9021604bc14a872d12321ad433b82750936242214ac2950752126c177849189b6283a1d4cd5d24ca326214accdb19aa5834635410b83922da45ab8ba102620434b06849b121e2e9c33b926a801701a493f800a820b198c972400b850a01a40b881c9052a26943998c2f09221ad435c86770b0623549098103024e019c0058d2d1a860aec531400b934a30bc0e4873309221ad433b86b90b0623549098103024e019c082810b1b3e531ca76944b025e13dc31884db08ae1b0400583a91482121c9ed8d1f0ef2110c1cf96a125c50ea626d8457064643f497c880f10321f3c3c183a9028d002e36082ef0b4604bc27b89931322292c48593b30ef21f1c3e7800b010a0aba485cfb912a5002e27b8a430f9e4634b55811f0192002a46acbd1196e33042918a248923269461781c916d22e344f58b8302624f6c3bf8b2f0ede22ca14ac28500d205c446a84911aba072466a9555052a34fc93c84db23ca484c3be867722e24a849dd8d28852b136c23295b72bda0c4433b80990fa21f4c950893d0f8e3a148c7911b05292356142806902e2072426d846508ae2da45d38ba102621b0427890b1104620943e78e85231e1ff49d991bf0dc2040c04c8677075a2e3449e92a12d4d072646a872d180e072215bc2b7013d072646a927f0e5a1ad448c8677039204bc13a849b0e5a1ad433b8909a4f2243a13acc99274e34a20e4cba111aa49fc366872d1212242c5ab90f5021a174c48f84ed039249141cd840d0cee0f9413a93c2923f04343968b8d26b2469c5c148d588ca485c46a89078e66302246ac46518811ee606184068393126c26d8505257a4b64412867706423a140e4417180d21ee40b848798146222a3dcd25124fe1cb427f83030d6a246414d829f21a60edcb6180e1217111ae30c831f27320052125c1f11d4d05c6034817102ce1ccc6ef84b702be4f5ca0d96f9025105c6034828524a223540b8824b0f7221e485896b7216220942ca8e850936136c634810d23020504220846b0cee026465f8321127921e624d84db193e336c086813110d647946a18e85124a20945e48d508f73126cacc8825231e254424d9599104a3a14b0684db18d64fe41208c16849705c412590b1104a3a145118131241e284a125c49b2b3220948c78e8510461f1cb0684f109b6115c49b86bd1fc2282c09882f1275e1f3c15780ad83de02b20b8c171049635746698933192d092e26d824b0f7204c417891a922ee090460847b98496319490688788497136c64c8cd5021a1a0c8f2877d0f76092a0b8ca5d14be288417891771421037635e817081af13fc06b80dd0f72009a46ac8d524a201a426d894b0936247c4aa96a5216220bc72e84ff00d21194483893b022a32fc093842b29f125564a590b1104a463c4a8d26f0cee25420b8c13105e20ab40b8870a92a3527c35a491f929642c448f96b71445247e8588827124220948c7849b09fe136c232926f0cee241c181893b21b61adc08a94c3143628642c1812708460c8c48f494b89fe119448383031276045414d8127048a00f403b80431296188465e8cb301460c8c0bd8eda9297188451048d5a4a201a4142846511aa357466d8a6302625a246a1893b89fe531ca7689070606045414d829f024e09440d580772d1600f44a548d580d20a1427f94c729da136c4838303022a0a6c14f812704a206ac01e80770086252c49d84f109365664412882f1d0a397446a89511fb24fe44a9c2411889254665b8bd11166330246ad18f1d0a136c51288d5149524ee66a8a5f17fe34a469f893b24b222ca4a5c4ff124a5b0c2ea84b1097e0f9a49ed6810d6924ee9fc824118a524e6261816490f3136c08694d10d061274937887d10f21e0440b87bb028211bc6e882790142028c1518626872b106c1a692f12eca55bc1ca894a926f298cb068a14920b090417548b3884e01aca10488ba82e0502440c7330d691c3694891e4839313b42f181c9248909d640c8099217d0726262961707cd064e178917682f7090417340c782621b14178890523c901a603480c725ca1cbc27c8193050a499c503817b0d6a19dc38686bf05da09d48c38b6503921b14440903c84eb2d4cbb38c6682f72e9464e812f241e1de435a8a430cee1d04242849d029e34ac21f8d4e818f064c034828502f6222c13a80c71ab62e949c98c9c84eb222c4598275126e)))) (q (q (ReplayFast.packedGroup 6 0x22bc0b4966b183a26b20f2c24d25560bdc0ba81e4935b02742f08b99173610ac52685cb13ca2cecad895c0915f05a445789ad183a354a4d6c83312a226b2457cc1d17290fe6066800b140a26bc0b483f90e6a22bc09789e52b1e36bc6d8812502521ae4b9281172cfd22be0b483f90e6a28246d78db1024a04a435c972525350fe60b48a0b025e279422e871109aa22bc7b882fb05ca0494094880902260fe48388c66915f135417d8c631d0a3d643e988ae9417282422e871109aa05a450581250252202408982fb05ca0fe48388b5287f332c421a82ed1f321c7c71f83f92165282e4ed82fb05ca41c24d7ca05019a002c50581690e6a36c44d7845d02521ad435c84990d3a5c82505ca052c4526be0b48b95024a47644d74a05819a002c5028169141604bc60e89e593ca0272505ce6d14132e6426a809d0bc220645cb4a058016033450287350fce26bc5ca4a05940a03340b4800b1cda04947398d530206332427095ca940b03340058e6d172909ee3938d3904f630c24f7ca152e8e284a13dc9e904f5279634285e08ca717f49e34597936e251c35b92a10b2e191c32990e90a8207844f249eb82a22094ba049e98d3a166c35849e58b7e5a4c25992a523e9277600a84fb298d26e624f8c3a936f1a74b4649b5881e4bc2493c117124d0bee9ae94ed05f6561414d829f04b213f422e862d239e4734b3196c293670c14ab09601239926c68e6958493134a5c0a88e85090a26224d7cd530e6a5b046aa49ad921a3552066c8eb019926ae0b384e32a1e17ec499845d09fe4baca768125025243e408980d706f65b0c85996290539264e12080bc9323110c070939125c524ce08c941a84ef09dc3dd87d48bff138c97384430e6642bc2cb835b21f10ffe86384450662450c34786af2cf6243a066c00b019a4944499893707fd10f6a7685fe87ff0ffc26a809d0bc2028c215906b104a20bc7428e5d0882040c181843c87ff1b644cc83ff29da255e91b89538226045c2ffc3030bfe0a7a499d251019a002c499870512a60c0c4ab829f12b20a6a4abc303053e1ad44ab873492b3434c11190b892af117427f86b72542191c32f96fd2d85254e7368933813a0ffc2f08933085641ac3428825095204c43fb8ccd271a090461043ff87fe332249dd4ed286e005417c829b04ae0a7c22e84ff254604e4a1b942512165b0c495c077024d047609c82fd125503360059251023a033449bd3230d32117427f849926e61adc939855b050b0dd42d040cd813a4b3c0668d55199e04c4342411da4a224dc49d89531cda0b9422e828512b204c4342811d12ae182c5f58c05132219dc8eb96910206127c3d48be4932313548fc9143020626445f2495782621a1426a895693233bf48f2411d85ca13fc39a86b50d7249d482c8677023a0a8c6019167086a4f14842411d89aa327408e90d72761256692889371276254c1428e6d05ca31ac4ac8bd10c1718c415190590cb6193c332866120a6415482790510a8a16942b78431083e162ca55860a92b31cd482c82a317a10a1673682e514c6289450a86c10262256439a8285149657741208a08850b0b945318a25142a256439a828523ae5a44081849f2ae9256682c82a313fd255e64f8c8512ae3a148c791e5023e46fa4abc8252daa249464644aba0d611043428955104a040c2558321231e576436f4955814638b48354953a4a224dc49d8a5f1cda0b9464c8cd51aba04c44a984e117fe0a8c18a82410fa656ec62949538e6a41641518bfe92a31a84a4f87e69297175c2dd493b9cda1c4422e84ff09324d7447483090e3e58048e78fa10d6e018c11d96c306fa21bc08b8126926f4944005809d140a03346aa8d59199e028c2158c432d3924ce2f080a309aa41ac4128e85275e051c66694a9199524aea9493549253028c0508d3f1976314a48fc79b121f117474b84e921d245ea0c9c4470325242e089811726a50cde208833727c5242622e84a90722303c2654901a43e587c87448d5867247fa45ac41d27461422432c4e9218110f621e91309033028ca5495ac8fdb0bc426a86c52e7647923dfc6bd09aa0bc4291ceeb2e7630f4aed888489e712dc09696028923422435b442388ba579488b4337a6861422193c7350fcd0c9619b91fe852b1ea497a91428327167cad341718d32438a08fc1030cee47e208ecc6b256a327a082d1430b41037643285f2819b17846aa40cb8bfa5c6a056c4f326cd01a63f68290801701a4082800b24921ccc232881b2cba5192005c105001605c403484db015a04bc1798193019a037461b8f7d2162465c41188250d86290cb4385952712047c08e93930e5a24ac49486b5123219dc62e846921fa0c9c190832518be032c74d8c6081bb02b4066872d05e6037405680cd0e5a1ad433b92792c65033626d80cd2e8e30dc9c98c68832705c4082842281bb44f48c340cd85e604bc066920f22ee3a143e9830f05462ff2066c90d192d02b621180ad0e5a1ad433b927b084602b439686b50d1a19dc35c859b019a246424894ed09ea136c22b8b5116c624045be8295021a04c436290f50bbe302c24e824508da0a6c14e880f047208b43e783910b7d02b626d81932162209474280ad021a58348f28b66815b42c4412918f1d0a208c8d287c709ea136c22b8b4516aa53a409886c5055e4ebc06e9669015a) (q (ReplayFast.packedGroup 6 0x5040a28099025a374c3f9845d05ee0a6c14f8257035606a42a090e909960e8c1cf80272d86045c8a2833900a10ab627c84e308ba3a3c35b90890f7d08b6287907c83cb251c17b92ab297e06ac8a981e4838f1cbcba140c788660d3497883ef01ca18cc1b540258036033400580250e5e281c04e80c7025e071c6488725045a0ab46a3941f0e32137c0518bf506150ab60648bf51cd5071e3978a07018e0274392822d038e22c41568bb929ee5da466142ad825e0ea46a5941f0e32137c05182ad06150ea60648e6b055b0a8c5fc422d85de0bcc4588cce838f324c1798bb929ee321a063c72f013a2e5c3928b9b018e0c443e887d31eca3a145c7941f0e3222c4ae093da818f0bc44588b60804b002c066801b004a031c0e3822d2bfe3334bb48d58845b13e4a6394ed2d1e3564097809d2b4653dc6a441c78016006c0668025018e071c00d95ff001624341888ccf0fa21f4cae487c70e25071e06384f9298e53b4b4781c7121a355a0e3d21709f2531ca76968f09c204bc69082f705360a7c40d809d04b206ac287850d1032568c8d4890d2baa1c646a58897013248048e040c7825e13e4a6394ed05da0bbc17986e505360a7c6ab8ccf1ab209640d592171a4213845fc8c9310361434b42850f013a1f4c40c8e85130a1c640a28147112e4804081809907c622dcb534025972e2e6427095ff173600940638b610d7a138478c862111de17f430282451e9e2e3c14d829d0e32054611b88a8818f2e64aff8b9b0d7a485c69082f7169e206c593850f0546416c6ea8f18804b1384aff8b9b0d7a13e4a6394ed05da0bc414d829f16c209640ce81ab242e34845938b4f05465a1404e8dcd0fa61f547a78c1f112e1e9438c867724021adc300858304e6071a00dc025018e1cb4ba18025018e03340058151135e05442f083a709aa49fc3968b4f11fa23ec00d8b9b0d6a43d448c8b270ba64dfc151906920c2229c82c83b516c20b7405e8ed682a349fc39686d91332323c5ca899f250e355435a90f517e61b2c2e983a9199249dc081851d02a20a6c14e84df045a1c64309969282a30a8c179870c803723ec47e92af0e4646d400d40c7804a033400580c702a21a6491b810302e20ab435b858308820fe43f6860b252e26243be82ed05e61e9414f8cd9033a23fc62b8c03054605f40e3460b82e248dc081860b19391fb691b810309aa1fb494b89891d0a0bcc3e988252d0a14246d2842917d648ec5f247ed89aa34dc26a923702064a5c74288250a1236942148c7f24763212220c4eb0d321adc8448171246e4c8c081845d08822e945a987ed16ca23fc7578b3f16560a8c0be8dbb0f7f43b46fb44418d321adc91b81712646040c3df84410fda24a458e96850fb2479c6d288af16b524a627586990d6e422499188af0b4215e4a5d48af870616160b481288883135491b81030b0a23fc5a1844105462cba3dfc4eb0d321adc844923702261ad4a7681712646013418d810316ae1fb45a286cd1de20bdc14f81a90356009c97e854103c60e8c37882250b7d0ab60a880c70f7e05c491b8103115e20e43df81711252555427586990d6e422491b812f020633545ff82a32d0a1c343e884a309be1f1c69f82ad24762542494c171246e040c47f8eaf107223fc27586990d6e422491b93230206117462989ad06221f4c74281411252297a4d6c2ed053e06ac5ff85a1054605f46dd90ec915f48dc08188ae91ff13ac34c86b7211253b4991831b246e3bc416e8cbb218a4a2c2cc90b6915f20e464c47bfa46e040c5a8817117421a6427586b721121efc5b1813105e21b1445791e509be2e1c91d88ff0fa21f1c1568951848a2ebc14e48ff974257845b148af9d0a1f4cb428b288f7f13ac34c86b7211223fc91b9323009a0c6c08182f716520a7cb4281ab03521f4c2d091531d0a48ec8678141170e029c59e415182a226bc0a885e109aa031c5cb8b4f0852142441787db2d0a2c9a0a8cb952512355462081508c170bcc4c44441a46e040c18a87d30fb23a148f381411b4a029c5c1923b1719031e73680c687f313547ac91e4818f0fe494484d50d361adc2c180c7242e34dc2f084d51aae10a4284882f0fb657f466740c78bc213545cb8b9b08521424411882510521f1c742885b2a8e2cec16f9217018e2d821fcce6d25122e546aa9769242e33220a8d76919910096066800b02d20fe445789ad088228144eb80250c160494081812f09aa1a1463187791d0a290c41285091876107c2428151029e0bcc06196551a85182e50281692e8e049463181031d0a1f4c41295992daa12140a882ed062a567ca918c8d05462fc2012c00b019a0fe44578169004a2d544a88b2c804b033400583f9115e275c4d68441140a13540b481250252045c30587bf13b605a44a88b1d2cfe436ca91887d004a2c924edcb452cfe436ca91887d004a2d32305cb57165e241430549d7915e26b450284d502d2275c4f789db14c6049463182f302063a144f549dbae8e049463181030efa3a143dd88252b32121424f815114820bb4950829b13fe19dcb2749d7915e05a44ed895113ad28160b48a04888326b40b4809d0bc246cc2204a058e4e4a34ac749ad915e05a44d68833140a47746ae4a05921a32644a88bfe935b22bc0b48b511652254615189051f1122be45789ad12a226be09789e4935b) (ReplayFast.packedGroup 6 0x30c8688cfe850b117448f4279882628ea0e6c43b2591031e12c91c6810b031c142800b00c231d44b78b7312e2343427f84f5072e340422b84db021a28bc2dc8ca902621b141fe830317b60a6c14f8245076e06ac24c834b23ca1de43be87c70f9e07343dd892122e20ac404285af03a61ebc3a382790d6e160c1d5859d10ea302c67c932f0c210eae67196b5093a58b213cc29b048a1b6433b868d0a3a11bc13c895b1e8a0eac38141cd89fe0edc24c8245195225c44b787c70f9e0ac41c881cd0bb61ad435b86f30de21bac265813504ba14ac2d0887521da0de467c83df0c230e4c67745db9f221bd437686f7126a16fa1fec00b1a021cb46ed89190d721ad46778bdb0392338a1cbc97112de255a167c3fd09310a1636c800b09f21734273872f25ca499c5a388f316f223c40e38b7109b604341428b590d8a479435a87790cee469481e8483093a1c245b582ed24661afa142c6cd05ba03dc37e8e0f0bb649d47c840c7818e0a140058d0b18ea25bc5b9897119520b9416795911a010b3e181829f0536254c09389591bb10abe181916f13310a1606382f70016493c5b940c7818e002c4758b59168e2ddc142959116e10a160058b7921f2002c5ac82af05da0a7c14d81a9035617fc19c851d2a8a3a3c35b852b05090abeafd91a50f8e002c4ef84f509c21b0409882cf0e121c2c1578245091216b414e87cf035202142ff81d316ea1eb49a889a1072d031e17b800b233a2d1c5bb8b7909c21af414f81a90c22241c5b88b75272a120c24e89df018e1c1c5b588190bfa18145b6962b16dd1846270800b11e223cc1d490f916da0ce44ef80a3020617fc5ba85c5085a52a4ae145ff8e6617fc35c44f38d0649ba063c6bd09c2002c44288871112463c49088071cae19dc3418b71001613848c786e105662dd42e28b6d22862dac4ef8e971d1e0c84271845d1d0a23c447984f90c2213cc4848901018d0ea687c845d09f20a6c14f82590f36018c1d449eb8d061c624f4cc770d06340a063c0c716dd24360518bd48d4b01241ef46958d2a3d7427685d9269a555c48686a493b7044412793ec93af08ec03b886e939b019c03b8d2f01e126d6a1b8015254613ac48591f4935f02f42748f2e931718144c549ad8e62110c7d944498e6211247d949aba13a4d9477a47b5a5de1ed4adf499f8baa0f7a3dcc3910f711c3e3878dde9333543c181945e85871b347738ebf0dea3bdc0f682c31d9126361168f9a930b0e6429e930e930310c44c64951aa725012494d19d1355243636b959a812713f404948fd81c240ba47dc54527e517a627685e891df07b4afa48b78c6e51f2457c1bb2db90c7620a903e84ef0c7413b42d78da60b5a431c281208120e601693aa8dab0ed49f342558daa09521a7c02f1ec500a6024802886330c641a747f3874e2eda1dfc4dd077d1fb629989cc8f7b57cc97e476baa72548239ec49f2075123617a848c8e4b13844c0472389f2246cad096c28e270324528470d87da4bca116c22d21191be614091f48dbb3a0c0014621928e26c2309c1132c8d18462708e85231e5d3cb73460f860641ca305c043024d18062f185d3888e11acb8e453d89f6587a296d1e72b5d11ae1ce87a90662111c08991588883311c3ec43f9872626d213bc52d0a7a11aa066c699246e13ac39686cd23161be2012c72713d21a8434786111a71006eaae94fe8017002c066801b004a1ccc13b920521cd0ace39992431ac61aca13bc733013a1ad4617867704ee0acc895812f134a1c649ed82890efe1dbc1fc92e508862fb44598d1a87f32fdc4598d22856709dc39986b50cee26946178719013a2c9c5bd88b30ed6463c9379249173109de4d28c2f013a1c6413b812f27b61dfc3b7883317f222cc69242778e661ae427c94c729da218c5cd4025803600941fc868f0d3219dc0668277025e0acc220912b0ba65da466b45d39cda326c87c84f9298e53b417b829f053630040d581a9048a0a8c1d483391a82040c26f87bc888353b427c94c71ade1a6433b8e6d04ee04bc6af8c9d09c21104adb8cd8888343e417b829f0536300c0d4824505460ce408187bc8567009400d90f909f2033413b845d056620e40818127226e0ce627184408567006c01294ed09f2531c1fc8d6f0d1e1a6433b8e6d019a09dc09784e30566327c19c82e519b60bbc6e98c051e7e0a8c7ee8e6b14c605f4a778229044203248169055201a146c2d685731eee183a19cce6d193e43e427c94c729da138c17b829f053630140d581a9048a0a8c1d48d4309be174c3de42b3a9da13e4a638d6f0d1e19dc87c8e6d04ee04bc271845d05660ce48eb936b0e790ace87c84f9298e53b473684e305ee0a7c0d581a907520acc2e9c103088352f4093914506150ea627c83a887f3006c35b802509c6422474790f906ea117427c8df683cb1adc84481e48567138436c814526d61e0c3e9887f0dba53fca2b968519090ab617b960103c909de15990f909f239b4271845d055a1a64347833929da13e4a638d6f174e2d5433b827705ca2d9c1788b2d1ba60a8c79f8f370a3a519213bc2f705362cb412282a304ee5a121d4c90f124e454a159d0f909f2138c22e82ad05660ce608194bd024e451489b830b86ee01e2159c69d0d1e19dca7684f9298e35bc27086d91cda138c9b591d70fa60acc937887d0f02))) (q (ReplayFast.packedGroup 6 0x185c63b8a0d18e2032445c4617825e002c344809d0c2e289a344c12f0016571c67b8cdf0c2f44f49d3461184de3b42305cfef04c2410a301c1e9048517fe07e941c81bb054404281e9001603742f2919502ce277c5a38b71021a090c0059233134a2dac43c8b6c8bcb07a4175824303d2269439980bd09223b9a06ec1c709c6117427c81e900160bac4948b770d7a03742fd81292a1e44dc87c837b00f103760058b7709c207a44ef80a101ba02f45b68ee710321ccc5ba40dd80162ddc271845d09f207a44d28e9716ea171c30b896d020604b43d480dd16d610cca7e45db98de0c8c6364491801612422e9c1e9001602f477284918142029c51441f39d5e3e3c4d786c90d9a1b9c12e899c82a30214005815103e6343223dc9270ba511262e58ef6877f3e3ca0e41f3825e002c63d83bf03e6071c972872f1a0e103451a84db028e1dfc3b78785019233fca0f843f19ea1dec67441f3877e002c63d812f03d2344c17584e103e6341c086868302921e0c43f96772a2634444d28cf483e7002c0f98d12877f002c0508a3483e713e409781e9001628d405087250efe1e0c3d8887f077e33d44d28d110b8e56cc4b681f304de1aec4d78ed0877f172c1df41518016054468643fda752058a0a8c00b11d62de2060c00b00c1021606080850016018463a8d0d02a234041fe8ca904f304bc13c43fd990205460a8923702061a64991800b1a1a04bc47f8ca92aaa4dcc35b94cd0ece156c3bc8245028a0a7426f857919de48ec2d041518016343463a812f1a1605441d4c5db1a010afe654955510ee53343b3887304d649ba0a8c00b18ea342c68684e112e225bc15f86b50cee49bc43e8781025e054215fc14d0e6a0afc172816920e10afe270812f0b2e19dc937887d0f02054690c814d02d1030604280c10db2173427384f9025e002c0a8872f25ca53b435c86b5298e071c33b868d0bfe0afc62d8a0d05ea53343b38779048a4f6c14e8c6f0af211242229166857f04bc00582bf142e09e404e42bf89ce002c2f2847b07fa0afc3bc877d1486200ca6691711cde329c651952d075255e4248447b825e002c222843b08f6180c90793a70ef253346504603994e385467b447b801632ac681847b19c917fe16e80f71c1e49d485b45e580161cc43d389ad057e0ea43bc8289299a328a248c12f0016337462a8ca087fb04bc0058cab18aa33c21d4c12f0016329462a8cea85630a245eb4279a99a231a0a8c12f001631ec39792e5038e1ad42068a351a0e19dc90787410ef21214240849d1486200c53f8ce9087e33fa060c085001601840a88c7b141a002c63c827909c204bc1588c77072e20646388c6f08760e64b1084e518da10cc0608c5b1e9621dc04c810326ae182c1f040c198da24bc49882f705360a7c5df824504b21fb403580c124021842158c00b18f226944838c6f18b6028c7a542798016283400590f90dee316c1588c6f04f20a242ff835918e10ac6005892f12620ea20a8c00b00c20ac41fe8a3300160544682810d0922343ca7684f9298e04bc90787790efe290c40194cd0ede39bc6568cfd05ee348440d829b053e143c28682590fda179467980a3085a21e4077874519cd179600583992c42480467393f107be127404c832110d9124600589a50e66469c6798a3310f2339a0a8c12f0016138c2488d0f14660544679828927b633f43bf95230ede339c4598bde82a3180c65682f50ece05541228cfd05360a7411c81508923002c39992e70bca28ca1fec12f001613841fe89a50e66469c35a86770bb649bc439887d299a1e040a28103024e0f044838ca687fb04bc24886890e0e138409783fd0bb6206438c4689825e1a24383c5db01391a2627c94c7025e002c1fe83970bb633dc21d962119c210cc34482e5194e53ec17a887704c61d9a344cce129da0bdc14d829f17b209640d5806b2402000c308d30b2cfd0ff60058d0313d20ff2248c00b0c2209e434484e100161bdc65583399032328a13cd0f909c61174a7684f9298e002c3838a29146209e451595232a020d64248869d0d1e43a42a0839f0672132c08b91528e0f43e4271845d09c253b427c94c7025e1c1c3dd95232a020d6424886770d3a1a3c93790e90a8221f41cf8781099605148a981032b0d1246271849128451eee270800b19f620646754707825e002c144839719e1184600586030c221a2637b8a168c23249c27186bd09c253b427c94c7025e002c37b8cab072e329459b95010c221e0c43f96e70dc2044c2e0802701664fc2308c4e3028a051c081809922d24fc434792008c0713e4a6394ed0751179600587a7088633cc1448cfc857f04bc9ed920f0e310ae615c82bf05350ac627c800b1a26138415886b90d6a156433b85e52d7a344493a8a351032180c67a82e5195e507c86391d7270e040c4a442b18016344c27084f90e66344451a88190c0633d41728caf0562341c22e8e972bf60a5467484330d1254046748d1117c21684308468999fe5b0ca5892c08c071384005897b12f2206467a82b11a0e0ea617b83a8856304bc00586890c06460c24282b08def5334afd4611886616244c645e5825e002c4d28c2f19ea33a451a828919fe460c22190e71a0d176e34183fdae8a483a1d5c4e5041a082c9f843978bca181459a8e6f0926201c444930c85631e1c674814f166a) (q (ReplayFast.packedGroup 6 0xdfc111907b203606cc0c2442583aa083c77382091fea00cc0fd903900fe07a42de82a90ef61fd473d8801152226f421280e5210a3c349ef888b844620b684a938f2035200673d8ff52aee06cc2ab8baf20351dee3bd82091fea07ec81c81e90966139ca03953b0442406c1148227212a101c78685ad0ae610dc8a681b521191fd628a812120b23d241e0826d2b06073c83d94270f5507562de888b11620d744008e7b03aa081c7fa9039212607a4154882c8df31eac88087f483ab40e484981e905523b9c10b807f005607543d587ad22121d6c36a886d20f63c347d5913309c6533c11382cd2a921be2400c35d2072424c0f485bd055222e4a0982071e1a3fd404181d50f5644043ff85150a2e501c1c08385044241ec846880120351ffe09090591e9209b43ff48b9a072424c0f48ee7042e01fc0ea87ab22121b5483d8fab2876439a458c88b2072424c0f485bd055222c477382072ce23fd473d882d805a20b43d591010fe62512458d039212607a404c807f042e075489187ad20f61d6c1da8c50911707642de488793922a240358ae2910b0ecc40c4235846a3c32436c07d01ca02a2212c425103303ac4e44801836a06123fac9150fe706f482c477387660ec43b94619843a3c32307c5952a5916f62de87f3159618642de8adb23c2183a30cc5bd0c321fce0b38fa28f0f58645704425885a10944e3461995962c342de861915b623a4307cb1105e2183a383c425148d18662289085149e1e1a2dec6190fe61fd42de86b90d6a1ec438390728ff75da458147f58c322b6c57a86b90b3e41645478ae905462ae43f3876716091fce30c8a770b7a29b45358a7d05e241cc35a86b90e0f1c1c120821b0442195c81c829d2126398c0f68ff48fdb29c4537832314e91eee57d832315dd1e06112901a8c3318647078e110f023ecc35a86b90d2e49cc9e285a08f63582456082f515c11e0630c8adb24722ae482c877d85462a3a38ec9c501922b5a344caa515ea273c05e80a51dcd186634487b10d12383c38e8ba1173e2e745c385350c322e44849953b10ea459a38eca6d14f229f45388a7b14d61af429a85c505e25314539909310e654ec8d2870b0bfa5dbc8b346898e3a1a24308877c8bcb179468546898e3a2c3c57a8acb0d122c323b3c323068241ea38ec7670e3a2b743c08acc8e3b1d9c38e8acf15be1e061778bb48e3b1d9c3c08ad50e3a2ed23b3c6f703d21d9cb04870720e51ec653c8a710f0229ea3c3ca4708a234c421090848def17dc37b90928f0317143bed0ff21251c7617682ef14361c74316822b276a32e23bdca39089e42123b9d0932b0641ea3b3ca6d15aa2b7c56e8ac1077e2b823a2c4dd2cd11d065b685c516ed1c8e17a82f319591c1e10d8229044e088481c90951e1a406ca42851a8def1bdc5538af70b962c4a37bc6bb0b9a172457c46bb8b8e2a6a344c3bf16211966112937c8c332e742e28b868c232c3cac48af48bcb459467745d38a5614dc2f944f3800a3eda236c3930c0a104c13c43bfa98a533443943a98e460a72161c4e50a261adcb8a829c857f002c5ba935116d909e627a87f5100a221451683ee849713dc3fa8787100a589a0f9c4e12e6d05460028f9c81bb3e741258f54812b26a48b34085810a037400581f319de029c0f48a2f017a02540b48ea71d660bac37887f30b921cb46844095810a07cc06e800b02a20254680800b18ea04340f480bd19de029c445814119c61de43bf88030ede1fec13c82e1057e581cb594279801628bc05384df00164a8ca1b83a9018633e468484150b3e03b403390d4812b09e406e81f3010a07a47578095057f07a405e800b19de029c63a82e11d723b44130826d04de3b3474e851d0ba5025606e808503e609e40f48eaf0d9a13fc09c951909d611740f480bd001633bc053896f05f226d4a1b809505861bbc1694279810a07a40f980bd01ba002c5178cef014e054468582eb0d7a172c77393cf1dc21cd443e865910023b74481842719f2441c67141f381ba002c0f98b7318ea054415f8d0104f2320465442bf81ba002c0428c75077e0afc0f48eaf124e04a434c923b2cfe0b8490543bf81ba05a40f9c2bf01ba054404281f3001631d4680810d03d228bc05081410efa45c42f2846d05c23b9c1df8f4888db002c26d86cd09e625bc92286770d2e1a34236849d19c618647ab45e583d23a22279cd090753002c51792a3286e030c45c8cf883e7037400582bf010a07a451780a10d321ad40058eaf09fe31d41d481f31d72184477243a9801625bc17086ef13690afe06e800b18ea054468584f316e604bc1d480dd001625bc49384f316e604bc68584e1010a07a41758c7512e2054474b89a30f0e221415f86131b260bb414f81ab035243a43de42bf80160afa279c15101ba002c6858c75010a1794680810d09e621f43c08871145d179606e800b124e02140f482eb145e028434485e51d4e13fc4d793712e951a26005892703d20bac63a8e9703363fd40be8bda8bcb037404281510e6a24942f287a90242064a2f2c00b19c6249c0f48e97033628bc0508d0b05d631d467c841b0bca05040818773024e49bc033887d0c2f1dc407945e58836002c3bf876f24c22f6a06ec151010a07a406e85e50e5e185c05e84911dce0b8492488b08c2f4b94206872f00162694222843b038e) (ReplayFast.packedGroup 6 0x424c0f8817f06ba073c1c088e520f505fe28088af211a11543188651212a1fd42b7854527f6294a058c34f1dce39ec849817f01623c3407289c9076a41ec1bf908d0c1a1a260e190588c1b03944de40b19cf61a2484680b103760752058c0f70a021c6c84a8689211a424c2a2817f06ba02c41a78ee70b9e20f43f086d520f615a4027860d0f6707a40cb460d82fe0d748498689211a151407b85010e3642542e7883b103a15bc31985a50eba11441f5860c8ebb0904266417f869e3b9c84980f70a0205fc22a46899cf60d3c773909301ee198c111868920360dfc83d83b5151219260db905881630d3c7738e7b212603dc058817f0d1102c61a78ee721260d74058875d20f5109632487b2869f424c07b8501017a07e410390391fea0d3ca09803d017259c40468425210a213c483908d036a1e041744907a10a03dc72c837d20f610141d78af1083e2722427c9bd08562a22212c909120d0d3e05e82071fea07e481c81e90a0239ec1a790850c4e24543c7911d084a02f40f482071fea24543c7911d226a07e481c871b212a00240ea42e98a92421478690950c6e0fb485d884f107e1fd42b782e90b1d1c363868f0c923f1d3c0374909915e1fd48464907807a54ac81c81ed0a9e16a4457908d120e0d741c0907b1162061484a8799103e173a483c8af211a00f4a95903908aa194484a856f1b0a01e4786805d229a406a457c663070a11523f9c03d291d16f62de877b88563462313cff50fe639ea2e7c63328b51096a308f0c869f3fd473d834f20f61fcc024854f1cf600b448a87970f321d443a3881f0b9e10942ad908d06ca18e4457858f203615bc48144259cf64cb41ae807100aa015c21245cf885610d4a95877b0b9d0d3e7fa854f1cf60d841d7834f0c4e457c0d9884920365c24481c22521292406054842b015d11367fa8ee71cf600ac2b0835d000e1134075908507f60dfc2a4908c800f3fd473d81e903d6080c81c90950b6e0874a4480071e1a18c484695770a9215bcb6f93e90b1d113677385f91fea00ac05487590eaa44043a7911d107242342268f0d04464e8480d444d8cae522481c8ff51dce5b7c28d81b30f024252058cff503e239ec015835d01ee1404058908506fe4234abb88390f2e1d6c4368f0d0e36425431993fc81633fd40f8854f1cf600ac07583b3089a02c484a87592202196485548f38ac60824a5648e58daa457c424854d01ee140444588fb00fa425438d8f0c846b08d40f481ef295e40e4846821d1e1a01f446342358daa457c424854d11165c2403f807d212a08d481c48c781ce0d8a45cc8b9036a075245cc5ad22c20612458c71b044a3c3480d81b52e461e3c0c2488b806a442c1954551841217e473d832106ba42141c7882d0cae2ea42a895350d36425a1fdc5f901ee14041fd908d10721e3c3cb911d0eb621b4786871b043a4254a2e903887f719742fc80f70a02155ca44903907f602a43ac91010fe650fa1fdc0e508a23c341fd888a905b03ac1d894408ebb3fd473d8035076a1b540f886270fd206cc3ae901b10da20661118f0c90030d7c19547b38aea4a4a3bdc5a9207116f62de8429147d0d8e1af83628def08ac786444d81624434b8443638762151ca20417f8c6239ec07b85010dee42143318651212a05fc1f5844c82ff1694846856f1cf60d8c83d91231fea55dc0f8891502fe1e3a1b1c56f0a8a0d8c3d996b88def03ac1d98a37076603ac318802b06ca0d84846907b0c96448c84a8ff50b4a07c42a78d6a8bf301fc03e85f88d13140422a908501d60ecc2deca49085e28da1e9c3b30762424cbc8907a848f195c84640f781ee1bdc34480bd1dce0f4c2de90af0896138c842877b2126191432b858d212a423483d83b1006a091a3bdc0bd1dce073c4e48a9f01ce07bc2fcd6eb1e1916f61e986f7017a3b9c34480f70b7a198c32e908d21261dcc0f785f920711dce44b80608bf3086480d8fa302420f0482c92ef037241ec1da8a888b7b02f477390e7210a4bbc3b9907b13922b8c073835f1e1a423411194af26fa2a221e9c6f7017a3b9c34480f70b7a39ec1e99233215e112c25b9085110a03ac84986450cae4254bb7838f139615841f685f91e1a089cb6443d39cf61bdc05e8ee70d1203dc1e990930cba439c842877310310f4e73d86f7017a3b9c07b8885210a198c44383b520f6440c7fa81f107a51bde12080f6839f0ecc1da9085070241ea07bc1cf161a2bd44e78689085a421422a8a8f01ee0e041c2907b211a1bdc10487f51fe91bde5868a8f15ea424c30883b50c661bec34d8ee7212a554c112942d1fe903de5478af5161a10b48428e7b01ee083c1048ee71fea03940d984259e1a0756111901a81ef39ec5478af50b7a424c30880f709d607542128ee7040e1fcc7fa4425a12602641da91c5042d07560fa81f92aee3b9c1bf88e4839f16f40e786f7017a1b6427386cd0dfa3b9c2e686ff0abe522481c81eb1fea4f34a568126839f16f40ea81fb039e0bdca0341cf8ef639ec21281d5041e3b9c1048ff503f640e403f81e90b7a0aa42888381070a073c83d908d0f561554880943d0feb06fc82c477b83aa08247fa820f1dce07ec81c85bd0ef6501c114822110591dee21281d5041e3b9c1048ff5006607ec81c807f03d216f41548511039e1eac3d691010eb620e4436908d1e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c84a83a71c1e38441118baf1e1a0d7410c903903d6020c77383d507b6421483d83ed0076155419587df0ebe034473d82e9ae421262068c05501d20342123cff502da001c1d38543211a15242129039048e406c0da82e91dce141c9e8943c85d30e9c1ea83db07a64212123c16d0aa239ec84a85ad07f6001c1d3824707aa088c01e82e9016d154600383a710721e5c3ad915f0a0e38e483d83db1dcd150e7fa83fb084a40e4266854326f9091e77385f9048d150e0b685570cae425400383a704462ebc786835d0a361eac3d691090eb6141c77383db20f600ec2aa832a884b3fd421283fb82da425400383a703d2083c0fd8ee7207217e42d68247aab6141a0b6d095212605b412383fb207207bc0f68ee71fea116677686b887f707a484983fb295e52b410c908d0a86406c10e8f0d00b2073c319912c87f7424c7fa81f121de3b9a123c16d03d242548498007074e39ec1fd8247207207bc7738eed211a151488186890161091e73d90930b4a001c1d382192036116484685450c6606ec05885511dce00ac10e8f0d01ca01f412344598432406c00383a71dda3b9c015821d1e1a039403e80ab0eb244a4324945887f739ec7fa83fb08b2406a2a8c3d1043a1c348424459a12a06cc849816d03da40e40f88ee7005a153c0f4821d1e1a51dc045905904da4c1c7a443fba12605b47fa81ed043240e2058ce7b016241ea0b6d0952126001c1d383fb211a23ec422911d08b205b473d85512036173c81c851b28ba3c3403f8ee7040e29622e7c1f5039e13322a8c2192072146c40c416d88b2425400383a711f621243ad88472212211489a8e3920f615440b6901a8aa3001c1d38219220640e41038ee700fe00ac0574459a12a001c1d388fb108a447489a8ff508b240e428d8f0d0446406c0da80088a0f00cc8a74459800e0e9c47d884722023fd441c8e7b108a44d410c901b036a294ca2c8ee71e1a07e452c43fba126425400383a707f63bb42ae8ee708b239ecb718ee3207201fca2e87ad0eb602bc01880351e9241ecb93943309d248a222cceed1dce001c1d3802b0aa208640fa901b0c9213321fdd093212a001c1d38ff507f639ec22c8ee70066141c2a8d5cf2071149e45680ae8a0f3fd4003909521260fec73d84591dce00cc1d38219043a3c3403e80af0eb244049be8a5288b33fd42a785a5074e116481c8507203615cc2938f0d26fa4532293c54f00b636143f9835d0706421483d970900761f8c1954507844605fc78690850a363474b84445983f21096266821926f90fee7fa854f212a109481c83fb089b088c78686f90a3510962a7821907f7406c0d98eb087a7452483d4247a8b255f4055420380b601e20c4c385084905fe02e87f281ef00ac03e96df2aca02aa058d6f71c7258dc2e740078162001c47980b1046a3b9c2fc8ff502fe42140c483d3048e423407b81eb2072087478680e7118e41ec2b08203212a43c41f689ca81ef0f4c0bf908501ee2a7c21589be848f05fc842818906ba3fd40588007046a3b9c2fc86570aae3964a44907b207207ac12343d382fe42140c4835d1fea02c400382351dce00cc2fc80f703d207ec48090390eb21d54880881d048e41ec72c908d0a9250f40da901b044a42541b1c8b71031091e2aa83b1111506260588007046a3b9c07b979107a641ec571842f06be091c57b417f9fea02c400382351dce03dc280840d0cba1154228837b02fe17dc0c489d1139226fc0f59039043a52242af8507013a4cc4414885b29e617f48f94189816219747fa817f0bee001c07b850108aa0e0483d82351dce06240f580a5207252242af8507212e1c647d18467065b04847a4418982fe001c07b85010162197422a838120f60dec457908d08a2103411a8ee70bf217045538a9f031217f431e95c510bd06262fb90950312102cb7a84b3098a1f142fa4189843a22e481c417f800e03dc28080b10cba11541c0907b062e22bc846854908a20fac1ae840d046a3b9c019816b0bf207a40fd9039116242542b785ad11723c3428d87ab0f5e44048848835104206241968ea30cfa4cc436186ab10ba208c1338458800f02c473d8007041208d47738363210a05fc2a8910320f50d8e05880070ac6082432e95350bea16cc1b18fab17764ac21b1c0b10cba001c2b1820901ee1404a9a8527266e0d3e36c92931752065c881835d04be1a6c025907b212e00e47a440079cf602c407b8ff507f6421430c8ee70bf2001c84686bb06ba113483d85551059001e73d83fb210a186477380eb016217e47fa836506c60d3c83d8561000d1aee32b85bc8c3308d405843fb9cf63fd401680b1046a3b9c30c835d089a41ec2aa83fb03d6001c81c855f0aae087484b95771e1a5b7c3a687911e22416230cc0b10cba03dc2808454869f00b4a398838846b083c05e417fa24641ec1d8836115c502c6849834f1dce02c484283b30d76186407b89c9086208d40bf4619869e424c77380b1210a0ecc7fa81f1153e085c4e480e70c311aee849834f1dce02c484288851cf505fe83d8fab0fce44ca058c34f1dce424c07b8501016222bc846854502fe3fd4020943b20f60ed4544871b06ba1b54472915f03d207bc42094ad2072159c10c86fb20362be42b886bb0b151c6e03c805d0c1b406c0e7c1b920b105fe07b8501016222bc846834f1dce) (q (ReplayFast.packedGroup 6 0x81c9ce445586ba11522a8cea701ca3bea283c9d1001628c209ec0412a4d02c69299380814f12dc09e409b8aa2141c0588ee72036424c0038553014e07a40fa809b207216a473d800700162f745ed89f101464d2c21a8bd5105e421472e852701e24c5c84645518a0e02c42a840a7899a440c05080a713f627cc2e383c9245e27f204dc0070016090c4f881e903ea026c07290391e1a0b2411590948aa7406c28380b11dce424c7fa81f1099a085c529878f226a08742a980591e19154e10f9453212915467738007001627c4050875c8a0f02c480d937d21263b9c3248e7b000e002c82c8507037207a40fa908d20725b8c03f825f29021eac3e182a48a9f089c7864543915e149e0208189070a114c03c82032a49141ea5694af084b159c35943fb87921bfa1e9cec11da206dc71443cb896a1d0a1e4c4b5263d05ae25b9362816302c40b581f904850d965ee800b15210ad6684800b161905ae05890932072406c0038099048607a41038ff526fa002c5ee8bdb13e2135421a973318325c8c01b878f128902c60b5901b043e4254849808b03f202f49ce80b7074e3fd4024803d0a9e41ec73d81b30162423433183cb210905ae1b0901b040e440c83d8eed211a424c05e939d074e05ac15a86671cf6111cb85436382d205421b0c241000e424c81c8ff5001607b4030434f82d249a2197c4532a4a1152196c03d2a290cae1379082862f10cc68b41eb83d6365480641eb83d606cc9a48fdc83d739240d88e6683af075c0f5905103623fb2163c2c720ee0d9473842c786be0d8473a4247848e3f541318f28848f09841368f3083d707ac0eb41ff83fe3fb472481c31fb907fe0ff81bd037e39d20ffd0510382399a0f5c1b9036a3f720f3cfe920de07c476c41d7a02e3efc0df900c83a341fc7f581f11db906ee27f8498833f011c02783e682df059c387416d9c1a38142338d8a820f447400440f986ba113a07bc35d068902ae2b987a328cd01c60c29078800f03dc08386450b6203e447982090ac639ec2f9816d211a001c0dd8780800f03dc083864501f208242b185b10be605b484688f31cf6001c1d383a51dce17e401582252036015c0b783cf210a03ac1b280ab2aca01c20b7c007074e03dc08380f9041223cc73d86450ac616c42f9816d211a08940b7901a82db15d41a740f981ee19647fa810701ee001c1d380f91cf605b481c819f1dce00cc0f585070eb2440485581850a9241ec84683830c85067e112901b1fea083c1158f0d292e42342b883d32dae345207ccff501ee041c00383a701f2406c0e8908502da40e40eb8ee703d6141c3ac9129033d075e02b802d074e0f6c83d855506c20cac3f4875300e203a437b41d19fea041c00383a7079e0f5483d8ee70aaa05b481c81eb0a0e4f44a1f410781ee041c84681d1000e03dc8498107211a05ac7738225203615c4112901b04563c3410f90390b5207bc8a6416b82d60746112860c82d705ac7fa821f207216a41d381d11cf6089480d8571040e440c83d94b5212e089480d821f207229641148f0d010634543ce8d330fc2075c87d82a92336218c7a441d1844a406c0e883c9210907461d383d102df0ad483d416b844a406c0da8225203615c410f903903da16a48a686f6820f424c07b80070c9615d407c901b020e3b9c0b7929302d603dc10f903903de01fc00383a70056149a0b7c00701ee03e480d81071dce424c1d38ff503e205b4af1903882db087c07b416b9cf606241c183e2820f424c77686591dda3fd410f903903da15d4325822b1e1a5c8c3c78915030a39ec83d83832b2d03e611280f7800e0e9c84a816d01ee23cc73d80f9211a041c80d81bb02d63b9c2fc802b056a519c83d879d079e1d5c84280eb015505ae2b78e7b074e0f541ed908520f65bdc31b85470b2238e2083c0f9211a05b407b88f31cf6082400383a7074a440c773907b2dee17e42a3944101ca206207cc16d01ee23cc73d85630412425400383a71dda3b9c0cb91030bf200ac025907b1e92041c81c85ad02d6406c02b80f90f3a1924a3340f982de0c5c69987e10e76075c87d80f90552425c731904882d703dc0b6856311e639ec7768ee7005617e432b8007074e088c5d78f0d06ba015416380ab123e1d62083c0f702da08242b18197001e2ea432b800703fe079c276923c81ef05b484a80071fea091c0e8908d06c6406c07b8f0d043a40e40f58ee707aa0f6c1e9908520f6457c31b835f1082154a07bcff503a242341b1901b036a15240b5816d212a001c1d3805928b21e743ab87e107a63b9c2fc803301ee02aca3b80e7210a3e8c1e7907b062e0cbc39d810706590f4e2a483a707aa0f6c842907b007620021b1d09503a242347fa8549048e05b400383a7043240e40f58ee707aa0f6c842907b00760d7c19587df103a0d8a07bd08d000e0e9c73d957701ca03dc1b296f7079e42120e8c2471fea0fec0b69095000e0e9c32b855707a6406c0e8903903d63b9c1ea83db210a41ec1e58e7b2e424b1c9be8a591e1a0fb454543cb8aaa00ec0d9805706c25b64a2941d1800e05b47fa83fb048e0f4c80d8657212a0e9c2db821d23e23c340e88ee70bf200cc16380ab0eb244a49be9458858f383c70880e501ce39ec842838524ea10da0e8c00709da05b47078e110796074416386cd10960b2c14c43d38aae) (ReplayFast.packedGroup 6 0xbb41738cf3014605243bc8f6501ae33f2173ca331a26568467e8f6524490b6e1e084db05ce0b6c16c89d887831cbc2378d0485cf1ca4173872f1a2632b46798a3316ee04c40518f6685cf1cbc13ec27d05cd0b0e27c94bd07820ddc87b42bfa42e23ac36c82e7057e1ca413e82c300162b4453e957315f50b0e5708a35131e33d213ec46f09ca09f4287881c84fb0144092827d05160b0a15fc2bf08df138cb9a42bfa42e0afa1dfc6bd2b0211ba15fc6d905ce2064287850d02ce207441682ed057e1ffc19c8ac50e762b0215fc2ed02ce0afc24683be906b09143c5448daed20c44913848c877f1f741df8ad4857f18c40058835057e1e2c1229464906b277c1df8a28905b1b64173829b048a09fc35b8583105a1ffc19c8ac5158229ac2e2842d05e6083484c43398016138419c482d8c621e2c3fa82bf14e210b444c481d89f2531c028881d28ca09fc35b9433042a12fc1cc8499226e49cc1be835a842b0f7c10a83e0903b53b414d829f049e09fc128805d0d6e06aca19920107c64c2ca48481980a213e4092803f04fa0a2c14e86b72a2a5c54b9284b10a25204e5b8800b14e920060058a6a8fff285c00589c28feb277c00589ba8fd32dac0058a6e8fc7289c00589c68f8718b4ab1840288df59a426c871880a31b0c02887c308de1d163978ade88df01443e1872915c21d1436c82e5155e29b44e2873315ba13e4094850d08de2b6409381170fc30ae4309845d1192232c17b829b053e0b0412c81a909960a140138ad50742291456b446f89b21a0c72b887310fa290c40188171cde2b5c093810308de389c190956d15a51f7e0978b588f8b2c7ca368bc48e47344c3918b768f871d143d1c5010f031ca40424755a7b633ca3a9d217142d1d16093827d28ca529237cc6bd025e028caee8f4b00c20b6465546bbab0a4a8c2fe92da891b29c4a628a6a847355fc96a40518df21b6402882eb05ca123427c94ed298e04a409382b90a1e0bdc14d829f04ae09640d582852402046ca0e8fda80a3123439486f90e6608e490b800b13aa238c47084e50db20b9c568805114fa1ec409995a329b23dec58180c3024e10ec1cc8b3721a20454088949126ad014636c82e70016238c470805084731cccb6d86f90e661ca424687450d7a1aec00594ed024e04a408a811104fa143c14e829b05da08dc11c8f190622254430287d114e653345634745a3461b6417391bd29da0146181866b053e0a6c05a818b035609f413f80510d6e0cd4acb46bb80161d4a00dd18f00361aea246c7290df2002c3a287550d86123457d89d50b8a10b4093828b04fa0a6c35b82ed0b065434188448d80161e044dd89c90e86463c90b848d13851e06005878114e2049cbb4827d05360bdc56247818b8a1d0c216887b10b619042c186b70516049a3aac7450e52002c3998753962a1b0c53c800b242e5da456647458e521be436c82e50ea64674355c00b0e8a1aac2e286bb10fa21ec43f881710b61f6c3ae8a7d14d226ec53a8535085a1a0c53986412a5a160c8c88a6e8d77002c3a194ff157e1a0c58546ab80162bec5388ab30e320bcc26c86bb0d551d1600587550e8a1f4c3c08a690f2f5a1453247818e8a1d7e3e9875d86221d5e00582f3157e5a1454a47458016463c00d8743085a275200dc5c5231e006c3a2475580162bec5388ab313920bcc5dc8af105ee548c5448887054639a23a9c6f90db20b94005873315762bdc28387470e9b467453c47478e52002c58a84f905e60bdc54882a31f1637c420a842709322bfc1a88aea8e8b1fdc8c792a68e8717143a2471b8b8a1c6a39dc3110b8a1f4c38dd18f0e891be639786f88e1b108496046f980161ca458b86f90e1a1c3e8ce8a7a8e1b002c3948b170df2485c0058abd00161ca458b82f30e662c4c37c89d317722c0409482f715260a6c15c850f05460b0482d8df1085a56a457c46f980162b3c361976914f51bde21096f28d87059c09446bb8206049a355c6bd1e751a26409952c8cfb46e4ac0466789ba1c6232cd19d05c919261788a6525462a0a321cad7138a105456a4627800a390a30cc4070966144a306c60d1e01092602a82488c1b039475d41d581363a640758f12813703a40728ef2800f090c30690950136001c10e90391cf6083c1048ee71fea4e3c0ea460d8456001a11ac4291451001e73d809b000e3c3411a800b048627c41048626846b026c07480e5210a3b9c1ea82348bf310542158cf88aa3154446b45f5801627c22e7c26d209d16a6a8891c88aa3002c4b74543801633e222cc383008616849809272889b3a7476d84671dc907b6bc58ea6813707b410c809a83e307c477341ed83da116481c90930136240c31885a90c6618d484690850af2088c77692931e1a3b9c1ae837f010607bc83d81d322721b520f6d03921263fd40f68459000e002c04d8061042e240c0f686330c6a4234842817f089a39ea22cc09b044a026c1118f0d212a154481c80070016424c2e784591dce07bca3087af14621d1c05180e501ce23ec73d90850a8642322e7d039000e002c849824100c207bc22c8ee68aa340e47fa80070016424c0f680610136088c1208f0d17ba4164a3081bd0f563e8c73d91010ffd065e2ae81970096049a0fec5511c7902de0068017016d022e04581fd2739169681a942b1db9164636393ea8aa7))) (q (ReplayFast.packedGroup 6 0x225a10ac3ff0ff61f84617881d02920144873821505ca1fb417982f721352076213841515c91fb65378a6910261fb42138683213a4dfc853421587fe014433e90e7185e052416c881905e6085420a80c92136089c78a481994de1fb440c467d8d7a2074179867d112d2076539889114cd1fee1ff814900a22c5c3fd844321ce144425994e315da573440cc42710170d0484e47fb960210543f08a7b05e64b048ba47e180a242f422587d48faf19dca9642b38d420aca39dc2f10e75112632e83bd814a1122056c6bd09ba271405e8061014a172c6bd83bd1dea59a42218873015a2b5a3d3c6bd0d8a2b3a1ffc7a70292014456a8afb24ce29c41ff976915890ffe0a492e515aa2724028926707fe29c4179840d06221f449608af1135a1e021ffd233087e0ffa3d3c05102921e9c38c84e302961f9c873845d09f22b5457d82e502ce29c435c82f3278a1e4c17b88871cfd1e9e3d3846500a2302417247a782921e9c56a8afb242e2b143ea976914e11f56028816f28365be436147a78292014490b8ad515f62b14bb48a710f4742f4a0d86c305160e143594797869a4e14aaf88070926222496a479382424b2a3a6d52d15a50f0600583c114f11c76005874d0e1d14561d58a7887ff002c5388af717722bc216fcadd07fe2b5a0a4d5ff0292002c02887a709ca377c863851505be1f8c3fa812f0d6a1c7433b82e5141a071c9d3809c85bf14540a4800b00a2507c3d390c705be329466f81310f1a071c67b800b0d6a48e433b93a718e10b7e02890c709ca1e9c288840d0292145400585010f26571c030878d05be02123c9c05109ca377c0a4800b0a2a431c3d387e916b21e340e38813093a002c35a92390cee40f45a3478d85ca1c7635a827f012a0a720a4c14900a21f920a4c14909ca0144288840d283e1e9c8638793138a2b4c56b871d15c21a241a683f510161e344c1878115811e4e028941f0f4e14543c985071396275489289c28f270144a0f81490a2a085402890c709ca1e9ca0f8511081a052428a87930f621b923c9c7b115d62bfc3c3c0c925821da49c58a908e1b1ec413e82150dcb1c348ba451580a21e9c863878082930144a0f801509ca1e9c28a8ddf218e29b445d81492cb213940288ddf218e14543d3941f14da05243c98a6b1176005453d82e52e6a204c9bd86e509b219dc59c414994f205243c0c2f70ebb025414f475782662b023a6cb0117721d123a3cb01001633f23a2cd0f00162c4a387cb77001629ea37cc50101090b8e17882e28d131e1c56e466789b2199a1ffc3930c0a38da0e2c05f21f10146399805082031a0c3448e5681af0444080405181ae1be400580510e5e2c4a028c1c50db21be400580d708de0b943a680d70df2002c0e2846f15761b6417284e300a2451415c800b11b6236427c85070e8e2bdc1ff967e838b23ac06b86f900162c1c53c81c515ee1c3c4e880d70df2002c3a3921715751c3e06b86f90e5209f60058acd14f25da458a41c581ae1be40058729162a29e417984d90db209f490b8abb0d06395c43f81c5152109f613e82e48df3035c37c87330e5e343a37cc8eb01ae1404394870f0df20212387c73315b91be639980d70e521b645188b751a221be4678921704f9188e58b848daed22b3a06bc72f01ad05260b3814885d710848a8421580161fec56341c5854648aa06bc0d705ca085402881c50e520bac311848d233a1fd2311c00b0e1d12368ce800b14d229c400d87d30f2d0f0600583c1233a29f21e0d19d0757002c538853514e50bae00582eb1382274c4ea89c905e61d0c43f87db24be26f2175c00b05d62af458b8af905e610b417b8a9307530a8c7c542eb8eba1f4c8c787d1234a290c03382e700160a1400d8ab315f61af417982eb1b26048425296e713d6395a00dc42d00350bae69082f72a46567a142c00b15e22c0c216801b05e646da0e2c72901ae0b9410a800b09f20ea40b381c514f622f453e88bb14d20ae417b8a6505360a7cb4282590fa60a148c7881309b20b6e3418e56838b035c10a800b00a2019c0e289d3162e0b9c179971b06222c042fe87d72c5622a43b78aed0186188a0e2c0d705ca085400581c51382275417982b905ee26f414d971b05460b043028df12b52272a0e2c0510752048406b82e505d6085403383ab05ce002c16d8b0305e60c443e887d30faa0bdc52191a5231e1e94545829f1b260a8c0ce84a51e7207141398e5685cf108417343a981ae0b94028891b2b4213e4092803f2dc20ea4b61966c85cf032407887690ede1c343eb875685b7002c55a8bb9157d08563978214857f534c24c421581ae0b940288501057e08543948085138a2b8456a85c50e8610b443d885b11920bdc542829b04ae18f432085fd0f0e16245698077087e1daa10ac0d7057e0b948ce8214857f14043c08ade842b139406b82e505d6014403384f90f462abc4e28a6d0e522b8435e82bf0a1e08548a287e0842b2b6426c86831cae21cc52188031cde2b5c1cc96212d16085215fcae1138a1394ad0891b0a261e1c56b871d15a61034b65834d1b461fac241836f0b122a120a4c00b14fa29ac8928a7281af1ca447580d700160afc3978b1714f65da490b8ace81af0afc3a282db233a0afc3a282db02ce0f0426d872900a21cbca0d960b1a2632b44bb897514662294081803f0262) (q (ReplayFast.packedGroup 6 0x13540a2918913c9065e27f8501298e53b4442869b0d6e19ac08a80c5032e0a5a442c7350ebb0c0c3ae486d89fe531c21e484f89aa10c44c3884c90973f4c7c3484990e20182423c431083e328443a8ca4908342e412e483d88ba4d6a416c99b0e852076086928e8a471b1426a85229033181420e80ba8f7f156c3df481584a20a6a23ed10308f9091633b8244902710aca104245848a0a4a10ac4e10429104e2098b40901f135c956480b882a02b2235c49d2af50c7e18f846a845b006c116460192fe18023fdc01b2a091fb600d94fa849303a41244197a95e065a3f0c17b01091f5e015886c8fab002cb0447d388f23aba29fc17b23850a4e0bd8292852f05ec14b429182f60a42147c17b051d0b860bd82e085cb05ec17242778a7e09da364c6c926f11eee0bd91208f4705ec52a478d82f654423b4c4d126791d7e20a90d48e9b0c6c88c4749ac02256a38ecc2f21b51c36a76866a8dcb097c6ec46ab82f62cc2235c92708d51806493860080d305ec034468b8e5a43d233fc01b20d919f61db894a866f134419b467984be41c232cc4e12b71170e070801526a5169e36b8c2a89475094a6488f687fb030c26a80a1086a44ea1d6c4cf141d05ee0bd927f0b8605ea1b6c2f3094505861fe8160863329f40058b7884ff09fc657417ba42e05ea13fc00b15a105ee0bd827e810304c426984f11cda279422b849b21625a4420783c11046209441386770cf219fc08184670b06167c10a8e85231e2484093968b028e59a42d38067013202041d6893d19ba257c18c836c851721cca3c887c84ff09fc00d81690515183e5b9800b14ed173625b921c8b930bcc252c31109471f443458a43234a129425194ca85cf344c0058b1684ff006c173873504fd145668287cd19f909fe35a827f23250a2e173801b024a0a2c39a86b4890f03844e54449962a002c688440fadca56621ffc4cf19610b9e173801b060a05a4a51435b893651d2173c4fd060e3e84990827f298e1adc47481a903560b9c1ad96c32296130c795931a85af05e40bb82d712810f0635b86772d210efe23091cc877b133c2e3963f21610eae269916285cf0c14b00859d272e26cc348930285bf4aa4a5b42db800a3eea00dd5ff00350ace08a892a842b1b0410a4237902a12a4625421582621f3a0a4c289168d014606180ee8037006c280808500a21ad413f8101a8ca0a6a00dc2150036071c585805124ce29f40808b1515c2275497286d907fe052435c86b52472160c33b86f505660b7411b8aef057601ac54a4237957e1ae427c843f06f24f145818a95076e3c9406482a3053608dc6c142b393aa103427c80bd0b9a02942e48d7727064f145774215842a040400d919525ca1b641ff814900a2071c3ee8ad9140e0b6c16e8ac1299a1ad4159880f0cee1d3216dcad909ae2b744e280bd0b9a02942e482df1dee10fcac193ad15a50b66bb487fe842b040400d83ff042a092c028926725ca13e435a82b30cee1a6416c82db2ed20c443f488130c1e1f4a16dcac3159254b4aca831085b30bb435f42b3a5ca014427c86b90d6a0dfc1c293c50dea049c89082859c3238941da8d7c84970b741214215940e006a056c0c925821da405641018036014460340ad814a03ba00dc3ff00a202b400d89d3138a275428386bd0e8614d443989cb234a23ac3fa82f30e1617f4bb787810f19006e05683ff02920144080821515c22c5c58a824b14fa0a1415982d900361d7a159cae115a21ec49ec4285962e02f42fb83bd1555092e58b8b150b8a052402890bd1bbe10fc2718aef16161ed4191909f041a17da10ac101015a0ffc028824b042a0acc1428adc85670a1415982e50d721ad43c085592d7d0ace90b827c850b10b43a185c510f6216c142421580a20852142d1d30c81092e56f821514f65da4b8d8acf0bfa5dbc3c0421581c205ba080c0ad029204045708b17162a2c0c10a8a7d0dca582490b86ab00ce0b9a10ac14900a20852080c0ad07fe0144080824b050a2b743448ad714da1d0c8938872850b092c02883ff015a040426e814905b6103428a82f30cfa0acc14292c110e6265a16dc3ff015a0144080824b0292439c33e82b305ca0f0416d8285850a2bfa16dc2f309ba105429a92c115762c1c43982da85670b6413e870d0755092e02880ad0292085685e844f0cb201443d1410195be2c4c580871d0c0a05bc06191d30e9102b61ff8051015a274c4ea821513964ba42218c2f02ce439c3f187f5013a04044e092170ffe533440787d70d6908560a48051042a112c3f1824b013a0acc482424b8d721ad42c186771d5508568738c2f013a1f8c207824a815b0ffc0a48051042a2b840568443185e439c5698ad9084e092e191880a815b2b7c26e814900a22b5c20a8393015a092c2258ad30faa29b49c28d3b1009092e56b8adf0d7a014487385171c3e1f74125813315820b64604421587fe052402882150886439c1df8b0b185e2bbc3dd8427213a3eac8d592ef2002428474581c115290efe10a83ff0ff61124028844321ce0524617848705e60efc1208896877f172c8dc83be890f01448738149103111260288990842b0ffc3fd8215160610543f08a7d090e2b44482814900a20acc16c8b0b185e02f455587bb014a11244d5421587fe1fec0a48051042a09043f6410189ba04023f6c0bd0892) (ReplayFast.packedGroup 6 0x28ac506810d0b724a8c03080c3216221743e688250cee28c4742872d0282491424840ed863e30e4040c31b052a018c27f84d5001614540408caf12f6344c63d81392c1a341c05d8cf5067a33fc20f90f70a120d2c41188252546200c8c780c312160fc48fc84a71f4d02ee26a84aa8103145418d829509aa002c13b8081254650dc06183f9121602ec67e841f0a12208c412882f10063a1472e819b0b3e1ea40768cf2833750dc0058cfd2546030c26a8ce7287212a4adc88ba817709dc04092a307f2242c06194370c62135400585a9072a0d742cf87a90a5a33ac4af8963083e02ec28486090c0e20948c796692c9219dc340867b11aa0c94292854b107607a42c58dc703363d0a296d06b0a5a25521cac4d5001622142848823104a200c742918f2cd2592433b867b23fe47e4190895519d6257c4b1839519b916a613b92a31216030ca1b84d5001631c420f85091046209441788031d0a39742d4859f0f5231bc076c0a301da019c3b445a9a86e002c63892a3018631b4a1c84a90cb222ea1fcc00b07f231e4682810d21622094742887111750fe695180c3286e0bf426a800b0b5233dc2f0841f20d6028c4118825105e200c74287f71cba0fe48988ce100ce167c3af45a9a16220948c7960d2546030ca1b82fd0c6213fc26a800b053e2efc117871d18e2107c8588825231e5b0c636823d00d64c9c44988532cd1020613b806309fe002c1728cad18b65834653845d0b5241ac2d58ca3010232822d4c063001658346538825231e592433b8953103914b6190882523fe463cb964395a8720e5425486588a4731c4b068cfc8a2b0c6c005831f141a28ccb06847f9276027218fc0630ffd020694e808086370c6c14a8e6d09aa002c18f8253254609dca1b96e901860454093806700ee0d6c442933918750c7e031800b128622446508bc5109e22ea18dc00b00c6468c50b429589aa002c14a831b063e4a8ca1b80c3002a11fc6888d1318f633fc9a5960d104620944c78d071006463c67a890b0f5247e467486772b6a5d3223fd4372546030c49d800b0782002c9a584350a2a208cb7986bd18e2234c67b43c19a0631dcb068d0e863f140439a800b00c6135465782e5195a32ac62d86bd2c1a4d2c653882506723e8c003918f09d2048497d86de8637002c03184d50ffe4a8ca1b80c3145628d440c8a30852b140439a800b09fe05ec14a831b04a604e495182fd286e170c2d38015022a049c03b80412d6a114c14b8e2124ea16a218dc00b00c6140439a894311221d7214ac00b00c6140439a87e7013a28d450b8a31254650dc06187cd14550516275869926462eac18d868a80c753b40314081888e13a41989143063e1a3c4cf40638102018c48c8131028a1a1404084ff0782117494e800b298e018ca9192a10cee1a3c14a8cf30baa11ea14ac1310d0a13540058295237e33ac296887c878353b4040806308fe246404080630262002c44389e5021a126c63c859f078111fe040827b89fe531c4484145828a0274005889f11420204031813109fe1354736827b1172548c9508a35146628ac33b871d0d8a5a4414a887308fe402c51441458936018c040859f00161adc48c86772d2228ca040d4ed0f1a13fca63886b00c604c49b986850102185429140818262020434284d5086216ac4fb81448a471174232806309fe002c6748ce719ba148c176829f124a5b0a435c00b0f1a020403182a9141a1f8c24f937305ca28ccb48840f0cee040c40ec6e5024d1e3609889e50f1a002c0408131103a21ac3428c6e90d70204005881d18da10c41ad84d51876209c4908063074e21ac39686b90d6a2efc2c1867700d6306c97c8ea118e121ae0408131114a05123c6c00b0102283440e809c81031354005808102f205cc44f895d093e16ac41285950f1a01a408c896a8103020411ac1190d4223e47bd9123052d020603187ef02622794005835b09aa30ec41288ad104e24842ca823500c6002c1ad813124fe02047ec886b2482339c08184690856049c33b891c810349fc0058cf5010233ca11ac2352cd6018a11ac235115a002c0318885289222ee1208060915b018c93f8063001628d40408a32910b5934b2847efa6ba2c6211ac92500c5065e21a823480c7018c0cb4369883e33ea0a2c2a905ca13542848827124220948c784ff0016049c033814521ee0d2c3f78677256a339c679849f06d20c8499d47efa3f21b94637414589aa14244128e8502620514413892100160d6c4f2810d18f231b4b4883c108ce1fba031d35d02620aa4183829b29da3e844568711076e1c7c4048063110a22ec0818953110d22ee4eb8126916323a4b6148ada9da0c1c4ed88850566210a442c5010016592c15492cf05ca3e8427f88e908a6381cb614197832e221409884ff115a22c408188871173117434c932321da1ada458c8ad024e01dc0338885246e13fca6381310016221c4f2810d2162283463b882f086a397407880c3060642e421e48ad82621354005964b0a1220947429173110a48dc093968b09aa002cb258509104a3a140988501110e051c4f28099021a28349fc868500c244bc6374885855214041728735000e383c280873509fe1ae49298501110922960818886908713fca6385c32eea05942618842912f05e40b98290832f065c27f94c729da2246159866a910f)))) (q (q (ReplayFast.packedGroup 6 0x469432c8a67131624fc061889b153119a6998969d236241ac30a8109153a48ec54f461d954226fc552865914ce0c24455861d048519661fb969b2d3217f455582ef2b0a2a6231ac7d10fb2200c8f3944c8c2b01840058aa28c130ddc24c45438a862bf2303ccef00162bd22eac00b15e116f627586a28b6325cc00588d88b53244c00588be8b1718dc31a9003204a06cc746454ba46e14cc23c81ab053a253417b95448a732c7c0058a648a5b143c96f4525822e48da291c6252de907c684981f11fe9145608b9586820b3a5c0824317862e16f451e870714b512ae26084bb24e6302a253cabf002a3262251cc0b28111216899940f2a4e47a218bc77b062e349c2138d3c880358046f043fda026397c0de8fc687f3400483381b120450fd614b80fd05210fc61f8835910dd0fc6a00840a878310b457c4245848a4ad21dcc1b11ca10eae219938a872b4b4454443398da6454c16943258f3e4f9218fd697216d0b5e00a8084852b2bec58a85c5162d00860108017001e00740cd41f3883a10d44e5419babe64bfa0cbc51d21a6053e0288126828310a4416411f825e135435e964903e60eac439887d090a290c8f39673029d04767a882631ea502ee4a696a281035a4408f840e80c716c43174051803219a2012c4ed2c09008e020803f052d005600a800b00a20094031931512f20204366927f0e5a033463d8d07021a491c67a8023248a39046744063804a04e4028806309fe14040058141023a4d74b8f95e905ae47f487b80c30bfa0d2c88f84010af621940cb8d0f017633c20cbc00b086a4d2c411880307ea33f44c78cea823b050422e80250272014400a84ff001625e4688829509d61a6491b86cd0996040c1c8934b023a209467a8e85197621220a0c0250a02002c0a0971f2bd201a41e0814111d2002c012805102825c7c0cb85e1131e34120cbc025060204e4005850100a257a40618435269620bc72e878500c23d744128e851046200c03182d700d247f42fe971f26ba13fc0cb833707e60fd425483910696483c24c8c6f0962118c23092010945065e005852283271a7c14b4141802a002c68380150016344424d8979052a0094028800b0b724a8c1fe8060804b014400a8063001625044a18caf0282329c22e8847259e0b940c98727004a421480286b08327018c0058cab002a32bc0a08ca71cda1c440288cad26960ce441288271242527422e88471942127c65084ff21ee0d2c4a1894106120b7c8e7871e8283018c00a800b195e4b3c0318015001632bc4a18941195a050458c960d18b50506031800b195a00546578051195610d49a5960d105e316c72e8141128625041848193024e590c4e64193822a0444421414180a2002c0318cab2696209c49084350936005465788e9194232ac6528bc501db01ac6064051802a018c0058141032e140403180ed028213fc26a800b00a24c54af491fd21ee28c406185fd08020d2c45a8a2a81db005400580ed0326065eb8f8a34832703b400a806300164b3c65740ed80c61404005814100a257a404e8a332c1a2834034c17b208d014600a800b12f20202011c0ed254500560cd8051002a0334034801500a2008c382800b010225d40c980bb12c1064e0b981750f52064c2cf81211caa244a00ac051033604e427f8069063e1b34a8c8391002a047627584d520d610ac05188250fee0ee4190931908ed00560118051063e13ac9ff819b0a721b3409c800b05fa50dc08e952902261ea4678819700290c7e034819b0e0a002c0408973086a50dc18f406980a2008c0cd87050016227c04084eb27fe14e4309889f2dd101460cd943700a2066c03485e12546030c4ca406980a242c4412859500d2066c4178e5d0046002c19285b9288a4a8a192c00b083e10d448c8cfa81db08ac7ab406989361c1426a800b010225d40bc81730d7a2044034892e80a31c14005889f01d9008e0cd94370046002c0cd8885063e16e403084d50a1220bc72e80a100a24a8a00ac19b063e0054951890b246d0c7e26a85091046066c382800b0102259c95182fd018657cc4c58dc7048225ca011c19b286e066c00a831f0d9a008c0cd831f0d9a04e438284ff09aa002c07695190722289c51594311046200cb2f92a2863f1c14005889f0101008e00980230239066e031800b12821c14040831f0336329c9918699246e0c8408183251942450c9848ca2864b018c00589410e0a02040cd8ca726460c8418f84d5109a209c4908325195605163968144864b127c2188bc5063701acb4a419b83360c7c031800b21622094742831b064a316c08680e1274a328c473812d253d0c9618d8063001625044a1889086370c7c858882f1cba066c031800b12821c140408501194210c418d8c5b021a4b649ac832119463a6c1928bc48637018c0058943128249fc34d831a864b002c930806b00c203cc04c912e86370c0c35b894d0cd6168408a8277a2260a5a0cdc0630016250438280811286066c4ab8ca68337135418f80630016329420f85091052216c412859512821c14040819b18b604349e1867704ee2464655969f23dd09de27f830305360a7c1db96c28337135418f841f0a1220a442d882300c6002c4a08705010205ec93f869b19565a7c37b8f6501860bb40b292f7140105060058a1681db0c7ca1b8081063e1b34076800b013a) (q (ReplayFast.packedGroup 6 0x2ce05980608483090403045e78bce01822f6c5ed00c117ae2f58060831f063c030418d831a01822f7c1e90be5128e0f48dc685c307a417041df83be0182121d5b1048511d6224800b09ca11d42888ddf218e507c2068a7915d62bfc179878688eb002c17d8475242e2b3223ac4492ed2232a05ec2b5015a2b7405e808508921d1456e84e50946377c23a8b74894711243a28add00d211d612292171955091643b94cd0f16040c4398244862b4cbc03040c18bde018205ec2b5140e2392056c2b5017a1d145038507056a02f43a288e511ee11242d8800b15ee030439780ac8183002c18a40bd856a02f4060800b11d629e2060c2b515ba02145ba85b102ce01a4a0d960b02de04542e140bd8db20ad428384490036030423a800b15ee0bec00d80bd0892002cbb4867a817b1b6405e40c1856a141c251800b0db2030233dd5b11599030657b88f709f21ad435c86770b06156433d812702064f240608aeb084e0c8c6248e1923f50306ab680c08cf7160c27c806705762bac1c2837d2e621442251c6d9056a141c224801b08eb2b746788085014602f47a588f4815b002c0568aeb0d721ad42c18677057601ac54840ada5ca103427382f30016006c21f8aff015a018435c86b52cde156434684a2817b02f4030431fa1ce138c00d92370d324c8c349867b0df6013436583cf14060c7c23a48fb8946018247bcb070016340a47ad5b1195523960428adc862b29e418a926691c74c1c3dd8f3309d242b22dcc5b900c12386ad8806091b70bdc3de88d985ee54ca17dc61d00d20bec2808729010a2b7458a82f300360d94151904d2ed20bdc56640c18e8a2bfc56e8b1505e6141c06480c08a130bdc33f42fb80d21424390854b00160ad43a2861d025e30fc681845d09a61c4417d849f19ca21d467d8c2d0a0d0bee00582b50e8a04bc61f8d032d5a209474292970206049c17d8cab05ca5a4433b86e48a970ad43a284d30c3a2b742a58b0705f62b34a1488d585462a422a5c2b50c3a053493c93ee8a1301a439a82b50c3a142491b88d50016586a284c2b50206235430e800b09aa4a5c9c98e851a0620942a584eb0d32142435b9089020a168467895232a2d235656e85c9162901a6034831511aa2dd400a82b491ab01a44758b74862b2b74034c00b11962c5453c83150e421d1400588d90e5239b45868b07216220948c78069159a569433b866b022a008c093431580162a44390861d0a0e1d14151800b0e522c3418a87d923ce5b548d890b115fe2baca918b069197232c00588d514f1235e9bb802691ab002c46c816186060582465c705001629e40b387350c0601842dc800b14f2059c5868507118e20bc3ed95e11599231e00590b120d646c45838af724762baa462c4e70e01230ea778eac8d471a8c7e48fd104ca3f2a460c9f9002a26f2083d135020d0ab64ee82ac875b27741d644ab93ba12aa251c9dd094510064ee8400863f277418f48bf93ba547a1f8c9dd07e122f64ee9718804b277401240bb93ba02ea45dc9dd2d4521964ee8864833727740cd416193ba058245ac9dd28bd1a564ee869488f7277423d42af93ba0aba0f2c9dd03c922b64ee89848b2f27742cb48ab93ba254a452c9dd2ee922864ee92008cd72774335470d93ba1c32449c9dd1b6522464ee890e910f2774aa0468b93ba1a2a442c9dd2849220e4ee935490e32774b74474993ba1d222efc9dd0bbd21be4ee91ce90d72774b8747bd93ba1ef2429c9dd1779213e4ee95aa909b27745d9433d93ba0cf20d7c9dd035d212e4ee930e909327748a9484793ba4cca421c9dd181520ee4ee91c8905b27747c8481d93ba480a40cc9dd21d120464ee886e8bb327742ec47f793ba42da2a0c9dd0a81009e4ee80268fcf2acc00a8b4a8673277419c47a980361bc439a41d983b201823c6c25f01091dee10f821686570cac7f5461196da002c53845e58c22002c2f2477386ba16823b4d61519c633e420c8d08823b1da447a811c8ed33c6c78e82611e2d1d7e4d887348e0f05a43838f928ebb592cb5a8a2e8e0f05a442546f78dee36e46fe82691bc51bde37b8db51b811bde130826f1bd11ac63588ed504d23b2a358c26104de3b3a351c6a32062098481546a384de09a481443fd840e440a1dcc3fd122e06dc1dc469f9fae3ffc1328fde8cf7006c8ed4673800a3eb2334c00b1189196691696528c5732ec030461d98ee002c55d4615896a4fd2048c9dd02ee02422fbc51d2a8a19cc38045cb98ea002c55c40bd874e02942e585f7017a3b8229fc4e72af1133634d8cba88835bc42844217842e3b1c03042778d3e09da21ec2f70a7d0db61b6925c855b0934148911305590eb617b894d176108e631586ac81830c443e88a43234a08e2030c0c100c1042620e8441062901a603495e880c301840848aab075a299c1798773094a2a92084c3ad14ce1dcc55284cd0c5a54f403092af1532259408443ad899a0eb44748aaa875b01843b98aa5099a0384461943706062a640b290b905e212dc261843d10ea145454e8615093e0eb2266c77300c226fc5528aa1083e19a441787db0c3a2aac26695e115311336550861d155626fc552865914ce0c0c33d8aa7083e19a44178e5d2546030c3518a9d27161332351caa5118623044488a971276246430a81090d031af4441467b937e2a9420f86691046) (ReplayFast.packedGroup 6 0x12962518240866f129c19b800b15a21f5425246478d6e14ac17445d1ab0a21bc31045978b2e1cd22e5d685018d0cde005801b15950c3e089802685bf211c87141478d4e0b8208fc2ef2411031e063801b02f6172a063c0c702f60c3c0bd80c7155e05340bd80c7028e31e4269833718f6283400d811f025e05a433b86850c8e31bc639914323f231b40818e870b55051e0bd80c7141a0b7c00d868b05ba005426a80a10ba205a409786470d0a051c6398c6f1d0a48ec41285ab18d90cde0bd80c7061e0b7c0bd80c7141a5614a9e85fd18e221a419b4647802a17442cdd0b114ae209219bc17b018e2aba16fc0c702f60cdc16f84a718f64a0c55744a7a5120b9219ec17b222a1e2c35943378ba2031c0bd8300861f1744180c015155d0b7e0bd8c5b018f002c0bd801b0b36053418782e5157a031c16f861d067a2ac418084a7066e0504559433788ba04e427f94ed22861a3c94e88908603002c0bd833d1562166c0a6830f018e1174172813909fe53b4180936f066e1f9c94e8864866f05ec005859b061e0b944748ab506024dbc2fe92a301860cda19ec17b05be1874005859b029a0c3c55e80c709a60b9409c84ff0a06208c401833d157e1c44180936f0bfa191c559873d107b23a455a464788ba13a441e84cb29aa2ad219ec17b05be1874005830f157a134c2818825231e006c38292952c910b7e0bd800b0b360c3c55e84d305ca0b7c55892a301862a044c089c085bf4a840bd800b05be2acc1878abd0036166c1729315094e1af40a680c709a613fc33b869d0dbe21cc40192a32d7e43dc0618ab506964b0a16fc17b061e006c2cd82e5262a129c0a680c70272128ca7685e7067a11ec0bd800b156a166c0a6830f157a031c2698ab1093e50c41a68417104a209c8c789212c9219dc16f430f8036166c0bd800b0c8e133c55b92cf094e12840a684d10fce0c3c55682f124762ac44e087d1ab7a46c2187d23b1562127c22e81390d9a033441e861d03762ad4187834b0c0a58d41f746478b360534a768647018e48dc991804d022621c2323c59b02f6002c00d8aad0c8e129c17887d10e5a187465889c08fa3166c0a69743018d191e967859b82f6002c2e8859b155a0b94323861d0fa24a2455f47d18016116c61b8429085e133c5598ab124762ada323c59b05ca05ec0058aad0ba21f2455f8c37099e4dcc55b459b82f6002c2cd8abf0b9217422cdc17b0ba2002cac2953d0bfa2ad41fb89c0818f1744063801502f6006c5568ab70936133c1728aaf259e129c178817b002a283c55740c78ba200540bd8ab70ba24a8c17c801509fe05eca76801b099e42c4412918f018e0b7455e87d1094e395cb3486770b82206c35b82b7053e1cd42bc859b0c8e167c07088312d851f460bd85d1002a4a8c061928d2b0a18742fe89c1216220a442d882f1cba10d431f85832c791a2e0bd8aae818f174495180c305f200540bd94ed00361f4406391c7056e0a7c160884b09465c7c253894d01c208ec2ec8ab52d261f34345861c90974a8c06196ed002a05ec55947d18ba200540bd89c08ba305ec5a3800b14d116c6556800b18b51606654800b159514c617892a3159513362b184cc88eb15342e8446985f20b4a224caef0c0a2b92188c30f15fa1064574430f885e107457242ad9622181457e42938a620e6c425427d8b021502126c54706be15bcb1c41e583b6025a05ed17908d102b605681e515ba02140568add017a343c2248501002a1cd45ba86b50cee047c51840bd815a079463b8add049a19dc34c8d03021a02f2126c1e505f61ad205ec0ad1a06217405e41e5815a2b7422485b1049a2dd40f2827d056a0c7c05e427da506090c65541e5889202b4687824d16ea05ec56e82451956079439a8b8483cb02b42d88501017a138c35091691d1e01340f2424d815a2b7400a82b5126602f2056c0ad0a0d090e34d824d05260a4402582ac815b002c187827d08921f4422480ad04860c42187c0ad089211d418787d180160bb417891a1159911d6056844900160c3c17882f3159a29e4a1b84ff15fe0bec3c0841f0d7238049e29066861f0c3c121c00b0fa21f648d291e7118e30f458940ad815a0ad400d82431cda0bec82c42438016090c13ec8d50c39090e12182b5015a24a413e431f8e5e0c7a056c2b508ea02b2471c72f0fed07a60f488e28d0f07a434344cd83d24552030c4cd00c106560f481948b7b16f4030491fa7ba018245ec8bd00c111f60f4847c80430084030419b8336018248ec1e92655007e0f4801e816f07a405b45918b2201822e9c1e90ba51f4e0f487d2922f07a4983491583d226ba47fc8ff00c1165e2cb80609143228403040c5818a0182489d3b700c1243e9f58060921707a49b4490983d246ba483c1e91f6924160f4939c920707a47c7490183d247c23a4c74900c123d60f494ac91cb07a452c40bf83d202fa465c1e925611aae0f486aa90ef4d3c03047f7aeb201823c5c1e917511e1e0f494ae8d2707a4a6d467b83d24f322f9c7f700c117762ee80608427084c0304209841201820c5c18b00c108361068060840b081403042118422018216ec2dd00c108061008060840f081c030420b84160182107c20f00c102d605a806083eb07d403041fb83f601820fcc1f900c107760ee806083c3078403041f783ee01820edc1db00c1))) (q (ReplayFast.packedGroup 6 0xc043968148860304b42858c7b060231bc4d28c75155e00545a3844b29da31e435e82410e4a3a143c1882510fe16ac858965718da31cc2e0847a8a17142c94685b08a1704b41808c6f134a31d455780150a162d1a180c12d02920c0463a872b084f02145574301825a109c1808b46884f04b4557916d089505260968aaf029231d400a8169018e3e8a0a4c12d155e112c4d28c6f01460524221861f21ce5dbc6398c6d0bb6109c4d54149825a26946378aaf089631c42a58149096e377a2a5c12d18e226946378aaf0a962d1c6eb822702dd152e144844a8a174a0c3e48c7a889704b45064437a7764b747bc412d801604b453484370b6204cc17789c107e61c44ab0862d2b462ad221bc00b086e2ae48ef83f2886f002c4e083f3025a29a421b87112ac254f42fe83f7156910de00589c107e61c440968a690b620bbcb4c95931569107e390859087e7002c1f9800b1572107c30e8abf025a29a421b844b17722ad4bb4843f155a21d425f936d219208eca5d444b8016270221bc00b083e18744e08ab10866002c55c8abf025a29a4bb48aad05e6142220fc00b157e04b453494ed018e107c2d88133086e2ae461b87cb099e2af439c8ab6886f002c0968a69134a112c617843715662ac44d693111569107e005812d14d22afc179841f157226942258ab3086e26b444a880b156910de225800b185e2ac44d28ab3084e04b4534873305e6031c55e8797156a110c842441f80160fce55f800b025a1724534412d8016107c55f83f32546030c096861d233a2ae4a1b893b156a1f3455b441f87e64a8c09c80c710a10fce1f987b70e520fcc005883d025a187400589c1157210d41f98711263617f42d883030a1618fc2c1800b246a1adc55e867709a6546cb4e43f38b6204b430e800b157e107c005812d0c3a27041f98ab9086a0c0c14d83b7150213fc14f879b018e21d40708ab1032e459c0b290b900d61adc25b84c90a96000c21b916a87e7059c1f9441fa24a2ad21f9c00b138204b430e8303216a058c2d880c301c22ad42108f23157e0bc44d086052de62224411880707e64b149f084a115622acc9d8891b157104b6005812d0f922afa096c303001604b43718ab8825b04b418184ff083e493c00585b105e20a6c39683b7053e2af4b6184d305161c7220fc41f0606031c005881b05e248c4556441f801604b455a83030992059406189c1083e18d430d881b05e21f1c556481b8606031c83947c79276206a30dc6cd2bc216c2096c3030016186c55f86e3025a2ae2371c7332bf1186e388861b263504b6005812d05e250dc556412d8016441c5588303138246c441187c7286e03842d8929f0d8a04b4b6645a789a2287a12dc3f504b5042e24f810a852714a414944d98e5e1ad223ec25f25a5106626c86e2863710cc18d40ed883203b20cac47d03290b4600d88c484b30bdcaf9881905a2169c12c8540912f05e433885408ecf13ec45646ab912e1aaa225c92908961f8c00589a513921ccc00d892f138211bc3b3809c925f1ccc005801b20b224ae15189bc9253002c39990e7013a26944e4801b185e1d9c3f1492599be002c57248ef8cb6085a0f1c1e3004d0196032802680a343c4028895091ab01aca6048c7824e1454187425ba5a6096c4ce4891a0f6421477390571cf521c69c8840690df03041f1424d802a2a12017c02f04990b5642482d484c7379c1318d8c90cb04e4170484b8d360a5a423ca2f002a2712359c6630cca1aca22cc55b08b116ee2dd85408fcf165c4ce826104de269c3f3820d209606f447747e79f0a0484732469d8d3a09bc1308dea8d3b370c1328db68b2f1ac43f342699bfe09a46dd447185ca53b400d82b90b2e1ad215cc01b05720b94346816902f60494aa28100857311c415c921488e3006c0b443a3ae4e04f409342b98582095c33882b902120adc7ba817b29da04a409289e300ba00fc23893470d3a009c1d181ab0ce20b7410694ed00361504a4694628747132c3cd83a30a811f9e75a82651d791f5640e871e8ebb1c6404e842b082a3512323c01b0eba047c323860e8f53299408f8a848efb0edc37b45e180161784680473d9f5e3e341378f5a8d173cb4063436986da0da45184685801600546518cf525061842323c647086a10c45bf464793c210bc4f3436d86da33e42108a2e86db10d420e8a2a86231da4005831084cf363c6c382671b2d047610580050116082c0638005023a0cde15e82e0823f0cdc15482e506da53b416f80ad023e0cdc09982ef12d2002c2e489d486db002c943836d13aa0cdc0a6801b02d2047c1779699160613ec3968125123204a46d7913728f50db619b811f0016031c61b836d099e0a8c9b98a8c8a970edc869864704b9047e19b82a905ca53b416f801b00162c4419b80c70efa047a19bc3371eea031c00580bf00362a3c1518337029a2c441799262894f0a8cb0e4109acda0a72066c65b0cae1ae205fc3371eea02fc00585c9152902fe19b82b70572042400580c705460db458b82dd0d9a05f42e587d923ce42c4585845d019a13ac3e993232e861ea46dd80bf1d89042625386d9066e002c063817b00361a142a5868b1eea2a5439a82a30d7204247018e010ab22c0c93a96bf0b411a2e36c801b0d6a3dd439a46858db2006c38292952331152e005817b0036152c58a44a78db2) (q (ReplayFast.packedGroup 6 0x2b520a3c1470cba195c00282411f9a087410c908d1dce3fd48428f0d2036039c0da85f513790a16002957085071d740f8844c850307040da8e5a84cb26944c9424d800a0d820f8c1f120f639c432d8661076641e20f8d057076239e471a84670e3105f610e8216817f274c05f89d4828f00140f8824081bb05a406e411d85fa501a04fc2910291001600282410946047417086cd0f4653b417b864d129a177c0a3809f0501051e17b87a302f6230c14d85ff02490476120801b02d2219494f83032499001612080050d721cb4251400584ca051c00d82410cc2195c3258663023a001410e824905b50016139817d049a001410d83370531093600d824983d205a20bec219044605f2002c673000a189c0748efe82fb006c17081e9055205a433980050c4e3cd427982491dfd04760bd82410f16198c3258657018e006c0be824d04460884170889b023909360bd82410f1619841dc41e9849a2f6a08ec11d03d10a060028ead1b522452139c04b1469051e1208147094907a60b48ead1d3e3d7c7b08f5b043a086477c82871e9904760bd801b09460b840b4977d0d9a36442f181e9023a3d7a132c0c704ca0904251872d067a129a132c26504cf088c113829e84cb002c120801b05c222743d441b98372070c7224263a02a41d42c9907c848f091caa8416d91ba002c4ba411f80b6009a05fc4d30a02012c05f81690fea0bcc61b95f70ffd02fe38280bf023e468c1f9411f8016535c4e140bf8d02027449d84d30016270c49588a68097047c02580bf02da098c00a80c700361fd40b48a332726027416e87d302525d0c34c9323056e042435b86f107060cb47564263809605b400a80c70e0a1b6435e88d3013a128c238416d938a02fe08f82a90096031c00580bf0fea05b44e9868108fd05b6025811f055202fc3fa800b2546121c025811f055202fc3fa92a301860be409c800b29da05b44e887cd013a1494309888282db047c02582a9017e1fd495180c3001653b40b685cb137905b600587d90c6a479c2088417216227243f186010139047e3ff804b0036047c4e288472506277a08fc11f0fea0b940b6893701390846a7688aa82db047c3fa80c70096133c00d8fe31181012e00d87050fc2273a01cc00d0072012cb858552809700e41038eed04e6049a01cc4b104221174006911b0072012c25f83e70e3205b4092852d05090846108823dae4e1ada108c45d001a446c01c804b042212fc25883e70e3205b4227845d001a446c01c804b042215748a09293097e125420582271299084622e84bf09620f9c38c816d0cca0a120b6c80d1ae635dc1d78d748097082422588f3024d00e601c88f3024e00e42258208807311742318039009600e422e800d2236084411e828302d908f601c83b704221174006911b02e6130c0b685670759012e0258281023500e601c8dfb1bce08f4063820504c6099433d8e22847b382401cc039053a086411e8267051a5c9c0068e0f0d6e15e43309292851b086411e8267024e0864006847a84cf031c1029787222a07bc1334039840e3bb401c82738cf61ada01cc03904231e8c093403988ba003488d94b502d90036006804f08ba3eac25f8463096200e40bd88cb042208341f2838107d100e622e800d0ad2118401c827328660a8414694a70d510a86337800c851b003422e8fab09821abc4874273892a0a341c6800d0ad223d40068273051b00e40068381294e44cc006427388ba3eac25f84b12796081c1f24213835222f201cc00d00724f2c7044039801a19bc2e0800d040e358435b400d801a09cc0c68039050205cc0fa820904261cdc14e4213842612541c5803904e6130c0fa8207009605cc25f846300ba009c111809684e7003401c828d05021adc2ae86aa84270034a458039824e23cc01c856711ea003401c856702f60d747028e09040e3b8c6b8823d0daa01fc3a540398072084cbbe8206807300340bd8e0d04e61174258800d02f6125415e83890716198c47b82130e3210342ae858304be0d740b984c108c2117c01c87011b3602740518b09054222647128ac90a1e1d7a01cd5350db2362c01c8e0488bf35a46b9845f2a6a1b6401c445f88be35da15ec8f30579117e22e82a102da1c6215ec00d042605ec22e82730e323824150cd891ae109ce006817b02d909ae26184c108d1099e6b48d7904d635b2006c45d08c658441098173098613042308463092a099c1c583890cc615743c5820503ea08240cc800d001e366c1398169087e038c15e82d304ba117c11282a088bf20c42bc823e857b08a42cc883084e7130c25f95bf08a2038422f943484cf0104261869303ea12fc133817308c601d4013809704461e8c2608461044e066ca814267892a3bb410386930715084e1098267088e180a133c4bf0962081c10483e6842712fc24a84b107be0f841c483870f0e084a045c26701164ef40bd8d9a84cf363c6cd80c70f760b8425182671b0e0af413980051b561bd46d3408b811600146d345ab807e009a2cbc429086a27222c8c5970d623ada2a5c5570d6d0ece03383b301d60b1c51b402f8c6e00ba0f9c54b03e6108457e45638502551206fc35901be10122a5c1f3139d0cbe19797130251142e82981b92031019624a846300c911ee19695150082085a225c56300961eca1eac12d155d0c061ea977c8293) (ReplayFast.packedGroup 6 0x6c48c82c7032d006e90a801b05c2090200dc13d05ca0ab400d80fb024e5c9c02580c7238e1c1a09ec2ad01f6049cb938103009605ec376813d09fe0b1c170820b239602b416b82610d72012c93a82ad0dea1a6433b801b093207dc8b3837910ea21bc7a381f30e324af457a42618096031c6e28ded04c2380209ec2c7055a0b8415c40fb855a012c063817b027a098c15e82b91e5a0ab434c817b024200fc08d80fb26490af60bd82ad027a012c063801b05ca0af409090b50e0d0b061cd819e857b012c34542ad80961ad2140d2d71c9e18cc1408f5e84fb1254230827c854355643628cac837339340df81b884df0da41b682b4809709bc02584a3055a0a8215bca93151a1a0454a42ad84de042617292a304460422150c2b90d6d09be377804b0d6d09a613486390c6e401a134cffb0c663ff2106c7ef0f91081610281310fbd08163ab8a6c8403045c18741f78ab645720a7c127024a0df4a238498827f03eca0e404b8cc2081435782c105ba053c063801b009604fc13482e90b0904fe02582050d5e0b0416e82cf05ca1bac37982e1041a053c0bd813f018e006c0b48dad1b2209bc6cc413faa8a14cc2d0853705d222e487693c51e6604fc2ff82bc8097081435782c105ba0b3c0a782e50de61bac39082b7015a1b64170820d018e05ec00d84ff05ae0b6c2d088b91e66012c174972510ea43b49e281f30a3207dcaa285ff0a6e21bc15e815903aa0ab434496f108825abc41182a3234a2a0c545893f152907de10694ed0cea15042d181f704025a4c85441f7818e1a7c106859103ee1a8c3f3807f20be0a8483242dd818e05ec3be42db818e05ec29992732a8a1bda167c14f040a1abc16080c702f6269c1db82cf09fe0ba409342b7818e05ec2ba914105b6269c1db82dd056e031c4d3817b0cfa13fc16742dd82f6031c4d383b705b90b6e8a0857505ca05ec16d84c3097a0be414d88b92e4a056c09f42f9898605ec16ec5d710ea18ba16dc17b05b653b406386f70cea09a42dd42db876e551429b82b6859f006c93b42c18582006c39a82c784c60b72160c14f0d5e53b431042bd87c60e2424b835127a90ade31784fb059e132a150c0350a9a0ed48874205840a05ec3c542698d3a09a214cd2a3108109a61348de4829f0a64295817b0b3a0a8414d9545029e0972150c6610532006c14d82c10c060b74b1287348533006c18186610ab21574063859d0452089c3238169065e1cf20a4c1490c390a3648689f0850f087c38f4285850a1d1c3a28adf1a16005438788690c0a0b9c27e85fd086a135409780c910ce1e140b4816d2ac20c14ac284c10d9e4d2c411831d05360494094894d017633cc28e85632b3e494c30488a10ad50a161428adf1a1600540b48287060a567a143cadf1a16005438782e70e6a4a0c3c08cac850b342c3a2843515be0054387812f02d20a1439a934b1f62209441784391d0a39747b78cf2850b58bc6798d0b292658bc6798adf1a160054ba8870e85071c44ac941f383e6002c1b6427398e21084506426ba9da2364013404b80962752132cbdb00162a3a131c0050c0508de05184df28a24eec1918236849b243c06083c883e343142fb41e38c2e217a0e7ca73084229e20a3c1cf013a07c40a38a2f138a135451a815113be30dc50b8169039e027413981250252040c08b81e314664a5c7d1967f0f061cd443f871c83c7097c991869911fe232c90541cf839e28340a38a2f2162209474284cf08ca27140a88169021a47946908a16839f051c51784cf146a073c50b8c3702a2277a0e7c9c5028e28bc129889f002a05a409281152c8a078c21e4147938a05444ef81470a021e3450681cf0ea507c67368a0c828f27142808a07028d073e2808a33138a1e3450682451469065645f8e4a82a3211c44f8892828f1e345064089924617ca017c5012bfe109a002c0cd011223cc32e86450cae196c120866f000a051c1d39059211a425483d90851cf6070c01741478482033433780890cba195c479838f074a196c0028890811353bc04440a58922029206ec7c528aa14e2044c0890c9e192c328822b044a0904066866f000a18c481c9093211a41ec80d8f0d210a15141af81cf0651022604480dd050a090206ec6610cca0904066866f000a03740a3836305fa047409c88fd059a226c169843d032a088c30a80892f321a4cbc08263071e0a0a0a3c6610cca0904066866f000a14044d289070e565df42d2843d2f321a4cbc08085071e0b1c0f8844d15cd03760a387330482001433280890b4a033433783e306c60374263815b02b240cc20382a081bb0904066866f07c6001494f830304460384819829900163e8414382f1158a03742c04089819a05cc0028241008e5df44818905134a02244428362828f00140a8824081bb10ac50e40cd819a196c33294ef028e0374002824104ca09341358175044206a41a7929f102212dc26386a484d7090406e824d019a196c32794ef028e001411f8303069d093604388e5122e049a066c0cd29de0932131d07f04c6000a132c2412efa03720f3c26b076d07461848882828f099406ec0050482051c32786650cb623bc0e8821b043a079c14680dd25460594a01816b05433dfc14c800b050e14c417895ee8533190c42380150bf2181a146c733028d0a1e58189d5082a2bea052c9c5014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2480c8001211e039c072907f1cee00c40fa8189210e08a4285801b0002423c0c490870ae240dc02080592e4606943e0879d1a664ee415494f510c650447a2909120a609c41534031803600043bd908e805b08ac78540298036002480c82630036081c000908f043e40dc1158f0b00363fbc82981b1034644447e2826d0c160aa428e8f448013006c0008225211d0006131801b005200240188ee1000207d401690370b5a01fc0e982230f5651ac80c4001803600c4770800120fe00a400485fd1e160fb407380331cee0154b838036806705cc02080508063081c004400180120004015c26303e9000600d9037003602942d680290012098c1038ee100fe011c28781d30f561eb4894875b005639dc0008031074e02bc00582488063006c0528047005639dc2d6800904c6081c770807f03a61eac41f850f005250ec96f88af20f20d7484385470a3d000600d8029000200c401a94531e8a41e480c83812b3900ae00d85ad0012098c1038ee100fe074c3d6875b005200ac80c82231e1603942fa87d68057006c0148009040e0b2403f8ee08053006c004802b008200a4785817300ae00cc0298059203208844084033803600a47858009005600cc770803b01ce41fc13181f5206e146c3d6876500fa015c0a680d307d601b400d8005008205cc22884530a4e01d440890870442142a036c01b00523c2c00480331dc200ec07387fa80af006c0148f0b001200cc770803b01ce0344052403b8036029413180291e1600240fa90370a361eb43b280331dc201f401d9707019e0fb40a680d08077006c0148f0b001200ac13181f5206e029428d87ad0eb600cc770807d02e63824705800100b20484054901900161e6c0a39625103a09dc388402b80360024131802b006f07d481b402b803600240148f0b0066098c73b8ee10056039402a851b2e0e1eac3d683eb07da1d3c3ad907f2d8a0e9c002844f06ba01ba014c009005200cc00d82631cee088c80c8057005a3b8410e90370b5a01fc0e994830f5500ce13182068053088c00d800900823824705850b0162421a004c01b1fde00ec0048029006639dc02d817d00361fcc84381bf20a500ce00d81b3006500b600d8573006500a600d8fef006e39dc01680090076088c10e9019042e519c043879d0f2200a40bf83d10092247201bc01b0076016c0048037210e1fcc0be403780360024849868700363fbc2a4803b20a6047c0c1878f0036088c10e9019020e40da004c01b00763fbc8298009036200ce11190188013006c01d806d1cee414c08f805b1fde00cc7a28037001201c403981870aaa41e41c1804300f101ce00d803b045e01cc80c4071803600247f780331e8a00dc01d806d1cee414c08f805b20fe17f484390810a9215bcb8181490f2a1e6414b8775103e163c1ae835f20f2010c2b283470122119407a810e8013006c7f780331e8a00dc0368e7700121e3c13180aa8067006c01d806d1cee016c7f7803f0066421c0c0878f00f2098c1c180708303006c01d90531fde44d4004822f03424062004c01b223a44d401d90370446406413180088067006c01d806d1cee414c08f907f1fde15242b7863727f6006c7f78183030e00cc4728ee0823f006c02d8fef0c1609b4a768f45007e03f4048811f042d02ae00d90531fde061495f818120f2421c7e2826d070609ba039cfef0f1e44d40d0406d803641fc01d821d00363fbc01d8223203206cc016903728ce1e843a885ad00ae01cc036841b086602aa0bfd07920a615540c3826d122e3d12014c01b10720614843802920f103463fd81688077006c1568f0b1fde034473b803d04c607e481b851b0f56440489482b920fe07b480c817f2a2a421c1c090530a9241e40df803b215507b600d81ec8573006c0688e77055a098c0fc90371e16146c3d78821116e421c3d59129007a3fbc7048e0b0572494ca8a42b980363c2c80c81ed83da5162068c01b055a3c2c7f78263003607e481b80830a361eac3d691010eca20e484382b9030a41e4014907f07da034215cc01b037a414a156c01b29de085a143c35d21bd09be86f8f4480a301444fa41ed8362414a0b5c00b15fd02de2ac8896814b006c7ce408bacfa05ac87540478036424a00fc00503da02dc481922302d2007c00d86d305fe1ef4023828724d1007e00d81ed2efa0e9c91181690116007c05286d309fa174c1ee890907b611dc2f089b10abe3c7a0f6d22302d20294946801b055a09bc0f684cd2b0909be369826e855b006c369977f04df0bfc14340a580364ae400586d309fa1a9c05282ad02d2022c48589052b0a54f4137821f24d20c047cc42ad80360ab2052c01b25720294156d0472bd1029600d92b902d2002c15680a51d4d0ab695c8169055a1a5400d92b902d23f9400587f5145e28349c9817101390ab600d817302ee07b2130d29d1075092e00d8e0e8417006c70341f3803642120e0c01b1f3506e689b8126813f006c4ce809e832f006c7d140078036001a0bdc0390931053e0dc8e4d029e394c723414f838224b209ec42d08560ad208fc03d010e047a084c5012bfe021207dc72f01821bea063c5330a56210c18a404b8b6e012c48086b68097157c2db85ee805f04b4017401b855a006c13182b8803704240bd82ad0036012c06386b9049619c4aa283b7029e065a063c2ad02f6) (q (ReplayFast.packedGroup 6 0xe4c30280dc846f04ac14887050116002c4f8843f088a2f5c5ea83930c0a137c06ece37046e2c7c0aa88e101b908de045800b052214d47408bde82570a4438286f90115025604a808b001627c45e9843305221c1428092e517be1e345df82030a261394146812a84070a4435e808b001627c40b38b1f025e09144b688e117890256045800b13e22f4c2198291012a0a34095850f0212022c005828d17aa2f4c4f8846f17b20d0419182371dde040cb3881268257002c5ea8bd30e0a14048ca8bdf0b8a1e345df846f17b204ac1919383086e3ea4754867702060e9414b40958116002c14887050a0202543c68bbf0a1e10ec5eb84f913e204a4092959f022a0bb49c0820302aa130c0af8b1e812b0a44045800b08762f5c272863113e2377c58f8155012a52c2025c43d0b8e012c00042e3abba2f144708bbe8523022c00595ff17c1022e0458a850b5257fc3978a9505c60d9418f8a8d075a2a2426b8291150e14fc54589bd0c0a2ee41c9912514ca38dc1ca43ad85c60d94aff8a85152a022c972843b151626f45dc912514ca098c1cac5b915050a461ae83a706460a4410942e381161cbc2d49233028a26945438291151a2a241918212811757fc002839505c6022a1cac365150a26f454a8a8b177229948ce8a85152a2a2c892809085c70e545448a85152a10ec1d680912ed20b8c53285fd273d0eb617b924c872b0d9454289bd152a2a4c2168a451516022c070853905e65da42848a8281172a541b28a93011643441ca83ad1511022e1b28a85137a2a545498a870866022c54483af0e7602421d7ca8525460bdc29c82f30cfd0eb6549871b10ad022e5498a950d7a2a1445485fd011621548d293c70c921c2a045c4e521e610ec45485fd06b215ec24a8365137a2a1c2198a9309f216a4a5c863d0c7e17042c18c230116012405993810d6e231c9af4395937a433486885fd07290db6271814b0cca144a1b4cad708422b721b1c06b01490d868698f2c84730d5c11c43118222049a063c7690622002c5758aff082e0ad2058c2a30161006e00d80c686bf006c1fd41e78036079a08ec01b023907c600d81f0849b006c12641d78036075a1a7c01b083d096600d825884b7006c12d433d803648ba19cc01b11b50cde00d8912865f006c1e9432d803621da18ac01b062907fe00d81fe8657006c2fb432980360ce218ec01b06550c3e00d85bc8603006c23e42fd803623ea0f5c01b03d50be600d891e804b006c0124021803600820cdc01b033507f600d81fc85eb006c50042e58036221a170c01b1f010b7600d867885b7006c4ce42d78036466a16ac01b0dc90b4e00d916a8557006c15542cf80364202166c01b26f90b2600d866c858f006c86242bd803611ca15cc01b2be50a9e00d9494848f006c12342918036552a139c01b1fe109c600d94a084df006ca03426d8036467a117c01b1e85085e00d86fc8427006c83d421180363e5a0f6c01b0e01071e00d86fa834f006c37f41a580363c220d1c01b042d068600d8f948313006c7a04187803636720c2c01b05a5060e00d8e748303006c845417f803641420bec01b2029052600d8edc8247006c714411f80363a9a087c01b1fd5041e00d8e3c81f7006c82740f580363a4a069c01b0599034600d8f72819f006c71740bf80363bea058c01b209902ae00d8ee68153006c84640a5803639ea03fc01b108617649174073803641f202ccce3002a2b4a028c00b002a33e2019c01b006500de00d8f988013098c00d841f0036016401b80090182085c05a809900fe53b403988b500360a5c33683d507e616c45a38c7b25060bd463a95a100a101ce02c807300fe02943978168814b006c0608a011bb902465e2800b1505020e14f824f042501fe06080730dce016434b868d053e1004112969280e7006c0608059074e40e400d86d900023fd43818845223a51849268f0c80df006c83940598036030402c806f042e1bec86380092b1a4d841d3801b04521b64038807300fe00043818845223a146c2a7407f8db23fdc8048475108a447428d82271e0501ce00d909480e3006c81c406f80b20c0c036c01b17090166004884b000a00dc004830300360304276872f257605a40568059025a28342d88b4718f6244463a40598036537a02bce4f0b161b7202ac01b1f11014e00d8d9a806f006c36680c1042e02d4a7680370032095c16a405182920f540968a0d168e31c4139812f0e2500de00d80510c5600dc060821729da22f43fb8009016a590c9af801b0d9a55ac26184bd014e014c89b812280a7143c0b44051801248da023c01b23ed00ee00d85ce806f006c3668033827211a2004c01b006e00cc0608217016a0024108811a806f1a6c00d80330012030410b80b5140253b44424033803600240608217006605a4a7688bd006e0c5426084bb226e04a201bc01b0182085c00480b50d361a6408d403391c6006c019851d01f500ce00d80090182085c0e3941d0d360a42016c3d5025a005463a4009aa7e08844a74001805a00240008031abfe051a000c01b001200b4000908f001608a4115906f2bfe275417982f10fea4a8c3ff402d80363e74131801b001200048478169029a08ac112821f1e16406481b80590106033c3b18761225234cc41b8521034d00a605f89ce8013006c000908f005a006c13180291dc2) (ReplayFast.packedGroup 6 0x13b40f641df888e012a0cdc14f0115054638f8734828f1d045ba40dd9dda07aa018d6fb11ad00a610483e2804b0d44025401f803e00c406e87f5001600944ea802905b10376475801e8053002c00f8029003e46743fa82f3049100a6aff89d4804b57fc00fc01f0052007c0a3800b01ba05a4012888f0149037608b8024813b21d40254025803e051c00589d50ffe273c0028507004a1fd4a37845b013a10bc06e4025803e051c3ff8025025a007c0a3800b13aa024617883030162022a012c7ff03360544025801f028e002c4e78479013a133c04889d50d8a0bc4447869b24fe141c21785031f86208c2478803234a5034491848706064a7c4a684c90049054600f814700160544048419b8ffe007c0a3800b1392273c23c809d0122275436282f12162208c41391a512421a6c384848f0336012c910810a8337007c0a3800b02a3223c13d4091803e051c00589d5139e1fd461b94cd28de1344411809d139235fc048804a803f077c4e28a2f02a205a43fa84fd251204940948a33020600fc0f0829b053e03f402e801f142e147420780530d6e127cb92804a803f007c369819a83c30bb44c441df8016273c0a881690fea002c447928913a6259405287fe82a30544005888f00de09ecb1141af83c2077c0d742b796de002c53942b3abfe02b20b5c16b19f50ac683181b120390a46581800b19fd0a361a8941506490a2e0b385128053051c0058028801b1174006911a85070e3c0254275958e002c6524265896613140d342539236012a11bc50f1d2108d62198203873206869b6804a818f16240e04095812a000a039c58900e501be18384fd1f4201bc38f84c1116101be7d0823b060e13f40b284c31161012e03781a1009501be318806f0096002c5778237018e1f8c11b8203009601bc0058aef046a2bb4269896515861b4c616953d124908de025806f001657fc57740c78fd223a4063423580de012c005928915dd0686005800515d501be025823500de42d43f482f305ee068211ac04b00162b0c02582f100de0684181823482df1af41de406f8096002c0b78ac3000a01bc0b49437018d01be025800b02de2b0c11b82530fd20bcc13282f700dd0996397823684a7012c005816f022e2b0a11bc2370096002c0b78ac304930bdc0059217011602c41ea42378096002c0b78ac3046e080c17988eb0fd108de3828501000a1cd43c0416f8096002c178823704060014575816f28fe2bb211bc167046a012a0b7c04b02de059c11ad7690fd105be025800b119a05bc5739237115605a20b7c04b0016080c17883ff138d045e3668139253e08740194059892a12fc9df8e1280970164aff850115a6021402c8a0700962dac47580588097339c02c850115a604bcaff8ce90d7a1e3463681172bba33744d2824519ca012c650411780b257fc6748ad311c209146504059800a080c0b78ce900b21fa4569928319421e040b78ce900b21fa41018ad3046a1cd49418ca1242a090c12b8c6d022e4e4c670423584062b4c02c87e9025e1354396872719ce33a4a3882ed04e905be4ae8ad300b2080c16f830519ce08d4670835b216253444128c6d234205bc6504235860a0a7c27e845d046a0a0cb61420399c6002c57440c7801624945758ae9018e208c11b8aef04064b3c57640c780162ba4063824904062bb2124c00b15d6002c1248ac326622b9c27f8925259e43dc5778449069624fc444880707de12849d889c684934cc449d8ae6846f002c8d2898b127e030c9518ac28407031c27f86d911d6114c10581f30e6a5b0c7d041e98b1210ccb1640dd886a165c91d89c68123002c8d88da5111e05144e8408b811620bc3ed80dd001607a410180912bc22a52045c23701ba002c0458265137a41ac8d890b115122a1c91d8a8c846f037400581e9152a080c04882f10116099454984d3186e2994181806f137a1cd48d8828b0e3a2a1a118c1150249080e13180dd001607a404582650b5208c44708a81056e24ec10142318b72022c2d4820382d202920f4c0dd001607a454592891526080cac285fd137a1b4c045883306ca0374005826507ee237c19b8a648407022c13280dd00164a2454984d310660d940f48a8b083a13f42d4809112ca299418489bd27622094414918f10b63e848df86770d6e160c31f85fd263621ac62c41e981ba002c045826511d254f438b85390122259454940dd81ba4a2406e808b04ca2a1426a81e9163e27c410186d32a7a30b45eb4203811609245ef85a904ca2a1406e820d06ca080c4128e8512fa0242101d34b13e105be74292790ff904ae25a8819136e1cd485241178d9a149419c40dd811607a458f8265150a13545f08c37178a16a412480a5824a0bdc690894d0226045cacf8339096a4c7440c40958a1e0292045c08b001627c404a8bdd134a2f5406e8bdf09ce1cc42888ddf08860ac458f40dd8116002c04a8bdd134a0a345ea82910e0a140435e80dd163e04bc3c68f4b05c50376045800b02ce03745e9809517ba26941468bd506da2f643da83230e66506c0b78e3b1ddd0376045800b012a30bc5ee40958116002c04a812b01ba246c118820317bd08c611b92e481bb022c0058bd5046e27c406e809126a24b945ef40dd8116002c0958bd501ba2f5c11b85a904a60acc21e92ab04621daa06ec08b09be0a44382800b13e2))) (q (ReplayFast.packedGroup 6 0xece0c683330ad50ec642e81e10cee0c8419643af800a01a215dc58305760e0a1d6c4dd00d21cd409e85c50d721ad42c186770c82562c36d416d89f601a409e80f1018609ec24c834b02da00921d4c345070d0c960128408858b038494f42b38096539c1c440ad804a1012034c2b3015a01a43f241af858a06ba0f7c1ef2b9d02ee18280ba8113098c04441e189360c92098c0c103c101fe098807e86bf13b41af42938a760a4a194c2b90651031613180c4857b030415e401b84c6006a150c70505410936131824c863f098c4374145828a0c7a030c26300c10cb6131832c874b03049ba439584c618aa1c7c2630fed0cf6060833c862b098c18a40c184c603021aec2630bd501e61ae8078871b0d74229434786ba0d1a1a1c35d0685012e1c6804a870f0e1c02543898712012a1c2c43900950dfe1bf804a87030e0402543318662012a19ac33500950dee1bd804a86ef0ddc025437586ea012a1b9c37300950e0e2cf804a86670ccc025433b8676012a1bec59900950de61be804a86b71674025435586f2012a1a9c38300950d461c2804a80eb01d4025407780ee012a1a7c35500950d161a9804a867353b42a043179946002c562431390022d62187ccf500162bea180c66912810bf64b3800b119d0bee00286be85e704c43b342e7801a1d3205dd60101750b1e1318748856b098c17e42b186ae59e212bd34b003d04ae13182f7051a14040ec82f904ae0bdc13782b90a2a253419c88d9065204aa146c26311fd042e808810a84f71254aa74271812a07f2100c8a107c905ae28095ff04f5046e131834e81d71114025406985f603ac03480ad0e420ad468784d3029a05a456e8c1d025e23dc85888251d0a4862075c069029a02b415a800b0e420bec283816900de307426988f7216220bc3ed80eb2bfa2b32075c6d3185a54f40b540e981d238ac0738e3081d303a40758e94813f3c3c77480e51cf9023610f83f0808f098c42185f303d90076021801d0ad23eaca178479090900be0238188803b010c00e91570aca48dc1a4401d803a11e42c6802f096213040f6402f803a010c23c83431b3e182200ece59003a48fc2c6401da9da3964021802f003a023403a93e5004e068c231809f03da12bc304409f8d8e001410f82cf01590236017801d29da396497784eb13da1e4c28981f10402027c02e808b062e3daa017c04304c60e046c0834509d614ac18782c706021b1c1ea812d005e00b42d88c7518f64a0c5a3401dae16010c00e81c706ee023408d827121ed02361bb801f05ea019c13181db0346504c046840505920f540968c6f18e230a45a3932502ce00b2134c269036a407c3199020850b0ac47fc415b8dd20f2a0acc15902b620420dbc2851f8206dc7ef4285837a06cc807426182d200da0abc589011505262ea8cea826305cc0bb800881431084216835b001633aa048ca43234a1c2c38485fd092612240ab87b90f9d01be00f806f001602440028284812302840028745012204c40028261087e0b9c115879f00de002c6798745003e028c2168149051a5ddc05c42e7826210fc037800b04c233cc00287450142432c866936d0e1e030c26284c7025e007c051842d14a2087411381850e45098605080050e8a0984048c0910e8d0986b10813082db1624235413182da1d1c28080a105ce01bc00f82610e1e04bc17994cd0ef204c4272839908760c4c13d806f001634148f593568627002c4938d0509b64fe405a83e12d161cfa179c06f001632b428080a1242e021213dc46f01090986037800b04c24674656426180de002c0b687470096007c1308cf302621dfc3b788b301150986272843b051504c60378131003e002c3aa416d800a1d140508090814b431c02540a1814205b410640a180de002caff8285003d024600f809101420b9c037800b0e1e1c8c0aa40a182da224a048c06f003e1084173860501222384050956923461c3a048c6f900df001400f806f0e8e1d1456f80a505ce2ee43878605012242d456782f1060653741158fa4814b029438780911e4502960378747003e2b7caff8b0f2d320fdc17785fd2b0a2b3a037c01f00de0b9c0488f690e1e05b4052848d15bd01be03795ff161d02c621f804a80df2b7c058827b00de1c3c316826115be02c43e8804a84f71404048827a816358843a28af90b4e140404880b104f71cd40cb40b1905e1f6c56f88e90c5a1c3c058831304c30bb4177936f159d02c61a8862d29c2024456f816d091602c403b808b004e0a8c092811107a902c60948091803e022c048804b04c200143a2843315be02c417381670e1e0bcc13d92170f020bdc1d483d484f72b7c058862284c3024402580b105ce2b7c5878169236210c441787db1cba022c9c580c3254657845674091803e2b7c05882e701221c3c1798169185e1d145dc8747087e21d4b1083c100b1024605882e715be09841ea8303053e088c9518091159d09860b6827a816305b427e80b10e1e0c1c037838b263621ac26086d10e22098435b438b844a3e821b6c8bd2cf902c656f8305011657fc5878f75159e04cc17780b107aa39b458484cf28d10d961ac954286b710b42108af08683045409343378aee15d42044325899e4b8207ac0e901d603d216cc00305b20692171c735000d0b7e113871e85b303a4072814884930e2c02541e19086) (q (ReplayFast.packedGroup 6 0x47fc33b80e70dbd020604086c100d2135406a86e101cf21f48f3825681ab01a422e82a90b8a1a1418288091cda049c4a694d30e222342040c12b00b2020424f8331296e4bd499d4061a162209474284d5028602641d84051848a0162018c031021201440b491b301aa018414840d580a22dbc67c84d502d230dc02c812b1a4101860288b6f19f2259c10680692bce4d2a018c03116de018467c8169183a166c67b406180622dbcaff8a0719fe039c67e403192ce01440b386c301aa506c01f803100ea367c4b3811500c201440b386c301aa057c03c84c3226d018608c8cf70206259c5b7887919d60184aff820d19f20e340b4819c80c333fc0738cfd000a0184503806900b2244467c40e7848a036e90b805881ab059c06d80d50d86506cb0585aa819f048c07380ce813f03a404f42af886607ca155c3cf01ed0a860e58025186909fea75873484eb238402c423785ee0162069c2ab01a60162100c37d075107a6318858903d20e349a2863e83c303ac28841d5804a02c43e141cb873202b20cec431006d05b616280e12a3903e64c783ae81470d1424c405f80ba01e202cc05f0b0201641e94083934a01a202cc05f0b02007c04180a3062e26940348059087609d45dc88eb0625016602f858101460c5c4d2806909ca020c00f828b06262ee413a839900b2009435690f3277e30ca02cc0830016017c2c0870501460c5c272828b07d24b9403780590906398496a405980be160427c801f0106028c18b89a500d2002c38284e505160fa41898bb904ea10cc02c84990696022c4d28069086601ac2c481e91aca1fac061950b278d028e02f8581003e03e40b6805f0b0203e4972806f014612a404184f9003e01a4216819d0b8a09d40e585fb024a36841ed8103093237cc01241cb80be16040418069033a09d407c92e500de171400f842d074e1c1400584f902ce0fa402c8499004a022c035858911aa190409082c310be0f6c3f8849d076903e602f858101060014034819d04ea03e4058419d803e017c0e585808147020c02f8581003e028c0028069033a02c413a81cb977229141898e8100dd0676051800501f30e9c00f80f900d2103402f8581011601ac2c4819d0a1e049416e81030b62461473683da833b01a402f85810116162400f806b0d721ad42ac86770ee6203ca8083da8147017c2c0801f014601a40b6c73311021ae4873808b0cee0e0c1ed806b0575028e02f858125ca01bc26e801f085a291413a80a302d7059c01b40a38106017c2c0800b25ca1e9c38284f506260fa404891748107017c2c084f9003e2b044758313040a05b413a816b07b6020c18b819d01620094051849905da12fc14f8403047610120cec05f0b022b0400f8083062e0014034816b07b605be590808a81470014034842d0146136c27a92e500de0a842e280910ef21fe443988e7290e0eea041c05f0b022b040b68275000a01a40b583db09b61c144758205062613d4180801f09ca0e64a0f823908761cbc03782a10f1a25b42d8808b01060bb49df8091069600943f5806b0866162424e836e81070a6c0418815040105b602f8581158223ac102831309f2007c1448317134a01a41cb815500de0bb49728a070e5e0bea09ac06b086608dc001405f8a02017c2c2816d09fe017c18182c501c2130c2638135056205bc093829b0932147412e8025000a1adc295877282df05b4162813500be0d04436416d802a2b0400f816d04fe09d418184ff00be0c04093829b053e253445580fd0a3a022c0ce83db10da1adc8588115008a160c41385b1076e097400287a50546599429b80690c5e072c111860503a905b602f830102da0c2409383ed05360e2c07e931b0b860454388416d8a0205a402f8128817b01d4452405f8a02017c1ed8e6d0b6202f40b482dc817b017c1ed8e6d0b6202f4090923705aa01bc33b868f02da0c1c388838b0e3d05b613f917d05da0a6c14f8223053102f602f83db06020aba02fc067003e126c02f806f2b3220bc72e81e1000a01a421a80f101e6030c03e83ed003e01bc0b6806909365664412918f0016140413f87350d7a05bc35c86b508320eb433b8303017a25342ac877311150fb61c58f7e83c3007c02f806f09365664414885b105e3974280831302d20494081803f27de21740f085b10cee0c846cf86b70d6a0fb41c1865f086201e46d0913687db160c033850100d21cd421a80f305d6539404c8275006e1704ac983c9115d05b624d8501158200545ac81691f06049202fc067003e14040028069086a126c2678505104e24840b683ed062e03044178e5d01e203cc06180990762040c092816909fe0fbc1f8805d00be44dc8a58f250d360c521f7c041055905b6280849b099e007c0028069086a14144178e5d104e2484411806700ea01dc04583ef10262b0407880c307e20c4c175928904ea09fc329816c87e30c04181881087df14040028069003e01dc03a849b099e10d4282882f1cba1f6c0338301062e0fbc56080f101e602641d88103024a05a40ac91e287df140424d84cf000a01a421a8505105e397400a80f302d20264092810307610fb624f8f27064619dc415430ba26e0c2c24c41939f56064c1a443e98f620c4a1eed53f004d0f6e564800b194d0f4eaff827e8783179c03443bd8aca0d1a1dcc34f09310ed61a592990049) (ReplayFast.packedGroup 6 0x510c41884988137014400a84e5017a0cd407584f90622026c0b9803904120f941ce80c98772009a04dc08b003e005c0288015134a01a40758013001603245b78421000606dcaff8223044a2de471986050135032600f8051002a022c4d2806901d6004c024c00b0062108406480031c66088c0db4013802a014407780bd01da3eac0288025002a02c4002810d0206012c0098049067604ac2028325066e12cc1cf821f0a8214440d1872f2a5d04ae00a800504560874201811783464b942da410d9f561634086941300a9043601280150162101419283a1043e4f940d140bd802a014427c800b021a02f40588025071203bc4b08077022e101425f8498822f13e445f8463093103be01280b1039608ac35640bd821a00140348051003e002c08b806f023200c4077810d000a01a400f800b002e014400a811700de04642728031084203ac10095ff09c203b44788b7116f2115c35e86050256083c05383df07220e6c13c883b017a0812095c051002a03ac10084e5002e002c1f183e10bba17b41c88853040a09e2077c01f0842005407580c902561e243b780ef05d6160c03382828257007c064812f02a60bb414f8223034903be3b7885b01de2eb43204119800a01a400f8017002a002c5b68ceb025e0e5caff830e822707e41038008821b005c0058113000a04345b7801f00d2005c00a811700de2914aff8318822f281c00a410d803e0014034842d002a01440588025071204341c34113802a014400f80f9000a02c4012806907120e1c216810d80ce508472e8861002a001400f858300d210b432085c5021903e600f8289001600c2076c46f00290146028811900a23db400a4051800a022c00a810d00d2162400f84330016005c0288b71093a005436c95ff16f203e442a885f234a1fc4076962d063600c41a5848f06464c340e68b6c81f30054aff801700162de4034801f0b1201ac21986410c7e17040a38605006210ecb3e8b37000602d403c4051802a0434a76808b01f2007c03580152bfe002c0288d0702260c3c24e8239134a00c4034841b069a03242c48d6481f303e400f4113803e01ac00a95ff0016341c089849d061e269403484330b120404128824f1142045c018834d0192359208bcb3706d9044e00a95ff003e002c683800502de01a2028c8e100a10436503806e82170bfc02c4103804a0aca062c059022e01ba05ec61507be0a9c1cd885306b60eca040c075004d01ee0ec805880ab08740d1402d81c2072a00bc8eb002b002c00b94ed00aa00540168c75017a19aa016c055002a00b40378081021a1a0c3c691d72446016202ac08108ca310402c8585018a13dc016801700ee01d40b48197000a098c39a9623005a01bc360800b29da020426d845704be582c02a8027054a01ec0ed87c101a24474a4081d30dc216bc10a8872818b00b403780810c1e126c93c840e817b045401ec12713b60c0c03b80bc802f005c04090b11052216c4178e5d104e248400a849d000a007c034843502d200dc04584550756030c0f44017805a005c0028069003e05a4219808b00d600f40908003071a23a4171403d8016098c040849d005a01bca688c751b3e049c01e818b0072025e89b8078807b002c040849d005a01bca688c75002e098c00f8169024e0014034808b164233bc035858912de0a5c33b8691007a53bc0d185c11142216467c839901c20ac201ec02d00de026401e933f00f2016402d92a28113118c25f84c303ca009a042c6550af21dca00bc017003e002c040849d005a01bca688c752c1625bc0028069011610cc590803719de0e3404296a904524752042c231004d005e00f8017001e022c03c806180d6041a016d2890102044c00a802d1b3e098c005869b29da02140448395062a0814260806102060a5c0c68c25026102264708684810b021400280690226020485884db005a53b434d8823002a13c422b800b00b2081449186b70b06042c61b86c508da2dbc3e78391012e0224163837d056205749e04097805a1a6c35b80c50102044c858882529da3a1400a82f5259a025a085c02d0d36044c002806908521adc491800b002a081406280812162209426d94ed104e248474288231006367c18c810b05ea4b3404b8cff02560d9c1ad412b8246098c25581ed09623b4c24c854106960774ab385be8217160c4918089058e0df4176810a822700b434d80c5001634344b792170cd601643079555022606ac41a829c8227485c02c869b018a002c4b7866b0c1e53343bc82050d6e0014034808905ea4b3404b8cf902aa007a04bc12305ea098c45f8113012e0c5401383592295048e25984c503d9044e45f8097004e06a406f88af06c9025e04084db03b6025c04c927902850216121802d81020214081810d005a49da042c085022600540b44113810a020423290b1104a3a14bab80e99a420162040c00b0102340400280e902e203a47368711001625bc0918e97025647e40898e97060a174435b8e3f020904ae005896f0d1e213a091c5e5000254bc388830513664f4c2a540e9810a11e41934081802a020402c812b1881039e00287348103005400580810bc22dc44b592831a0e083403485a7104a463ca6280d5a51201ba040c00500d20204037923702060354bab408180d2020406ace85104a095a040c6c100d213543fe81030102)))) (q (q (ReplayFast.packedGroup 6 0x874008404d801e00340218121026e00642b297a103460874021800d0036003c09080190aca04dcbd081a329da05a4002801180220e3200cc2c9052e04aa008c21b0119003e007800d0022014409b8edf034500460ec804d000a01a4008813708c6006400d800d0432087410f8455071a022c03c83c309f60ac40fb8280809b0134028c043003e0184045404d809a0034066812b02aa01440ab813e82ab0d8479e4051819a04ac028855b256e1abc8fc8346819b013c14b405184be01448698246801f033400781370036003422a83d103b6068a066c00d019901360268137003600340a983d10786068c10c821d043e00140458069071a162427d96a9056209ec03c81f725ad054e0028454826f158415541358b1204d204ac1130145006e00d83ae809f1a841de401b803e0034206801b0c62022c2c4806b009e02540c1855b0ee615e40f540958116162472c81c0809f025472c822c8037103400683cf07a2068c045806b043a0864138801b0a1e0b3200dc08b0b1218c427c81c100a6156c174400da266006c7d586a10ad2013c07b8d9f001a044208ec11d00b1044635b83750931035e1b5848106e1006e2b4804f01ae006c6cf800d01930ddc24c401b8036032411e8126819326946cf800d0f7d006e00d9727024d006e06484c90222001400d407f8e6a1adc1be881c80370cc40068007003601fc1ba86b68037367c006817300360a4c17340c9840e0444064804f1b3e00341dc8d9f02e60c44013839d0996023c09b801f02d207f2088c569009e035e7bd8346819300142768569009e13a41a384e507b20f3425b84b50192007c06b81f52cb6089c115815081af01a40f984350842150c06c81ca819315a402784e9068e367c006817301ae044406440d78ad2013c2748347096e05cc093801301ae013c6cf800d02e6093c0dc8026828f07cc0a1c4350842150a09fc66500d1002e00583688263002c0f7412f8016073a095c00b07a9048e00582948237002c34441198016222a089c00b0f61043600587dc8213002c46440af801602ba081c00b15ad03fe0058ada81f3002c56a40ed80162b6205ec00b15c1028e0058a6c80ff202439a404982f205dc15c82d700b101062c48433214100ae002802a8063098c089402b80160f5401592e5023613b406094ed011600c40208049057a0c7c0ad91c11e663f9c899804d05a6009c00480fd01da0002024c00b00620f5401584ed0182012418a81f10c2a44cc16d4049801600c413180b52dc2010404583d5023613b406086990dce1abcaa985ff027e0004004921f01d9010601580c129da0cf40e386cb0c2a20b414380a2806300ac060826329da48dc018833d038e1b2c1e586150d2e20b405a8347014500c601592e5023601a427680c129da00c418f83a502b644cc1cd812305a6002441680f9059d00c601580c10062554c8998615062900c613181f9001100ae1318041000a07d400580bd01160f54015804100621b2434b804900fe26a414e404982360304131872f0d5e0004076838503f20122076c0ed043e09ca076c00b00d21a2431982a302fd02f6018800b048e0f52024c4ed01820e3414393128057002c020803107aa00ac16d404189da0304004804102460122020c041001213b4060955322660f9c126866507321cbc1c640418182010409184ed01820024024c19f04c6066489982070bd10106024800909da0304a768041105a0b04a9340418d5e00241a280bd009e010412440bdaa4e0022024c00909da03040e38265020500c6018833d0d96012406094ed05ca028e1a2914a806302f437380490062098c0518009021203fc07683c503b20eda084c0c109da04241f3839b097212fc05e804929da12641a2882c8213028c024838104c600240ec84ed01820cac09340a38232042408680bd0ace012433894ed09720e6c0518540823302f427680c10205043627680c1097e00341f34109817a1b9c024803104c602cc05a80ff01da0f14231826b076d03fea7684c3097a03fc1dc88bc809302f427680c10092131c07f90d305960024081c19f2a4d012605e803129da012426086cb000a0e3429e882c809302f40818699017a159413183470022013c02490d2820702f401884ed0182098c34b8103097e0edc1f380b5035e079c0b48052820709b40188c15071903e62be8233053d03b627f8169030d02f6a76839501820c5425d83b704c602f424c835506e60d141968131040e15aa05ec0c129da006c1ca825d076e0bd40e38031017a0bcc332838c817b002c1ea801100320e5405e855d04b502f6045801f00f201ac0c1809b8b120eba040c00502ae01a2018c0c100621cbc0e34051845e0602018d4ed028a00c2024c1d9001100c607580310aca0d1c008872f071e434a018c0c100621cbcaa9835e8063098c00480c10e5e07e41af401785fe0be200ac9470d6e0d6c19c400b8016042400a400b84c6002a009c0770101002e0248013003e005c00a800b2bfe281c018806f023203e45bc8005148a01a2024c0bd002a014427c804906ee05ec00f8051002a012405e835301162694034833501d6004c27c800b006210841858dbd1bea06fc70d4049817a026c1fe81f90166083c045801f002e014400a89a500d20cd419980eb002613e400583110062012421088f1000622f40db834f044a) (q (ReplayFast.packedGroup 6 0x16201fc13b00b100f63698058807704e402c40358c6218ba015c18500b100163188734800300140008263007601a401585ed003e08740d1855d031e022c0358589011e060a015c0010456098c007803501d600ac000803b0bda0f2416f403584c6000401d85ed00aa1574212400184c600ec2f682ad000200ec2b386b30076022c2ae8069006a03ac2878048806b098c007803b0bda173494f8168800300ec131800f0bda07d41d38211023e00040688035026100ee1338005007e00ec01e838d011601a401d801f00b60d440fe405b8076098c00783a7017e084408f81c100fa161c08c403d811601a41c28399056216243b981c08077001401d803d04c6003c1d382130156088410d803501160b3403882090262000201ec03f02d200ec27f803d00b60e34125800706f6126202dc12b04c6003c0b4943701c2059485c80070b9a08240908154807b00ec01f816900d200f41c6839901c20ac4045877300931624054403d82d20124131800f007a276c40a894d022a22842e68882807700fc0b484ff04c6003c015830911d20e3401d94ed0e221c7c8e6846109320dec1aa86b70e2253c404583a3029d00ee01f816904c6003c01588e9071a0c2427f9045007653b435b807f06aa1c7c1df849880771a44131803f001e02ec015c735007600aa01fc01f01d6022c035803f134a01a427c805b1ace015cb3a405b807e143c094403f934a01a407584f904c6103400f83a700ce016c2e0803f01161624320885f0fe21dc406b80f101e601f401a80af0eb244a435c8057010a1dcc6e5856d220900fe02e84f90a1e03ac092803f012d0176287805280b713e44d280eb09ca098c00783e7097e016c174850f00d2031c045405b934a01a404580eb0b121394131800f07ce12fc27c80a900af49cc3b9403b8d360cb2014c00d0051007625884bf07c10026004801d003e001401d8057043a01740778253001a022c04f81a3010e016c0f5409f803a007c002803b00ae002402e80ef00d2027c21082fd001a022c19984f90bba07ac1a9837704fa126204fc08b003a007c002813f0076015c10e800900ba0ccc00684f9013e068c2ee815706a653b413e830a813f002400e801f000a00ec02b805d01de094c006800f010e04dc02dc05b02ce038a047c05b00f1017603480c30642022c21983ab0eda01ac2c4892101ad00760048057043a04fc006801d01ee0d0c2b08565034638ec8b4401d8012015c10e803b027e001400f800f001a017427c80690116028404f86dd00b60074a0981a324e217ec271842302ce023c071409f80d202840458353026d01760048057043a04fc002800f001a036401284030172045a004c00500d2007c0078009086610b42108435009b181c10185428013015c113800f001213f4026820b00ba53b493987d480bb003c004820b007604fc00684fd01160c2c36e404d800a01a4007856100990026002805d0e6a015c10e800d0076003c004801d0191017600781f280af003c02b805d013e0982046d001204606d4850405d80ae0014034801f001e017409f80cd000a039402b803b001e003409694ed01162044184808c825b0034007803b019a0014072812d00d10236034828504d2023439a83f8825b022c03a811b8b120a12072c4ff0ab60d4ca19877308ba49ca066c00f013e04b2064c003036e022a04fc057000a01a400f800f00bb10cc2108435064a150a02bc03b027e0014034800f001a13e402e827b08120d5c4388619080e0c94b20850d098a0e7c1a180f703ee0c2c066915b00ae022a02ec09f001e01740b5409f80ba13e401d800500d2007c007800d013e08fc0fd81f901160b3c22c8003019206cc30640c99e0a0394761409f813e0174002801f001e57fc081811b2da6028a04fc08b05da003c02e800d021e003c09f805d001a00ec0db8003000a01a404f82cf0b8203240da817c8193407432081b10619027e1a99433038a01e202ec00f000a01a400f8433064a13e401d80a100161394145812f009607640fd821b03f201641f282ef097e032404f404b847e056c11b403b800a01a400f800f0446088401d8433064a012c02c805d2d76056e0348421001604bcbb495ff052101760a18068809708641108175027e012c2bf81ad02b5012e11082190446003c0028069003e00ec219832502ea04fc02e815d0096156c40c8185035221220aec43302ea0d3c42482590666028202ec17500ba0ddc0adc8492296061201dc13f000a01a4007803b041e055c02f8353059d055e007812d80060034045810f037a03ea026c55b059d00ee09f800f0076017c0ab403b8446007c007803b05b2048401b403b8446003c0068219034605d409f803b07ae0f1c0ab805d06ee022424c84bb097a511cb68403b801e055c09f800d0432068c2b083490446003c192822102ea0014034801f011a17c4a9d952f0b6622ec037804d03e6043c0c48151007611bc096415784460b6400f413f80861cfa09bc1b7000503362b0856505a10236060801c80c31abc00c400f81160034007837f070207fa028c05904420612026c0f90206291405e401ba16a0162008c223044224e2007c00f003600340b48051009a04dc1a1834707a214bc00881a2809b013439f40518036014419f815280a3006c0a98137001e006c0b4800d07a2068c0bb8011800a) (ReplayFast.packedGroup 6 0x49e4403b8002455a01ac5c5075d00ce21483ae806310b41d7402f886a0eba016c001029100ae31d83ae80530004277402388660eba010c00101f1007631f83ae802f19041d7401580020c3a009c0010c2100361d78001086610b421a860701f20284006840d02ce1844009830f004a13ec24c84bf01960682009c3af000210cc21684350c0e0754050400d80020ebc216840d086a10cc05086070a2612cc0d0822b0159002e36286bd0189002626084c30055001679380ec800300041318015005200cc002800129d600240908019001a002c00a82630432004c0d183a90bda177444b81008027001400494ed001a01d403b84f9002a098c0108089061500260068263001600041418009044a066a006c005000253ac1d7800b003e003409a808a801b00341d7801f0866001400094eb02420064017812b0026010c0274013801a001400094eb024200641d7801f086600bc095828f0ce253b427c801504c60f8c00e88a10f36008c045400d8002005400b4005801a01b400683af0062000400f8005005a098411a8012800b00c41d78005006a0054131800100123ef438f40358c5a004a011c3af003e10cc00580010235004e00683af0002007c0a18260801b0ebc131800b006213fc0098023001a002411582250452022c49c8035000a23a431482bf029d008e01a8031000200547de826307c60f040098005061203cc115802325d900d600080688027098c00a8013000200a2009c2630016000400f801301924e7c0458041014a051a009c00b0002007c1d78225011601040468013014a050a016c71500090056131820f002a020c0168263040e0894019c08b0016075a016c00100160b3a010c22b001100561d78263041e081c05a800b0002007c045801502860984010802d11460894046402d84c6002c0188001000a0c24167820b044a08ac40486dd02ca0ddc011c4b700a1008600f81430016000403940158002007c1cc80df002610cc03c8ff280270004150400b8116000400f83af002a002c07f84350026008a005c015075e007c010843301de002a010c0010026008200ac01300020054010c0fb0006008408781bd01150056018801f075e004c00083a7086a1084219802d002a00140a1862d009900560098001003e0054010808b013207ac1118034802b1394000828b075e007c2198421002a004c04595ff0066072c101823b01ba0cba019c2912ed20ada016c00120ba001a011c0fb000600840de810e80270ebc000801f00260abc00f83af0026000482e806d005a051a009c031075e000400f8021002610cc02c86af025653b400c8023024253ac0728f2104c1004e1d78031006600041a983790026007424c401384c6008400a80b30d5e53b400980d107ea04aa01ac2d901ea033a019c4f909fa0012010c0011dda005e1318028802b0ebc000801f00a610cc131805f009615d400b801509fe00ec019802d023a130403f4015809615d4010862504c6000400f8053086600941cc93bf015e02dc00a402180a6098c02f804b002e15d400f84330002018c01a85290a760e6c0a184f909ca07841f283df0d5e02ec01080b3016a50cc1ba8499044a019200bc01f0866000427e803d002e042c0bc807d0056130c263803f077202fc45e833507c1012e000801f00a610cc101805f04c6108421a83a7009a0bf427c84e500120154042804b046e08fc2bc805100b600aa028c001098e029c10783e080970024000801f0866080c2f68615014e0144025408584c6017c0048001010a17b430a80a7044e00aa042c01f00a610cc02f84210002080c17e83a7086a013427c84e500aa0086029801f08420bf4131843306fa016c11b80cd0042038a02ac03b0066131402a835b06fa021202fc26300f5014e1318053040e016413a812a80b3000402c81f280a70004014805f00a60166357831d01f5014e029805f025600c4a4c80010bba155c35794ed011e021c02c801d24e501a6272828a80bf00040f94059914215d4004405380020f8c006807b034500c6060800100620c7c13180290346087c00440018002098c04580b5003e081c02c80eb00d6017c0298079020d014e045806b020e13e4029913680bf022c287836300be0b3202cc3af00d2000413180b5003e041403c806701160264206858900b25aa42fe81e30c7d0416034800104c6081c0fc80b5016601d41bd810502ea088408c802702d2034c07e8124820b022c1a881d680d300041318031040e02d40598105003e044c0348117000d046600881ba822f022c002949b022e09241a7814f024e05d411083dc822f0d54a768129093205a423184c303a1044e045806b075e01641b1800511d205a4083410584c6003a02bc63100ad018e3188062809718c402540958552025202cc6310719005600a805881ef18c422840f38c620542072c63104fd005e00b805880d3077c034400b8c62002a06cc631027900ce019805881af0aa410240d18552096a066c8d900b103261208068818f0a3402c40bf8652016205dc631020902e631882e8815f0be402c40ab8c62048a010c02100b102a635d8058800f18c4003409f8552044a04bd43700b1024e0498058811f095402c408790a60162042c84d00b101fe31890ea80fb09bc02c4071a33a016202ed2a300b1016e40c805880ab1b5c02c40498d9a))) (q (q (ReplayFast.packedGroup 5 0x640378263005209d400e805f002200b4003801280530064037800301160034151812b08de0164aff80292ed21b0417780630eed00a60458027801a0a8c06d812a803b57fc4758318801b000c00687ec8033000c0458a0702560a8ca76872f09ce13e426c8e0124ea1a5c34682b4802300fc17891b8800f0094058816c800700dc0b4808b003a000c013802f09fe04840038011093201f407d849f06f500466fc8039002236e40da8dc8800f023c00386af00ca00e400c400780a6419a001c027005e00dc0b4801d00060004046837d06b60214012800709fe1abca7684990962118402388e901cd000e04584ff000601ac0148389024e00ec6fa81108053022c093800300d60d3ca768044803b022c013802f003a160c0e181bf005202340c84029811600740e1809b0b0600dc151812b29da05a4013802f04c6048403b807502b200a400788f900f220bc3ed8e5d23c603c2014ce6d0d6e1ae40348079010e19dc34d8825070e01bc0738029231e46fc027401d806e022c151812b02d213fc013802f04c600f40338121003a39b413b806900f22094417918f1cba03c406180610932015c35b86770d3601748df806e80af015c1bc406180c2386a00ec067005e0214000800f06f623e403c882f1052397442d80f1003a030c2fe827b093100f601b808b054604ac0b48127022a1c3201bc027005e00dc0008085004a13ec092812902020d4435b93470931009e049803d0aa201b40428001011a0dec03b80750106009c0ca8263007a01b4046800100ee154403a80930106009c0ed808b045208940698e5528221ada041d60b024a03f4170812a80db024c03680830aa205841304093807a05a418186b70d720a6c14f86710446089414c8f7f0d36039a01ec06d010600f401b800106a204a201ec06d01260df41ad816909fe020c2a880990242028424a845d08c200f42a08389010a038429140a1814201b4049816909fe0d5424c40a180da020c0b484ff01260264090855107720116181829b053e03f411188a5008a0b6204cc12706a20de40308498812705a427f808b0106000446a8121011e015c030ce2100720182047c55d0ab20062046c00104c6021400780250491015e02b83ae811312b41d740018002054a043c001032502161d7800101ed020e06c83ae80ff169c1d7407d8cb20eba03cc001088101ce0a083ae80db0004303406980025bc2032c0b9075d018e00080ab075d017e89283ae80b7104c1d740598002199a02ac743075d001e00383ae80a70004457405188d60eba027c0010125013695983ae809722641d74043911a0eba020d027075d00fea6283ae807b) (ReplayFast.packedGroup 4 0x216c00780a30606038400280012ea9003e0068009002e03fc26889b91046209c49088250b2a127c00581030066004413186c50e0a13d404f813327ee0244247800f264600540764017801a004400f8009002e043400c81030212051439792e50d721ad404580ed039202c200cc0431305005e8ca801180121c1400880e7002e23aca6680a2802f0034037887300a90046006806f09ba00d400486c5002e004408694cd10e6451c35a4011801a005c00486c50a2e052c076801110e621f402d8817020602c4942812480230044006401781fe0034039806e802b0034a9695d300a1002e00684d107260102004c00900de002c06380e88013003436c8009003d004e000809d0109002e005810900260124273872f034e085c1ae868d056a08dc4a64013801a007c037800980aa003403786bd006a00c4439887b00b6216c08182370116098c03d80170012026c04e401180aa01ba005c00d01fe01fc41181690016025c0084005801a03fc019800500260bb40b282f50b82022c04d802a80275d8c02e4005801a19dc34c80048023016c081400d80060082003d5ff0179000e00f808b000657fc00c806f000e008c04d800d004e5da40258014801b57fc006807100260c6401a801710ae463c02a400d809623ac009400781160034151812b0006)) (q (ReplayFast.packedGroup 3 0x564c260801304c1002e006803307d602141304009801a000405e8009006a0352004c009000e03fc0408088800f00040034009800202f4aff800d001601bc07f807f104620944148803231e216c0b480ff000202f4474800d0066137400080bd020600241c980a911da1ada005c001017a1c84000927d017900260068001017a04242c1837d06b6013440e85fd2635001600680ff0066000405e88051006463c411933101da05c401f806e8003003438280090d8a005c07f84d10002028c04a80d7232d0006004801701fe002c0818001004a13ecaa682c480030034004801701fe002c08184d1002226e44118829234a) (ReplayFast.packedGroup 1 0xc006800701fe002400080bd060a002c051801b2eda23a40b180050bfa5984081400b801a001c0a680ff0066000405e800b0206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41511 : (runProg 6 (evenMask 217) (s41511,get4 s41511 0) p41511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h72 h76 h78 h84 h87 h88 h91 h92 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s41511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7478 u64 64),(R u1 Z3 1)⟩,⟨Z1129,(R Z4802 u72 72),Z1129,Z1129⟩,⟨Z2041,(R Z5413 u84 84),Z2041,Z2041⟩,⟨Z2792,(R (R Z6566 u64 64) u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R Z7784 u30 30),(R u1 Z201 1)⟩,⟨Z1341,(R (R Z5075 u78 78) u84 84),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z5626,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2964,Z6863,Z2964,Z2964⟩⟩,⟨⟨(R Z455 u75 75),Z4236,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1614,(R Z5176 u78 78),Z1614,Z1614⟩,⟨Z2435,(R Z5774 u96 96),Z2435,Z2435⟩,⟨Z3209,Z7076,Z3209,Z3209⟩⟩,⟨⟨Z904,Z4616,Z904,Z904⟩,⟨Z1876,Z5283,Z1876,Z1876⟩,⟨(R Z2626 u123 123),Z6118,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3456,(R (R Z7344 u16 16) u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7554,(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4854 u72 72),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2059,Z5458,Z2059,Z2059⟩,⟨Z2827,(R Z6670 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z261,(R (R Z4012 u72 72) u96 96),(R Z7836 u64 64),Z261⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),(R Z5095 u78 78),(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u45 Z2299 45),(R Z5708 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2988 124),(R Z6918 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z602 76),Z4350,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1731,(R Z5199 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z5803,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u124 Z3291 124),(R Z7183 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4676,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1931 109),Z5306,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),(R Z6270 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3505,(R (R Z7368 u16 16) u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R Z7697 u30 30),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4875 u72 72),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2081,Z5482,Z2081,Z2081⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6774 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4130 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1499,(R (R Z5138 u78 78) u96 96),Z1499,Z1499⟩,⟨(R u109 Z2323 109),Z5731,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3115 45),(R Z6950 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4514 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1778,Z5220,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z5833,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z7259 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z1005,(R (R Z4755 u72 72) u78 78),Z1005,Z1005⟩,⟨Z1969,(R Z5350 u84 84),Z1969,Z1969⟩,⟨Z2734,Z6342,Z2734,Z2734⟩,⟨Z3581,Z7405,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R (R Z7753 u64 64) u92 92),(R u65 Z127 65)⟩,⟨Z1309,(R Z4900 u72 72),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5601,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2884 88),Z6812,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4186 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5156 u78 78) u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2339 45),(R Z5755 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7005 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z773 u75 75),(R Z4558 u96 96),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1850,Z5262,Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z5978,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,(R Z7304 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z1077,(R Z4775 u72 72),Z1077,Z1077⟩,⟨Z1991,(R (R Z5381 u84 84) u96 96),Z1991,Z1991⟩,⟨Z2772,(R Z6446 u64 64),Z2772,Z2772⟩,⟨Z3633,(R Z7448 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z7485 u64 64),(R u1 Z8 1)⟩,⟨(R u88 Z1134 88),(R Z4812 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,(R Z5433 u96 96),Z2047,Z2047⟩,⟨Z2804,(R Z6586 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R Z7788 u30 30),(R u65 Z225 65)⟩,⟨Z1351,(R (R Z5080 u78 78) u84 84),Z1351,Z1351⟩,⟨(R u43 Z2217 43),Z5634,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2971,Z6872,Z2971,Z2971⟩⟩,⟨⟨Z476,Z4250,Z476,Z476⟩,⟨(R u87 Z1618 87),(R Z5181 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5779 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7139 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z908,Z4627,Z908,Z908⟩,⟨(R Z1885 u108 108),Z5288,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2647,Z6182,Z2647,Z2647⟩,⟨Z3464,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7578 u92 92),Z35⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4860 u72 72) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2063,(R Z5464 u96 96),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z6722 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z268,(R Z4027 u72 72),Z268,Z268⟩,⟨Z1466,(R Z5100 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z5712 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2997,(R Z6925 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4425,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1752,(R Z5203 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z5810,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3296 124),(R Z7193 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4708,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1947,(R Z5314 u84 84),Z1947,Z1947⟩,⟨(R u49 Z2688 49),(R Z6280 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3519,(R Z7379 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R (R Z7704 u30 30) u64 64),(R u65 Z68 65)⟩,⟨(R Z1276 u27 27),(R Z4879 u72 72),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2089,Z5494,Z2089,Z2089⟩,⟨Z2872,(R Z6784 u30 30),Z2872,Z2872⟩⟩,⟨⟨Z309,(R (R Z4150 u78 78) u96 96),Z309,Z309⟩,⟨Z1507,(R Z5142 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z5738,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R Z6970 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4530,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1782,Z5238,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z5841,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z7264 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z1012 u24 24),(R (R Z4760 u72 72) u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1976,(R Z5367 u84 84),Z1976,Z1976⟩,⟨Z2750,(R Z6362 u92 92),Z2750,Z2750⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z153,Z3848,(R (R Z7765 u64 64) u92 92),Z153⟩,⟨Z1316,(R Z5060 u78 78),Z1316,Z1316⟩,⟨Z2176,Z5606,Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z6840 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨(R Z1570 u78 78),(R Z5160 u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2360 109),(R Z5760 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3186,Z7010,Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4564 u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1859,Z5267,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6034,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3392,(R (R Z7311 u16 16) u30 30),Z3392,Z3392⟩⟩,⟨⟨Z1095,(R Z4782 u72 72),Z1095,Z1095⟩,⟨Z1995,(R Z5395 u84 84),Z1995,Z1995⟩,⟨Z2777,Z6526,Z2777,Z2777⟩,⟨Z3641,(R Z7453 u30 30),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7526 u92 92),(R u65 Z21 65)⟩,⟨Z1138,(R Z4833 u72 72),Z1138,Z1138⟩,⟨Z2051,Z5438,Z2051,Z2051⟩,⟨Z2815,(R (R Z6600 u30 30) u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u72 72) u78 78),(R Z7792 u30 30),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),(R (R Z5084 u78 78) u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2223 43),Z5639,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2976 124),(R Z6877 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4272 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5186 u78 78),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2482 u108 108),(R Z5785 u96 96),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3239,Z7159,Z3239,Z3239⟩⟩,⟨⟨Z929,Z4645,Z929,Z929⟩,⟨Z1890,Z5293,Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z6236 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3489,(R (R Z7360 u16 16) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7595 u92 92),(R u1 Z40 1)⟩,⟨(R u87 Z1187 87),(R (R Z4864 u72 72) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2067,(R Z5468 u96 96),Z2067,Z2067⟩,⟨Z2840,Z6740,Z2840,Z2840⟩⟩,⟨⟨Z273,(R Z4036 u72 72),Z273,Z273⟩,⟨(R Z1491 u30 30),(R Z5118 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3099 u108 108) u123 123) 124),(R Z6930 u16 16),(R u124 (R (R Z3099 u108 108) u123 123) 124),(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4432 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,Z5209,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z5818,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3304,(R Z7239 u30 30),Z3304,Z3304⟩⟩,⟨⟨Z991,Z4718,Z991,Z991⟩,⟨Z1956,(R Z5319 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3531,(R (R Z7387 u16 16) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R Z7736 u30 30) u92 92),Z87⟩,⟨(R u91 Z1284 91),(R Z4885 u72 72),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2099 u72 72),Z5501,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u88 Z2876 88),(R Z6792 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4164 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1515,(R Z5147 u78 78),Z1515,Z1515⟩,⟨(R u45 Z2331 45),Z5743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R (R Z6992 u30 30) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4540,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z5242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z5852,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7296 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4764 u72 72) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1982,(R Z5372 u84 84),Z1982,Z1982⟩,⟨Z2759,(R Z6414 u30 30),Z2759,Z2759⟩,⟨Z3614,Z7421,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R Z7774 u30 30),Z164⟩,⟨Z1323,(R Z5065 u78 78),Z1323,Z1323⟩,⟨Z2200,(R Z5610 u96 96),Z2200,Z2200⟩,⟨(R u113 Z2928 113),(R Z6849 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4214 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1576,(R Z5165 u78 78),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5764 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3199,Z7023,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4572 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5271 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6066 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,(R (R Z7322 u16 16) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z1114,(R (R (R Z4789 u72 72) u84 84) u96 96),Z1114,Z1114⟩,⟨Z2018,(R Z5402 u84 84),Z2018,Z2018⟩,⟨Z2781,(R Z6538 u92 92),Z2781,Z2781⟩,⟨Z3658,(R Z7458 u30 30),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R Z7535 u30 30),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4850 u72 72),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2055,(R Z5454 u96 96),Z2055,Z2055⟩,⟨(R u87 Z2820 87),(R Z6650 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z247,(R Z3992 u72 72),Z7804,Z247⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5091 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),Z5646,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,⟨(R u124 Z2984 124),Z6898,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4318,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5193 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),Z5792,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u123 123),(R Z7175 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z933 u84 84),Z4656,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1918 109),Z5301,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2662 124),(R (R Z6256 u16 16) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3496,(R (R Z7364 u16 16) u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R Z7604 u30 30) u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z1192 87),(R Z4869 u72 72),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,Z5475,Z2076,Z2076⟩,⟨Z2852,(R Z6764 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4048 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1495,(R Z5122 u78 78),Z1495,Z1495⟩,⟨(R u109 Z2319 109),Z5725,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R Z6937 u30 30),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4464,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,Z5214,Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z5826,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z7249 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z998,Z4732,Z998,Z998⟩,⟨Z1965,(R Z5323 u84 84),Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R Z6310 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3564,(R Z7393 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R (R (R Z7740 u30 30) u64 64) u92 92),(R u1 Z100 1)⟩,⟨(R u91 Z1293 91),(R Z4893 u72 72),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5508,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2880,Z6801,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z342 87),(R Z4174 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1550,(R (R Z5151 u78 78) u96 96),Z1550,Z1550⟩,⟨(R u45 Z2335 45),Z5749,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7001 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z752,Z4551,Z752,Z752⟩,⟨(R u107 Z1828 107),(R Z5258 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z5862,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,(R Z7300 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z1070 87),(R Z4769 u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1987,(R (R Z5376 u84 84) u96 96),Z1987,Z1987⟩,⟨Z2768,Z6430,Z2768,Z2768⟩,⟨Z3618,Z7442,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3876,(R Z7778 u30 30),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1332 u30 30),(R Z5069 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R Z2204 u108 108),(R Z5615 u96 96),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2952,(R Z6854 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z414 1),Z4228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1610 91),(R Z5170 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5769 u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3205,(R Z7053 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4586 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R Z5276 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3451,(R Z7328 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u88 Z1124 88),(R (R Z4794 u72 72) u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2028,(R Z5407 u84 84),Z2028,Z2028⟩,⟨Z2785,(R Z6550 u92 92),Z2785,Z2785⟩,⟨Z3671,Z7474,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7479,(R u1 Z4 1)⟩,⟨Z1131,(R (R Z4803 u72 72) u96 96),Z1131,Z1131⟩,⟨Z2043,(R Z5414 u84 84),Z2043,Z2043⟩,⟨Z2793,(R (R Z6568 u64 64) u92 92),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R Z7785 u30 30),(R u1 Z206 1)⟩,⟨Z1342,(R (R Z5077 u78 78) u84 84),Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z5630,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2965,Z6869,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5177 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R Z2456 u64 64),(R Z5775 u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3210,(R Z7081 u64 64),Z3210,Z3210⟩⟩,⟨⟨Z905,Z4624,Z905,Z905⟩,⟨Z1879,Z5284,Z1879,Z1879⟩,⟨Z2628,(R Z6130 u92 92),Z2628,Z2628⟩,⟨Z3458,(R Z7348 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7556 u64 64),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4857 u72 72),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2060,Z5459,Z2060,Z2060⟩,⟨(R u87 Z2828 87),Z6694,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z262,(R Z4020 u72 72),(R Z7839 u64 64),Z262⟩,⟨Z1424,(R Z5096 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R Z5709 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R Z6919 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4362,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1742,(R Z5200 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z5805,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3292,(R Z7184 u16 16),Z3292,Z3292⟩⟩,⟨⟨(R Z959 u23 23),Z4680,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1936 109),Z5308,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z6272 u16 16),Z2681,Z2681⟩,⟨Z3506,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R Z7701 u30 30),(R u65 Z65 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R Z4876 u72 72),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z2083,Z5486,Z2083,Z2083⟩,⟨Z2867,(R Z6775 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z300,(R Z4132 u78 78),Z300,Z300⟩,⟨Z1500,(R Z5139 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5732,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),Z6953,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4516 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,Z5221,Z1779,Z1779⟩,⟨Z2522,Z5837,Z2522,Z2522⟩,⟨Z3326,(R Z7260 u30 30),Z3326,Z3326⟩⟩,⟨⟨Z1009,(R (R Z4757 u72 72) u78 78),Z1009,Z1009⟩,⟨Z1970,(R Z5351 u84 84),Z1970,Z1970⟩,⟨Z2745,Z6344,Z2745,Z2745⟩,⟨Z3583,Z7406,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R Z7754 u92 92),(R u65 Z130 65)⟩,⟨Z1310,(R Z4903 u72 72),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5602,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2885 88),Z6833,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4188 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1567 u96 96),(R Z5157 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2356 109),(R Z5756 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3183 u30 30),(R Z7006 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z775 u75 75),(R Z4559 u96 96),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1853,Z5263,Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,(R Z7305 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u87 Z1082 87),(R Z4778 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1992,(R Z5388 u84 84),Z1992,Z1992⟩,⟨Z2774,(R Z6494 u92 92),Z2774,Z2774⟩,⟨Z3635,(R Z7449 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R Z7488 u64 64),(R u1 Z18 1)⟩,⟨(R u88 Z1135 88),(R Z4827 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2048,Z5434,Z2048,Z2048⟩,⟨Z2808,(R Z6588 u30 30),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7789 u30 30),(R u65 Z226 65)⟩,⟨Z1352,(R (R Z5081 u78 78) u84 84),Z1352,Z1352⟩,⟨(R u43 Z2218 43),Z5636,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2972 u60 60),(R Z6873 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z477,Z4252,Z477,Z477⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5182 u78 78),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5781 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7141 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z926,Z4628,Z926,Z926⟩,⟨(R Z1887 u108 108),Z5290,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2649 u60 60),(R Z6198 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3465,(R (R Z7354 u16 16) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7586,(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4861 u72 72) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2064,(R Z5465 u96 96),Z2064,Z2064⟩,⟨(R u87 Z2832 87),Z6723,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z269,(R Z4028 u72 72),Z269,Z269⟩,⟨Z1477,(R Z5101 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R Z5713 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R Z6927 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4427,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1754,(R Z5204 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z5813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,Z7200,Z3298,Z3298⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4714,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1949,(R Z5316 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R Z6286 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3521,(R Z7383 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,Z7728,(R u65 Z69 65)⟩,⟨(R Z1278 u27 27),(R Z4882 u72 72),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2092,Z5497,Z2092,Z2092⟩,⟨(R u88 Z2873 88),Z6787,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z315,(R (R Z4152 u78 78) u96 96),Z315,Z315⟩,⟨Z1509,(R Z5143 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2328 109),Z5739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R Z6982 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4532,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,Z5239,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5842,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7292 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4761 u72 72) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1979,(R Z5368 u84 84),Z1979,Z1979⟩,⟨Z2754,(R Z6398 u64 64),Z2754,Z2754⟩,⟨Z3595,(R Z7413 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R (R Z7768 u64 64) u92 92),Z160⟩,⟨Z1317,(R Z5062 u78 78),Z1317,Z1317⟩,⟨Z2177,Z5607,Z2177,Z2177⟩,⟨(R u49 Z2908 49),(R Z6842 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z366,Z4203,Z366,Z366⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5161 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2361 109),(R Z5761 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3188,(R Z7015 u64 64),Z3188,Z3188⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,(R Z5268 u96 96),Z1860,Z1860⟩,⟨Z2574,Z6050,Z2574,Z2574⟩,⟨Z3393,(R Z7314 u16 16),Z3393,Z3393⟩⟩,⟨⟨Z1101,(R Z4783 u72 72),Z1101,Z1101⟩,⟨Z1996,(R Z5396 u84 84),Z1996,Z1996⟩,⟨Z2778,Z6528,Z2778,Z2778⟩,⟨Z3652,(R Z7455 u30 30),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R (R Z7530 u64 64) u92 92),(R u65 Z22 65)⟩,⟨Z1140,(R Z4836 u72 72),Z1140,Z1140⟩,⟨Z2052,Z5439,Z2052,Z2052⟩,⟨(R u87 Z2817 87),Z6606,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u72 72),(R (R Z7793 u30 30) u64 64),(R u65 Z233 65)⟩,⟨(R Z1356 u92 92),(R (R Z5086 u78 78) u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2224 43),Z5642,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2978,(R Z6892 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4274 u84 84) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5188 u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2483 u108 108),(R Z5788 u96 96),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3241,Z7160,Z3241,Z3241⟩⟩,⟨⟨(R Z930 u84 84),Z4647,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z1892 45),Z5297,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u60 60),(R Z6242 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3491,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7597 u30 30),(R u1 Z41 1)⟩,⟨(R u87 Z1189 87),(R (R Z4866 u72 72) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2068,(R Z5469 u96 96),Z2068,Z2068⟩,⟨Z2841,Z6742,Z2841,Z2841⟩⟩,⟨⟨Z283,(R Z4042 u72 72),Z283,Z283⟩,⟨Z1492,(R Z5119 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R (R Z6931 u16 16) u64 64),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4444,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1769,Z5211,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z5819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3307 124),Z7246,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z992,Z4719,Z992,Z992⟩,⟨Z1959,(R Z5320 u84 84),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z6298,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3553,(R Z7388 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R (R Z7737 u30 30) u92 92),Z88⟩,⟨Z1286,(R Z4889 u72 72),Z1286,Z1286⟩,⟨(R Z2100 u72 72),Z5502,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2877,(R Z6796 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z326 u23 23),(R Z4166 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1516,(R (R Z5148 u78 78) u96 96),Z1516,Z1516⟩,⟨(R u45 Z2332 45),Z5745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),(R Z6997 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4546,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),Z5243,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z5855,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R (R Z7297 u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z4766 u72 72) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,(R (R Z5373 u84 84) u96 96),Z1984,Z1984⟩,⟨Z2762,Z6418,Z2762,Z2762⟩,⟨Z3615,(R Z7434 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R (R Z7775 u30 30) u64 64),(R Z165 u12 12)⟩,⟨Z1327,(R Z5066 u78 78),Z1327,Z1327⟩,⟨Z2201,(R Z5611 u96 96),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z6850 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4216 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1582,(R Z5166 u78 78),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5766 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3200,Z7024,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4574 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R Z5272 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6074,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,(R (R Z7323 u16 16) u30 30),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R (R Z4791 u72 72) u84 84),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2020,(R Z5403 u84 84),Z2020,Z2020⟩,⟨Z2782,(R Z6540 u92 92),Z2782,Z2782⟩,⟨Z3665,(R Z7459 u30 30),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7538 u30 30) u64 64),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4851 u72 72),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2056,Z5455,Z2056,Z2056⟩,⟨Z2821,Z6654,Z2821,Z2821⟩⟩,⟨⟨Z249,(R Z4000 u72 72),(R Z7807 u64 64),Z249⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R Z5092 u78 78) u96 96),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R u43 Z2243 43),Z5648,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2985 124),(R Z6901 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4329 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z5796,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3261,(R Z7177 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z934,Z4668,Z934,Z934⟩,⟨(R u109 Z1924 109),Z5302,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2665 124),(R (R Z6258 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3498,(R (R Z7365 u16 16) u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R (R Z7688 u30 30) u92 92),(R u1 Z45 1)⟩,⟨(R u87 Z1193 87),(R Z4870 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,Z5476,Z2077,Z2077⟩,⟨(R Z2861 u64 64),(R Z6766 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4122 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1496,(R Z5123 u78 78),Z1496,Z1496⟩,⟨(R u109 Z2320 109),Z5726,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z6940,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z663 109),Z4465,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1773,Z5216,Z1773,Z1773⟩,⟨(R u113 Z2517 113),Z5827,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7255 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z999,(R (R Z4751 u72 72) u78 78),Z999,Z999⟩,⟨Z1966,(R Z5325 u84 84),Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z6312 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3566,(R (R Z7394 u16 16) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7742 u92 92),(R u65 Z115 65)⟩,⟨(R u91 Z1296 91),(R Z4894 u72 72),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5598 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2881 88),Z6802,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4176 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1552,(R (R Z5152 u78 78) u96 96),Z1552,Z1552⟩,⟨(R u45 Z2336 45),Z5752,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),(R Z7002 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z753,Z4552,Z753,Z753⟩,⟨Z1833,Z5259,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z5865,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3378,(R Z7301 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4771 u72 72),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,(R (R Z5377 u84 84) u96 96),Z1988,Z1988⟩,⟨Z2769,Z6434,Z2769,Z2769⟩,⟨Z3619,(R Z7443 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3877,(R (R Z7781 u30 30) u64 64),Z194⟩,⟨Z1338,(R Z5071 u78 78),Z1338,Z1338⟩,⟨(R Z2205 u108 108),(R Z5616 u96 96),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2953,(R (R Z6855 u30 30) u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z437 65),Z4230,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1611 91),(R Z5171 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5770 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3206,(R (R Z7059 u16 16) u30 30),Z3206,Z3206⟩⟩,⟨⟨Z883,(R Z4588 u96 96),Z883,Z883⟩,⟨Z1870,Z5279,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z6097 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z7330 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z4795 u72 72) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2032,(R Z5408 u84 84),Z2032,Z2032⟩,⟨Z2786,(R Z6554 u92 92),Z2786,Z2786⟩,⟨Z3672,Z7475,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,Z7480,(R u1 Z5 1)⟩,⟨(R u88 Z1132 88),(R Z4807 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2044,(R Z5417 u84 84),Z2044,Z2044⟩,⟨Z2795,(R Z6574 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R (R Z7786 u30 30) u64 64),(R u1 Z213 1)⟩,⟨Z1343,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z5631,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2968 u60 60),Z6870,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z466,Z4246,Z466,Z466⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5178 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R Z2457 u16 16),(R Z5777 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩,⟨⟨Z906,Z4625,Z906,Z906⟩,⟨Z1882,Z5286,Z1882,Z1882⟩,⟨Z2635,(R Z6132 u92 92),Z2635,Z2635⟩,⟨Z3460,(R Z7351 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7557,(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4858 u72 72),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2061,Z5462,Z2061,Z2061⟩,⟨(R u87 Z2829 87),(R Z6698 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z263,(R Z4025 u72 72),(R Z7841 u64 64),Z263⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z5097 u78 78),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2301 45),(R Z5710 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,(R Z6921 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z4364,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1745,(R Z5201 u84 84),Z1745,Z1745⟩,⟨(R u49 Z2505 49),Z5806,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3293,Z7191,Z3293,Z3293⟩⟩,⟨⟨(R Z960 u27 27),Z4692,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,Z5309,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z6276 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3510,(R Z7374 u16 16),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R Z7702 u30 30),(R u65 Z66 65)⟩,⟨Z1254,(R Z4877 u72 72),Z1254,Z1254⟩,⟨Z2086,Z5487,Z2086,Z2086⟩,⟨(R u88 Z2870 88),Z6779,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z302,(R Z4146 u78 78),Z302,Z302⟩,⟨Z1503,(R Z5140 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z5736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),(R Z6961 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4520,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1780,Z5236,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z5838,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R Z7261 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z4758 u72 72) u78 78) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1973,(R (R Z5363 u84 84) u96 96),Z1973,Z1973⟩,⟨Z2748,(R Z6346 u64 64),Z2748,Z2748⟩,⟨Z3585,Z7408,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3842,(R Z7755 u92 92),(R Z139 u75 75)⟩,⟨Z1311,(R (R Z5057 u78 78) u84 84),Z1311,Z1311⟩,⟨Z2155,Z5603,Z2155,Z2155⟩,⟨(R u88 Z2886 88),Z6837,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z354,(R Z4192 u84 84),Z354,Z354⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5158 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2357 109),(R Z5757 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7007 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z776 u75 75),(R Z4560 u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1856,Z5264,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3388,(R (R Z7306 u16 16) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4779 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1993,(R Z5389 u84 84),Z1993,Z1993⟩,⟨Z2775,(R Z6496 u92 92),Z2775,Z2775⟩,⟨Z3637,(R Z7451 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R (R Z7522 u30 30) u92 92),(R u65 Z19 65)⟩,⟨(R u88 Z1136 88),(R (R Z4828 u72 72) u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2049,Z5435,Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R Z6594 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R (R Z7790 u30 30) u64 64),(R u65 Z227 65)⟩,⟨Z1353,(R (R Z5082 u78 78) u84 84),Z1353,Z1353⟩,⟨(R u43 Z2221 43),Z5637,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2973 124),Z6874,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z478,(R Z4254 u84 84),Z478,Z478⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5183 u78 78),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨Z2477,(R Z5782 u96 96),Z2477,Z2477⟩,⟨(R Z3236 u64 64),(R (R Z7144 u30 30) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z927,Z4636,Z927,Z927⟩,⟨(R Z1888 u108 108),Z5291,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R Z2650 u60 60),Z6218,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3467,(R (R Z7356 u16 16) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7588 u30 30) u92 92),(R u1 Z38 1)⟩,⟨(R u87 Z1185 87),(R (R Z4862 u72 72) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2065,(R Z5466 u96 96),Z2065,Z2065⟩,⟨(R u87 Z2833 87),Z6725,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z270,(R Z4032 u72 72),Z270,Z270⟩,⟨(R Z1489 u30 30),(R Z5116 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),(R Z5715 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z6928 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨Z1755,(R Z5206 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z5816,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 Z3301 124),(R Z7201 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u87 Z981 87),Z4716,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1953,(R (R Z5317 u84 84) u96 96),Z1953,Z1953⟩,⟨(R u49 Z2694 49),(R Z6288 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3524,(R Z7384 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R (R Z7733 u30 30) u92 92),(R u65 Z70 65)⟩,⟨(R u91 Z1281 91),(R Z4883 u72 72),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R Z2097 u72 72),Z5498,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2874,Z6788,Z2874,Z2874⟩⟩,⟨⟨Z318,(R Z4154 u78 78),Z318,Z318⟩,⟨Z1513,(R Z5144 u78 78),Z1513,Z1513⟩,⟨Z2329,Z5741,Z2329,Z2329⟩,⟨(R u109 Z3141 109),(R Z6983 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u43 Z1789 43),Z5240,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5846,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R Z7293 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z1042,(R (R Z4762 u72 72) u78 78),Z1042,Z1042⟩,⟨Z1980,(R Z5369 u84 84),Z1980,Z1980⟩,⟨Z2756,Z6406,Z2756,Z2756⟩,⟨Z3596,(R Z7414 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3861,(R Z7770 u30 30),(R Z162 u12 12)⟩,⟨Z1321,(R (R Z5063 u78 78) u96 96),Z1321,Z1321⟩,⟨Z2178,(R Z5608 u96 96),Z2178,Z2178⟩,⟨Z2916,(R Z6843 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R Z375 u16 16),Z4204,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1572,(R Z5163 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z5762 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3191,Z7016,Z3191,Z3191⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4568 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,(R Z5269 u96 96),Z1861,Z1861⟩,⟨Z2575,Z6058,Z2575,Z2575⟩,⟨Z3394,(R Z7315 u16 16),Z3394,Z3394⟩⟩,⟨⟨Z1102,(R (R Z4784 u72 72) u84 84),Z1102,Z1102⟩,⟨Z2006,(R Z5397 u84 84),Z2006,Z2006⟩,⟨Z2779,(R Z6530 u64 64),Z2779,Z2779⟩,⟨Z3653,(R Z7456 u30 30),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7533 u30 30),(R u65 Z23 65)⟩,⟨Z1141,(R Z4837 u72 72),Z1141,Z1141⟩,⟨Z2053,Z5441,Z2053,Z2053⟩,⟨Z2818,Z6630,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3988 u72 72) u84 84),(R (R Z7795 u30 30) u64 64),(R u65 Z239 65)⟩,⟨(R Z1357 u92 92),(R (R Z5087 u78 78) u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),Z5643,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2979,Z6893,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z499 76),(R Z4296 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5189 u78 78),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2484 u108 108),Z5789,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3246,(R Z7162 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z931 u84 84),Z4648,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u45 Z1904 45),Z5298,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2654 u60 60),(R Z6244 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3493,(R (R Z7362 u16 16) u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7599 u30 30),(R u1 Z42 1)⟩,⟨(R u87 Z1190 87),(R (R Z4867 u72 72) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2069,(R Z5471 u96 96),Z2069,Z2069⟩,⟨Z2843,(R Z6755 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z292,(R Z4044 u72 72),Z292,Z292⟩,⟨Z1493,(R Z5120 u78 78),Z1493,Z1493⟩,⟨(R u109 Z2316 109),Z5723,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),Z6935,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4452,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z5212 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5823,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3314 u96 96),(R Z7247 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z993,Z4720,Z993,Z993⟩,⟨Z1962,(R Z5321 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6306,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3557,(R Z7390 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R (R Z7738 u30 30) u92 92),(R u1 Z89 1)⟩,⟨Z1287,(R Z4890 u72 72),Z1287,Z1287⟩,⟨(R Z2101 u72 72),Z5504,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2878,(R Z6797 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z340 87),(R Z4168 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1517,(R (R Z5149 u78 78) u96 96),Z1517,Z1517⟩,⟨(R u45 Z2333 45),Z5746,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3150 109),(R Z6999 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4548,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5245,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z5856,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R (R Z7298 u16 16) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z1067,(R (R Z4767 u72 72) u78 78),Z1067,Z1067⟩,⟨Z1985,(R (R Z5374 u84 84) u96 96),Z1985,Z1985⟩,⟨Z2763,Z6422,Z2763,Z2763⟩,⟨Z3616,(R Z7435 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3874,(R Z7776 u30 30),(R u76 Z176 76)⟩,⟨(R Z1328 u30 30),(R Z5067 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2202 u108 108),(R Z5612 u96 96),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2942 u123 123),(R Z6851 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z406,Z4220,Z406,Z406⟩,⟨Z1588,(R Z5167 u78 78),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5767 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3202,(R Z7026 u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4582 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z5273 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6078,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,(R Z7325 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4792 u72 72) u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2021,(R Z5404 u84 84),Z2021,Z2021⟩,⟨Z2783,(R Z6546 u92 92),Z2783,Z2783⟩,⟨Z3668,(R (R Z7460 u30 30) u64 64),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7552,(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4852 u72 72),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2057,Z5456,Z2057,Z2057⟩,⟨(R u87 Z2822 87),Z6658,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z256,(R Z4008 u72 72),(R Z7822 u64 64),Z256⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R Z5093 u78 78),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨(R u43 Z2244 43),Z5649,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2986 124),(R Z6908 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4330 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5197 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z5798,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3262 u123 123),(R (R Z7178 u16 16) u92 92),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z936,Z4672,Z936,Z936⟩,⟨(R u109 Z1925 109),Z5303,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2668 124),(R (R Z6260 u16 16) u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3500,(R (R Z7366 u16 16) u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R Z7695 u92 92),(R u65 Z62 65)⟩,⟨(R u87 Z1194 87),(R Z4871 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2078,Z5479,Z2078,Z2078⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6770 u16 16) u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4124 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1497,(R Z5125 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2321 109),Z5727,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3108 45),Z6944,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4467,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,Z5217,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z5828,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R (R Z7256 u64 64) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z1003,(R (R (R Z4752 u72 72) u78 78) u84 84),Z1003,Z1003⟩,⟨Z1967,(R Z5326 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6326,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3569,(R Z7401 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R (R Z7747 u64 64) u92 92),(R u65 Z117 65)⟩,⟨Z1305,(R Z4896 u72 72),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5599,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2882 88),Z6803,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z344,(R Z4182 u78 78),Z344,Z344⟩,⟨Z1554,(R (R Z5153 u78 78) u96 96),Z1554,Z1554⟩,⟨(R u45 Z2337 45),(R Z5753 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7003 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z758,(R Z4554 u96 96),Z758,Z758⟩,⟨Z1837,Z5260,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5868,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3380,(R Z7302 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4773 u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1989,(R (R Z5378 u84 84) u96 96),Z1989,Z1989⟩,⟨Z2770,Z6438,Z2770,Z2770⟩,⟨Z3620,(R (R Z7444 u30 30) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R Z7782 u30 30),(R u1 Z195 1)⟩,⟨Z1339,(R Z5072 u78 78),Z1339,Z1339⟩,⟨Z2206,Z5623,Z2206,Z2206⟩,⟨Z2956,Z6857,Z2956,Z2956⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1612 87),(R Z5173 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5772 u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3207,(R Z7062 u16 16),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4592,Z894,Z894⟩,⟨Z1873,Z5280,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6098 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z7331 u16 16) u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1127,(R (R Z4797 u72 72) u84 84),Z1127,Z1127⟩,⟨Z2034,(R Z5410 u84 84),Z2034,Z2034⟩,⟨Z2787,(R Z6562 u92 92),Z2787,Z2787⟩,⟨Z3674,Z7476,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,Z7483,(R u1 Z7 1)⟩,⟨(R u88 Z1133 88),(R Z4811 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2046,Z5432,Z2046,Z2046⟩,⟨Z2801,(R Z6578 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7787 u30 30),(R u65 Z221 65)⟩,⟨Z1350,(R (R Z5079 u78 78) u84 84),Z1350,Z1350⟩,⟨(R u43 Z2216 43),Z5632,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u60 60),Z6871,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z469,Z4248,Z469,Z469⟩,⟨(R u91 Z1617 91),(R Z5179 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5778 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7131 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z907,Z4626,Z907,Z907⟩,⟨(R Z1884 u108 108),Z5287,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2641,(R Z6170 u16 16),Z2641,Z2641⟩,⟨Z3462,(R (R Z7352 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7558,(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z4859 u72 72) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2062,Z5463,Z2062,Z2062⟩,⟨Z2830,(R Z6715 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z267,(R Z4026 u72 72),(R Z7842 u64 64),Z267⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z5098 u78 78),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2309 45),(R Z5711 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2991,(R (R Z6923 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z4368,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1746,(R Z5202 u84 84),Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z5807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3295 124),(R Z7192 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z4704,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1943,Z5312,Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z6278 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3517,(R Z7375 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7703 u30 30),(R u65 Z67 65)⟩,⟨(R Z1275 u27 27),(R Z4878 u72 72),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2087,Z5492,Z2087,Z2087⟩,⟨Z2871,(R Z6783 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z305,(R Z4148 u78 78),Z305,Z305⟩,⟨Z1506,(R Z5141 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z5737,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),(R Z6962 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4524,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1781,(R Z5237 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z5839,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R Z7263 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4759 u72 72) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1975,(R Z5366 u84 84),Z1975,Z1975⟩,⟨Z2749,Z6350,Z2749,Z2749⟩,⟨Z3589,(R Z7410 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R (R Z7758 u64 64) u92 92),Z141⟩,⟨Z1315,(R Z5058 u78 78),Z1315,Z1315⟩,⟨Z2175,Z5604,Z2175,Z2175⟩,⟨Z2887,(R (R Z6839 u30 30) u92 92),Z2887,Z2887⟩⟩,⟨⟨Z357,Z4194,Z357,Z357⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5159 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2358 109),(R Z5759 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3185,(R (R Z7008 u30 30) u64 64),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z810 76),(R Z4562 u96 96),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1858,Z5266,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6026 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3390,(R (R Z7310 u16 16) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z1093,(R Z4780 u72 72),Z1093,Z1093⟩,⟨Z1994,(R Z5391 u84 84),Z1994,Z1994⟩,⟨Z2776,Z6518,Z2776,Z2776⟩,⟨Z3639,(R (R Z7452 u64 64) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R Z7525 u92 92),(R u65 Z20 65)⟩,⟨(R u88 Z1137 88),(R Z4832 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2050,Z5437,Z2050,Z2050⟩,⟨(R Z2813 u23 23),(R (R Z6598 u30 30) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3978 u72 72) u78 78),(R Z7791 u30 30),(R u65 Z231 65)⟩,⟨(R Z1354 u92 92),(R (R Z5083 u78 78) u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2222 43),Z5638,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),Z6875,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4256 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5185 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2481,(R Z5784 u96 96),Z2481,Z2481⟩,⟨Z3237,Z7146,Z3237,Z3237⟩⟩,⟨⟨Z928,Z4644,Z928,Z928⟩,⟨(R Z1889 u108 108),Z5292,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2651,(R Z6234 u16 16),Z2651,Z2651⟩,⟨Z3488,(R (R Z7357 u16 16) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7593 u92 92),(R u1 Z39 1)⟩,⟨(R u87 Z1186 87),(R (R Z4863 u72 72) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2066,(R Z5467 u96 96),Z2066,Z2066⟩,⟨Z2834,(R Z6739 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z272,(R Z4034 u72 72),Z272,Z272⟩,⟨(R Z1490 u30 30),(R (R Z5117 u78 78) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),(R Z5716 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3089 124),(R Z6929 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4430 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1756,(R Z5207 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z5817,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3302 124),(R Z7238 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u91 Z982 91),Z4717,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1955,(R Z5318 u84 84),Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3525,(R Z7386 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R (R Z7735 u30 30) u92 92),(R u65 Z71 65)⟩,⟨(R u91 Z1283 91),(R Z4884 u72 72),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R Z2098 u72 72),Z5499,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u88 Z2875 88),Z6790,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4162 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1514,(R Z5146 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2330 45),Z5742,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),Z6990,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4538,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),Z5241,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z5849,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,(R Z7294 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z4763 u72 72) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1981,(R Z5371 u84 84),Z1981,Z1981⟩,⟨Z2757,(R Z6410 u92 92),Z2757,Z2757⟩,⟨Z3613,Z7417,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z7772 u30 30),(R Z163 u12 12)⟩,⟨Z1322,(R Z5064 u78 78),Z1322,Z1322⟩,⟨Z2180,(R Z5609 u96 96),Z2180,Z2180⟩,⟨(R u113 Z2924 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4212,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1575,(R Z5164 u78 78),Z1575,Z1575⟩,⟨(R Z2381 u78 78),(R Z5763 u96 96),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3197,(R Z7021 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4570 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5270 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6065 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,(R Z7321 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z1105,(R (R Z4788 u72 72) u84 84),Z1105,Z1105⟩,⟨Z2017,(R Z5399 u84 84),Z2017,Z2017⟩,⟨Z2780,(R (R Z6534 u30 30) u92 92),Z2780,Z2780⟩,⟨Z3654,(R Z7457 u30 30),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7534 u30 30),(R u65 Z24 65)⟩,⟨Z1146,(R (R Z4849 u72 72) u96 96),Z1146,Z1146⟩,⟨Z2054,Z5442,Z2054,Z2054⟩,⟨Z2819,Z6638,Z2819,Z2819⟩⟩,⟨⟨Z244,(R Z3990 u72 72),(R (R Z7796 u30 30) u64 64),Z244⟩,⟨(R Z1359 u92 92),(R Z5089 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),Z5645,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2983 124),Z6897,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4312 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u108 108),Z5791,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3258 u123 123),(R Z7173 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z932 u84 84),Z4652,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1913,Z5299,Z1913,Z1913⟩,⟨(R u124 Z2659 124),(R Z6250 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3495,(R (R Z7363 u16 16) u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7601 u30 30),(R u1 Z43 1)⟩,⟨(R u87 Z1191 87),(R Z4868 u72 72),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2070,(R Z5472 u96 96),Z2070,Z2070⟩,⟨Z2846,Z6758,Z2846,Z2846⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4046 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1494,(R Z5121 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2317 109),Z5724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z6936 u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4462,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z5213,Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z5824,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R (R Z7248 u30 30) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z997,Z4730,Z997,Z997⟩,⟨Z1964,(R Z5322 u84 84),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6308,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3560,(R Z7392 u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7739 u30 30) u92 92),(R u1 Z91 1)⟩,⟨(R u91 Z1292 91),(R Z4892 u72 72),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5505,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2879 88),Z6800,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z341,(R Z4170 u78 78),Z341,Z341⟩,⟨Z1518,(R (R Z5150 u78 78) u96 96),Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z5748,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3151 109),(R (R Z7000 u64 64) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z750,Z4549,Z750,Z750⟩,⟨(R u107 Z1827 107),Z5246,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z5859,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R Z7299 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z4768 u72 72) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1986,(R (R Z5375 u84 84) u96 96),Z1986,Z1986⟩,⟨Z2764,Z6426,Z2764,Z2764⟩,⟨Z3617,Z7438,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3875,(R Z7777 u30 30),(R u76 Z182 76)⟩,⟨(R Z1330 u30 30),(R Z5068 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2203 u108 108),(R Z5613 u96 96),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2946,(R Z6852 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4224,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5168 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5768 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3203,(R Z7033 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4584 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z5275 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6086,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3418,(R Z7327 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u88 Z1123 88),(R (R Z4793 u72 72) u84 84),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2022,(R Z5406 u84 84),Z2022,Z2022⟩,⟨Z2784,(R Z6548 u92 92),Z2784,Z2784⟩,⟨Z3670,(R Z7473 u64 64),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,Z7553,(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4853 u72 72),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2058,Z5457,Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R Z6669 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z258,(R (R Z4010 u72 72) u96 96),(R Z7829 u64 64),Z258⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R Z5094 u78 78),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u43 Z2247 43),Z5652,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2987 124),(R Z6917 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4332 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5198 u84 84) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2493 49),Z5801,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3263 u123 123),(R (R Z7179 u16 16) u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4674,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1930 109),Z5305,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2671 124),(R Z6264 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3501,(R (R Z7367 u16 16) u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R (R Z7696 u64 64) u92 92),(R u65 Z63 65)⟩,⟨(R u87 Z1200 87),(R Z4872 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2080,Z5480,Z2080,Z2080⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6773 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4126 u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1498,(R Z5126 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z5730,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R Z6945 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4468,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,Z5218,Z1775,Z1775⟩,⟨(R u113 Z2520 113),Z5831,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R Z7257 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z1004,(R (R Z4753 u72 72) u78 78),Z1004,Z1004⟩,⟨Z1968,(R (R Z5342 u84 84) u96 96),Z1968,Z1968⟩,⟨Z2731,Z6328,Z2731,Z2731⟩,⟨Z3570,(R Z7402 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7748 u92 92),(R u65 Z118 65)⟩,⟨Z1307,(R Z4897 u72 72),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5600,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R Z6805 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z345 87),(R Z4184 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1563,(R (R Z5155 u78 78) u96 96),Z1563,Z1563⟩,⟨(R u45 Z2338 45),(R Z5754 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7004 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z772 u75 75),(R Z4557 u96 96),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1849,Z5261,Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z5871,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,(R Z7303 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z1076,(R (R Z4774 u72 72) u96 96),Z1076,Z1076⟩,⟨Z1990,(R (R Z5380 u84 84) u96 96),Z1990,Z1990⟩,⟨Z2771,Z6442,Z2771,Z2771⟩,⟨Z3632,(R Z7447 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,(R Z7783 u30 30),(R u1 Z200 1)⟩,⟨Z1340,(R (R Z5073 u78 78) u84 84),Z1340,Z1340⟩,⟨(R u43 Z2210 43),Z5624,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2963,(R Z6862 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z449 65),Z4234,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1613 87),(R Z5174 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5773 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3208,(R Z7064 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z895,Z4596,Z895,Z895⟩,⟨Z1875,Z5281,Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6108 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,(R (R Z7343 u16 16) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z1128,(R (R Z4798 u72 72) u84 84),Z1128,Z1128⟩,⟨Z2038,(R Z5411 u84 84),Z2038,Z2038⟩,⟨Z2789,(R Z6564 u92 92),Z2789,Z2789⟩,⟨Z3675,Z7477,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41511 ok41511)
