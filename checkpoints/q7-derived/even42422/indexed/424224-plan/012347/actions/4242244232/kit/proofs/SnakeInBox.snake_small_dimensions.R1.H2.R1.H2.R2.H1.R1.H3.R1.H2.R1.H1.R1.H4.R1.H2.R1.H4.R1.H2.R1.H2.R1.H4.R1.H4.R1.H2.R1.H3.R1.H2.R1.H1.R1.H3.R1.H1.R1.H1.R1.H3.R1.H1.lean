import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33691 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209815) (lf 16791473516594) (lf 3589)) (node (lf 86569) (lf 32271058528) (lf 86569) (lf 86569)) (node (lf 15696547384002) (lf 8951009304419368) (lf 15696547384002) (lf 15696547384002)) (node (lf 61197991) (lf 15972895346736) (lf 61197991) (lf 61197991))) (node (node (lf 9808654857) (lf 201071) (lf 9808654857) (lf 9808654857)) (node (lf 12942928595084) (lf 17062862821400) (lf 12942928595084) (lf 12942928595084)) (node (lf 28105870991) (lf 34154282030) (lf 28105870991) (lf 28105870991)) (node (lf 17074804303) (lf 7331836686534664) (lf 17074804303) (lf 17074804303))) (node (node (lf 4938833749578622995) (lf 13426109218846) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 33201942183) (lf 14593515615260) (lf 33201942183) (lf 33201942183)) (node (lf 102039) (lf 7472305472045110) (lf 102039) (lf 102039)) (node (lf 66973415) (lf 7331425174977550) (lf 66973415) (lf 66973415))) (node (node (lf 9996488740972556) (lf 123075) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17062723119) (lf 7471889933956126) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 16521181046856) (lf 114383) (lf 114383)) (node (lf 206083) (lf 8174890991509540) (lf 206083) (lf 206083)))) (node (node (node (lf 99979) (lf 216393) (lf 8316593774820412) (lf 99979)) (node (lf 14103628297) (lf 17062862796824) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 55617582) (lf 14112033289) (lf 14112033289)) (node (lf 33481412297) (lf 6624438387743752) (lf 33481412297) (lf 33481412297))) (node (node (lf 4794436536768141323) (lf 219519) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 6319525391) (lf 13765120637980) (lf 6319525391) (lf 6319525391)) (node (lf 25469519) (lf 30113579066) (lf 25469519) (lf 25469519)) (node (lf 16524813913294) (lf 12940773193740) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 28494080658) (lf 12529536101416) (lf 28494080658) (lf 28494080658)) (node (lf 16255308313) (lf 27669338140) (lf 16255308313) (lf 16255308313)) (node (lf 65385173) (lf 8738943413551162) (lf 65385173) (lf 65385173)) (node (lf 33484296408) (lf 14313536385044) (lf 33484296408) (lf 33484296408))) (node (node (lf 25677346447) (lf 17068650459190) (lf 25677346447) (lf 25677346447)) (node (lf 34276212407) (lf 8739901728136222) (lf 34276212407) (lf 34276212407)) (node (lf 52803) (lf 8952252160589908) (lf 52803) (lf 52803)) (node (lf 211225) (lf 6626366559638566) (lf 211225) (lf 211225)))) (node (node (node (lf 39129733) (lf 221525) (lf 39129733) (lf 39129733)) (node (lf 15966585310372) (lf 12802238995480) (lf 15966585310372) (lf 15966585310372)) (node (lf 29180138121) (lf 32261043246) (lf 29180138121) (lf 29180138121)) (node (lf 8742248285573288) (lf 11425701448712) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 37033092) (lf 26212341784) (lf 37033092) (lf 37033092)) (node (lf 20899323730984) (lf 24979725340) (lf 20899323730984) (lf 20899323730984)) (node (lf 42515) (lf 63017032) (lf 42515) (lf 42515)) (node (lf 8495820645179568) (lf 8175712404011020) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48049799) (lf 26222821422) (lf 48049799) (lf 48049799)) (node (lf 5660817894048293914) (lf 22590017566) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 38427) (lf 8951424037201978) (lf 38427) (lf 38427)) (node (lf 64346845) (lf 12254925841450) (lf 64346845) (lf 64346845))) (node (node (lf 18979) (lf 14594341644352) (lf 18979) (lf 18979)) (node (lf 17071673) (lf 32256318504) (lf 17071673) (lf 17071673)) (node (lf 124611) (lf 13487829714956) (lf 124611) (lf 124611)) (node (lf 220447) (lf 8175715893671974) (lf 220447) (lf 220447)))) (node (node (node (lf 39654023) (lf 221537) (lf 39654023) (lf 39654023)) (node (lf 49636011) (lf 62992408) (lf 49636011) (lf 49636011)) (node (lf 10891856397) (lf 27669338158) (lf 10891856397) (lf 10891856397)) (node (lf 61707947) (lf 6626912288924680) (lf 61707947) (lf 61707947))) (node (node (lf 12852749) (lf 26222821404) (lf 12852749) (lf 12852749)) (node (lf 16654588003474) (lf 55617564) (lf 16654588003474) (lf 16654588003474)) (node (lf 45639) (lf 33341632596) (lf 45639) (lf 45639)) (node (lf 65399525) (lf 6274519614903310) (lf 65399525) (lf 65399525))) (node (node (lf 14864921996424) (lf 50415168) (lf 14864921996424) (lf 14864921996424)) (node (lf 21723960603676) (lf 25811255326) (lf 21723960603676) (lf 21723960603676)) (node (lf 8811378329097370) (lf 8739906291539008) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17557085609182) (lf 16243071440956) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 85543) (lf 27700010060) (lf 85543) (lf 85543)) (node (lf 35395) (lf 13216708067368) (lf 35395) (lf 35395)) (node (lf 61196965) (lf 15972892200996) (lf 61196965) (lf 61196965)) (node (lf 198961) (lf 8316453919946794) (lf 198961) (lf 198961))))) (node (node (node (node (lf 4650039322884967428) (lf 219457) (lf 8316592432643122) (lf 4650039322884967428)) (node (lf 14103629349) (lf 33348994680) (lf 14103629349) (lf 14103629349)) (node (lf 15696546595972) (lf 16522783277096) (lf 15696546595972) (lf 15696546595972)) (node (lf 64868007) (lf 15972898492476) (lf 64868007) (lf 64868007))) (node (node (lf 27022135943) (lf 199029) (lf 27022135943) (lf 27022135943)) (node (lf 16243074091148) (lf 7895888303269912) (lf 16243074091148) (lf 16243074091148)) (node (lf 32132402831) (lf 47749174) (lf 32132402831) (lf 32132402831)) (node (lf 12885122300288046) (lf 8388192490790920) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 47003283) (lf 14594742986782) (lf 47003283) (lf 47003283)) (node (lf 16929599868054) (lf 14182002491420) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473621) (lf 8950598866604086) (lf 25473621) (lf 25473621)) (node (lf 127609) (lf 12116141563924) (lf 127609) (lf 127609))) (node (node (lf 9998691925764108) (lf 66668158) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17062196791) (lf 7261196016713758) (lf 17062196791) (lf 17062196791)) (node (lf 12391577405141072) (lf 8953899817431112) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 198921) (lf 8315765919867940) (lf 198921) (lf 198921)))) (node (node (node (lf 68101) (lf 215373) (lf 8387374836385852) (lf 68101)) (node (lf 14107824649) (lf 16513920678936) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877872648) (lf 66649134) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407669449) (lf 8172963088050184) (lf 32407669449) (lf 32407669449))) (node (node (lf 53287563) (lf 209281) (lf 53287563) (lf 53287563)) (node (lf 14910510607) (lf 17063668104220) (lf 14910510607) (lf 14910510607)) (node (lf 25469513) (lf 26893914176) (lf 25469513) (lf 25469513)) (node (lf 32409246441) (lf 15964430192652) (lf 32409246441) (lf 32409246441))) (node (node (lf 77335) (lf 13770111881256) (lf 77335) (lf 77335)) (node (lf 10985779033821208) (lf 34124371996) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 59093657) (lf 7895068232945722) (lf 59093657) (lf 59093657)) (node (lf 32302651) (lf 11429486808100) (lf 32302651) (lf 32302651))) (node (node (lf 7824008820896910) (lf 13770116599866) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 34275686047) (lf 8951420279105566) (lf 34275686047) (lf 34275686047)) (node (lf 118501) (lf 17074701267040) (lf 118501) (lf 118501)) (node (lf 220441) (lf 8174891259944998) (lf 220441) (lf 220441)))) (node (node (node (lf 43326085) (lf 221527) (lf 43326085) (lf 43326085)) (node (lf 15966585309320) (lf 14588952206360) (lf 15966585309320) (lf 15966585309320)) (node (lf 8177095005538440) (lf 14182002491438) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28628523) (lf 6204150064894984) (lf 28628523) (lf 28628523))) (node (node (lf 20717063) (lf 32263450648) (lf 20717063) (lf 20717063)) (node (lf 32397157033) (lf 27669322780) (lf 32397157033) (lf 32397157033)) (node (lf 108179) (lf 55617612) (lf 108179) (lf 108179)) (node (lf 124531) (lf 10189556164622) (lf 124531) (lf 124531))) (node (node (lf 9857674860046344) (lf 30107549742) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25416263323) (lf 8737290388000798) (lf 25416263323) (lf 25416263323)) (node (lf 113363) (lf 17487008169018) (lf 113363) (lf 113363)) (node (lf 33618516156) (lf 12942925920304) (lf 33618516156) (lf 33618516156))) (node (node (lf 84643) (lf 32263471168) (lf 84643) (lf 84643)) (node (lf 17070641) (lf 25813876776) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 14523469160462) (lf 28627557) (lf 28627557)) (node (lf 204069) (lf 12254898578474) (lf 204069) (lf 204069)))) (node (node (node (lf 43851399) (lf 199017) (lf 43851399) (lf 43851399)) (node (lf 44911245) (lf 7893826718952472) (lf 44911245) (lf 44911245)) (node (lf 5984022775292528652) (lf 15420836846638) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 48883881060) (lf 14311925772296) (lf 48883881060) (lf 48883881060))) (node (node (lf 21258767) (lf 27691621404) (lf 21258767) (lf 21258767)) (node (lf 8470687283) (lf 66649116) (lf 8470687283) (lf 8470687283)) (node (lf 60951) (lf 34150087776) (lf 60951) (lf 60951)) (node (lf 17075377129684) (lf 7330463102296078) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7616019) (lf 83532) (lf 7616019) (lf 7616019)) (node (lf 50690747) (lf 28495620126) (lf 50690747) (lf 50690747)) (node (lf 25475613) (lf 16522789568576) (lf 25475613) (lf 25475613)) (node (lf 33354337) (lf 16798732839016) (lf 33354337) (lf 33354337))) (node (node (lf 5298136284355380230) (lf 63014476) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 104131) (lf 16518488293416) (lf 104131) (lf 104131)) (node (lf 64342725) (lf 14523744937002) (lf 64342725) (lf 64342725)) (node (lf 202035) (lf 12942899703856) (lf 202035) (lf 202035))))) (node (node (node (node (lf 83589) (lf 202053) (lf 14318905096248) (lf 83589)) (node (lf 7661178377) (lf 17488084270200) (lf 7661178377) (lf 7661178377)) (node (lf 54366919) (lf 17487003450408) (lf 54366919) (lf 54366919)) (node (lf 16267907625) (lf 16385220598864) (lf 16267907625) (lf 16267907625))) (node (node (lf 13764332424324) (lf 203659) (lf 13764332424324) (lf 13764332424324)) (node (lf 6589011471) (lf 8741137873420312) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252630158) (lf 63007798) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409245391) (lf 6624438924614668) (lf 32409245391) (lf 32409245391))) (node (node (lf 11416119827) (lf 17064349200414) (lf 11416119827) (lf 11416119827)) (node (lf 8739122713) (lf 17068231524380) (lf 8739122713) (lf 8739122713)) (node (lf 25473609) (lf 7473267544726582) (lf 25473609) (lf 25473609)) (node (lf 31773241) (lf 15964432289812) (lf 31773241) (lf 31773241))) (node (node (lf 10069198377858062) (lf 13770115551286) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8470158879) (lf 16519559417886) (lf 8470158879) (lf 8470158879)) (node (lf 15491736383648) (lf 32271024204) (lf 15491736383648) (lf 15491736383648)) (node (lf 203021) (lf 15964957601828) (lf 203021) (lf 203021)))) (node (node (node (lf 18092549) (lf 213327) (lf 8319479992864828) (lf 18092549)) (node (lf 23800925833) (lf 7048439709847576) (lf 23800925833) (lf 23800925833)) (node (lf 28104298121) (lf 15417615608878) (lf 28104298121) (lf 28104298121)) (node (lf 33483510473) (lf 14315161690120) (lf 33483510473) (lf 33483510473))) (node (node (lf 44906123) (lf 13421544225816) (lf 44906123) (lf 44906123)) (node (lf 14914706959) (lf 22568521756) (lf 14914706959) (lf 14914706959)) (node (lf 32405562057) (lf 30115151936) (lf 32405562057) (lf 32405562057)) (node (lf 32409244337) (lf 6626363069977612) (lf 32409244337) (lf 32409244337))) (node (node (lf 14433815) (lf 32263458856) (lf 14433815) (lf 14433815)) (node (lf 16525326907) (lf 17070915889180) (lf 16525326907) (lf 16525326907)) (node (lf 8741146621743256) (lf 15418152491066) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 128747) (lf 12941315307556) (lf 128747) (lf 128747))) (node (node (lf 30241275545) (lf 15419384053818) (lf 30241275545) (lf 30241275545)) (node (lf 8950050334534814) (lf 17487000828958) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 117411) (lf 14522662278152) (lf 117411) (lf 117411)) (node (lf 217373) (lf 8175028698899494) (lf 217373) (lf 217373)))) (node (node (node (lf 51726981) (lf 221531) (lf 51726981) (lf 51726981)) (node (lf 10488934797427722) (lf 24467500056) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 20748875) (lf 17068231524398) (lf 20748875) (lf 20748875)) (node (lf 62773995) (lf 7330049980126216) (lf 62773995) (lf 62773995))) (node (node (lf 10615537167) (lf 26213891100) (lf 10615537167) (lf 10615537167)) (node (lf 10770410849977362) (lf 33317477404) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6128138514200037396) (lf 66649164) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874163) (lf 12940773718030) (lf 64874163) (lf 64874163))) (node (node (lf 9857679021582344) (lf 33328787502) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 6697975103968410) (lf 13215362735134) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114379) (lf 16519568330816) (lf 114379) (lf 114379)) (node (lf 32811104444) (lf 13080633310258) (lf 32811104444) (lf 32811104444))) (node (node (lf 84517) (lf 14183106911304) (lf 84517) (lf 84517)) (node (lf 25954187937) (lf 30108860456) (lf 25954187937) (lf 25954187937)) (node (lf 28625477) (lf 28358766612) (lf 28625477) (lf 28625477)) (node (lf 200999) (lf 8315766725174314) (lf 200999) (lf 200999)))) (node (node (node (lf 6977933276680327) (lf 207209) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46484109) (lf 8738526533284888) (lf 46484109) (lf 46484109)) (node (lf 6020685853485732934) (lf 15421642156078) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 48883877964) (lf 6697968228399112) (lf 48883877964) (lf 48883877964))) (node (node (lf 21258761) (lf 63014428) (lf 21258761) (lf 21258761)) (node (lf 5588619149531696150) (lf 24447577116) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 111303) (lf 6768205708162102) (lf 111303) (lf 111303)) (node (lf 33353319) (lf 13075775778830) (lf 33353319) (lf 33353319))) (node (node (lf 41760403) (lf 55674452) (lf 41760403) (lf 41760403)) (node (lf 8740697655) (lf 34132786206) (lf 8740697655) (lf 8740697655)) (node (lf 59095765) (lf 17487009741888) (lf 59095765) (lf 59095765)) (node (lf 51572699200) (lf 6626091413294116) (lf 51572699200) (lf 51572699200))) (node (node (lf 24606232199) (lf 34142485580) (lf 24606232199) (lf 24606232199)) (node (lf 10353936901) (lf 7895065817026600) (lf 10353936901) (lf 10353936901)) (node (lf 29151847) (lf 14526160865322) (lf 29151847) (lf 29151847)) (node (lf 205113) (lf 6697973597108272) (lf 205113) (lf 205113))))) (node (node (node (node (lf 83591) (lf 209223) (lf 16243326221368) (lf 83591)) (node (lf 6587435529) (lf 13764315330584) (lf 6587435529) (lf 6587435529)) (node (lf 8106588688450694) (lf 50364462) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408824872) (lf 6624300948789256) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 13766483841668) (lf 213919) (lf 13766483841668) (lf 13766483841668)) (node (lf 14911036967) (lf 8953893374980120) (lf 14911036967) (lf 14911036967)) (node (lf 13040393805) (lf 26892341306) (lf 13040393805) (lf 13040393805)) (node (lf 34288293583) (lf 6906326220285964) (lf 34288293583) (lf 34288293583))) (node (node (lf 9716662896962052) (lf 22591331368) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 16255315481) (lf 14595394670620) (lf 16255315481) (lf 16255315481)) (node (lf 23368217) (lf 8952248134058038) (lf 23368217) (lf 23368217)) (node (lf 33484826856) (lf 12114506833940) (lf 33484826856) (lf 33484826856))) (node (node (lf 25677872795) (lf 15419383005238) (lf 25677872795) (lf 25677872795)) (node (lf 25954186935) (lf 17063668127774) (lf 25954186935) (lf 25954186935)) (node (lf 54885) (lf 16521182619726) (lf 54885) (lf 54885)) (node (lf 216337) (lf 8175715625236516) (lf 216337) (lf 216337)))) (node (node (node (lf 9710085) (lf 211285) (lf 9710085) (lf 9710085)) (node (lf 31319216805) (lf 16515262861336) (lf 31319216805) (lf 31319216805)) (node (lf 28104297097) (lf 24984450094) (lf 28104297097) (lf 28104297097)) (node (lf 8742248285587656) (lf 11288262494216) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 20191755) (lf 13424765463576) (lf 20191755) (lf 20191755)) (node (lf 8737021481) (lf 17065010286620) (lf 8737021481) (lf 8737021481)) (node (lf 16522794081480) (lf 52467784) (lf 16522794081480) (lf 16522794081480)) (node (lf 32408707761) (lf 13075507343372) (lf 32408707761) (lf 32408707761))) (node (node (lf 41758355) (lf 26220194862) (lf 41758355) (lf 41758355)) (node (lf 16524801579) (lf 17484844941340) (lf 16524801579) (lf 16524801579)) (node (lf 47643) (lf 7473268081597498) (lf 47643) (lf 47643)) (node (lf 66975419) (lf 22322114598) (lf 66975419) (lf 66975419))) (node (node (lf 30107057304) (lf 17479754382394) (lf 30107057304) (lf 30107057304)) (node (lf 98881) (lf 13766462823464) (lf 98881) (lf 98881)) (node (lf 118435) (lf 21511579148) (lf 118435) (lf 118435)) (node (lf 213279) (lf 15965226037286) (lf 213279) (lf 213279)))) (node (node (node (lf 10228231) (lf 215393) (lf 10228231) (lf 10228231)) (node (lf 49108619) (lf 39884824) (lf 49108619) (lf 49108619)) (node (lf 16108059722890) (lf 14595394670638) (lf 16108059722890) (lf 16108059722890)) (node (lf 65920747) (lf 6697143594672136) (lf 65920747) (lf 65920747))) (node (node (lf 27690344074) (lf 99868) (lf 27690344074) (lf 27690344074)) (node (lf 25146779283) (lf 50364444) (lf 25146779283) (lf 25146779283)) (node (lf 7755433910044820) (lf 33340059726) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 25579782202468) (lf 6625951021549582) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 29167530633) (lf 47793718) (lf 29167530633) (lf 29167530633)) (node (lf 8809037429298330) (lf 17063668112414) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108187) (lf 32262625344) (lf 108187) (lf 108187)) (node (lf 6885977045520137278) (lf 32791128120) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 20079518696452) (lf 17069305270307) (lf 20079518696452) (lf 20079518696452)) (node (lf 25953925280) (lf 6768203829113896) (lf 25953925280) (lf 25953925280)) (node (lf 26511909) (lf 14522669618212) (lf 26511909) (lf 26511909)) (node (lf 199979) (lf 6697972791801898) (lf 199979) (lf 199979)))) (node (node (node (lf 6558213) (lf 203117) (lf 6558213) (lf 6558213)) (node (lf 62218893) (lf 7895063669542936) (lf 62218893) (lf 62218893)) (node (lf 6020685853350202382) (lf 32271024174) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63298277) (lf 8316449356544008) (lf 63298277) (lf 63298277))) (node (node (lf 18702447679496) (lf 42810398) (lf 18702447679496) (lf 18702447679496)) (node (lf 33201942195) (lf 17479207775260) (lf 33201942195) (lf 33201942195)) (node (lf 126675) (lf 7894105623393334) (lf 126675) (lf 126675)) (node (lf 65400551) (lf 7331287736023054) (lf 65400551) (lf 65400551))) (node (node (lf 49100427) (lf 58820192) (lf 49100427) (lf 49100427)) (node (lf 8740695599) (lf 8949358694788126) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 17069305272392) (lf 48719) (lf 48719)) (node (lf 201607) (lf 6626366291203108) (lf 201607) (lf 201607))) (node (node (lf 15829951401634) (lf 32267929172) (lf 15829951401634) (lf 15829951401634)) (node (lf 5840189336398889988) (lf 17065010305064) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27037223) (lf 16246161070122) (lf 27037223) (lf 27037223)) (node (lf 199997) (lf 8316454725253168) (lf 199997) (lf 199997)))))) (node (node (node (node (node (lf 5639) (lf 211265) (lf 6697973865543730) (lf 5639)) (node (lf 6587436581) (lf 32271074912) (lf 6587436581) (lf 6587436581)) (node (lf 14595424355460) (lf 16521172658216) (lf 14595424355460) (lf 14595424355460)) (node (lf 64872167) (lf 28369254456) (lf 64872167) (lf 64872167))) (node (node (lf 4758337233296296964) (lf 205711) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16243075667108) (lf 17475181254680) (lf 16243075667108) (lf 16243075667108)) (node (lf 32132931215) (lf 17488066179118) (lf 32132931215) (lf 32132931215)) (node (lf 17074802255) (lf 8176261622958088) (lf 17074802255) (lf 17074802255))) (node (node (lf 39660179) (lf 13770109259806) (lf 39660179) (lf 39660179)) (node (lf 13081309170838) (lf 17067426214940) (lf 13081309170838) (lf 13081309170838)) (node (lf 126615) (lf 8950049110786102) (lf 126615) (lf 126615)) (node (lf 66973367) (lf 8386956345506830) (lf 66973367) (lf 66973367))) (node (node (lf 9998687764228108) (lf 65095288) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062723103) (lf 16517680362526) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 8740319682144328) (lf 130783) (lf 130783)) (node (lf 208131) (lf 12254093272100) (lf 208131) (lf 208131)))) (node (node (node (lf 83603) (lf 221513) (lf 8386962519522364) (lf 83603)) (node (lf 7663276553) (lf 21246262296) (lf 7663276553) (lf 7663276553)) (node (lf 14114132489) (lf 58769454) (lf 14114132489) (lf 14114132489)) (node (lf 33481412265) (lf 7328125834763272) (lf 33481412265) (lf 33481412265))) (node (node (lf 37558923) (lf 221567) (lf 37558923) (lf 37558923)) (node (lf 14910510631) (lf 21226339356) (lf 14910510631) (lf 14910510631)) (node (lf 13040392777) (lf 63009850) (lf 13040392777) (lf 13040392777)) (node (lf 17487022118094) (lf 13078212148236) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 14588969297028) (lf 13424769657896) (lf 14588969297028) (lf 14588969297028)) (node (lf 10981929802813464) (lf 30089975836) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 56994457) (lf 8950049647657018) (lf 56994457) (lf 56994457)) (node (lf 128635) (lf 15962810118164) (lf 128635) (lf 128635))) (node (node (lf 25677344399) (lf 17480967322678) (lf 25677344399) (lf 25677344399)) (node (lf 34276212383) (lf 8951007962242078) (lf 34276212383) (lf 34276212383)) (node (lf 58987) (lf 17074698121300) (lf 58987) (lf 58987)) (node (lf 213273) (lf 12116922753062) (lf 213273) (lf 213273)))) (node (node (node (lf 43324037) (lf 210263) (lf 43324037) (lf 43324037)) (node (lf 8174891678910600) (lf 13764315339800) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31327621769) (lf 17067426214958) (lf 31327621769) (lf 31327621769)) (node (lf 8742248285049000) (lf 6626087655197704) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 73231) (lf 14590446446616) (lf 73231) (lf 73231)) (node (lf 50684585) (lf 25786604572) (lf 50684585) (lf 50684585)) (node (lf 109267) (lf 33338486856) (lf 109267) (lf 109267)) (node (lf 16593399685296) (lf 8316449893414924) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 78361) (lf 26894700590) (lf 78361) (lf 78361)) (node (lf 5660817894048289818) (lf 6766965536346142) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63003) (lf 16522787995706) (lf 63003) (lf 63003)) (node (lf 64346813) (lf 12942120613930) (lf 64346813) (lf 64346813))) (node (node (lf 20003) (lf 14594751899712) (lf 20003) (lf 20003)) (node (lf 17071665) (lf 17477328722984) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 16236615345676) (lf 100003) (lf 100003)) (node (lf 198949) (lf 8316453383075878) (lf 198949) (lf 198949)))) (node (node (node (lf 43848327) (lf 197987) (lf 43848327) (lf 43848327)) (node (lf 46487181) (lf 33325903896) (lf 46487181) (lf 46487181)) (node (lf 14651005453) (lf 62953518) (lf 14651005453) (lf 14651005453)) (node (lf 8812479994762410) (lf 7330599735944200) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 21241357) (lf 26894700572) (lf 21241357) (lf 21241357)) (node (lf 16655124874386) (lf 58769436) (lf 16655124874386) (lf 16655124874386)) (node (lf 45591) (lf 34146942036) (lf 45591) (lf 45591)) (node (lf 65399509) (lf 6626363338413070) (lf 65399509) (lf 65399509))) (node (node (lf 14864921995400) (lf 50366016) (lf 14864921995400) (lf 14864921995400)) (node (lf 42429610554) (lf 26885001246) (lf 42429610554) (lf 42429610554)) (node (lf 113245) (lf 16521178949696) (lf 113245) (lf 113245)) (node (lf 17557085600958) (lf 16380510395452) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7394316839) (lf 28496930892) (lf 7394316839) (lf 7394316839)) (node (lf 36419) (lf 7261197358891048) (lf 36419) (lf 36419)) (node (lf 64346853) (lf 14522670142502) (lf 64346853) (lf 64346853)) (node (lf 201009) (lf 8386822664648746) (lf 201009) (lf 201009))))) (node (node (node (node (lf 69253) (lf 222127) (lf 8600953629495346) (lf 69253)) (node (lf 7663276583) (lf 33349011064) (lf 7663276583) (lf 7663276583)) (node (lf 20746823) (lf 8741140020903976) (lf 20746823) (lf 20746823)) (node (lf 60657319) (lf 16246165788732) (lf 60657319) (lf 60657319))) (node (node (lf 22722974341) (lf 200053) (lf 22722974341) (lf 22722974341)) (node (lf 16243075664012) (lf 16521168463896) (lf 16243075664012) (lf 16243075664012)) (node (lf 8389164252632262) (lf 27696602166) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12886153764576302) (lf 8599298724896776) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 7400970914441363) (lf 15415081746462) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16930540702870) (lf 14594320924700) (lf 16930540702870) (lf 16930540702870)) (node (lf 23374409) (lf 14592978753590) (lf 23374409) (lf 23374409)) (node (lf 31779433) (lf 21513662484) (lf 31779433) (lf 31779433))) (node (node (lf 81439) (lf 66684542) (lf 81439) (lf 81439)) (node (lf 8471207455) (lf 16518485671966) (lf 8471207455) (lf 8471207455)) (node (lf 30257029793) (lf 32266296396) (lf 30257029793) (lf 30257029793)) (node (lf 206089) (lf 12941289091108) (lf 206089) (lf 206089)))) (node (node (node (lf 3412485) (lf 216397) (lf 8177093236006972) (lf 3412485)) (node (lf 23800925861) (lf 8947708622027800) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877871624) (lf 12806265531438) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407669417) (lf 21510516744) (lf 32407669417) (lf 32407669417))) (node (node (lf 40705675) (lf 26222821411) (lf 40705675) (lf 40705675)) (node (lf 8468057615) (lf 22560657436) (lf 8468057615) (lf 8468057615)) (node (lf 30253883081) (lf 50370624) (lf 30253883081) (lf 30253883081)) (node (lf 32409246417) (lf 6625950753114124) (lf 32409246417) (lf 32409246417))) (node (node (lf 6565395) (lf 26216536104) (lf 6565395) (lf 6565395)) (node (lf 95803) (lf 17070110579740) (lf 95803) (lf 95803)) (node (lf 65385161) (lf 8739493169369146) (lf 65385161) (lf 65385161)) (node (lf 32298555) (lf 12116681580580) (lf 32298555) (lf 32298555))) (node (node (lf 7824008820894862) (lf 26221254714) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34275683999) (lf 16522780655646) (lf 34275683999) (lf 34275683999)) (node (lf 120549) (lf 17487018130528) (lf 120549) (lf 120549)) (node (lf 211229) (lf 12254361707558) (lf 211229) (lf 211229)))) (node (node (node (lf 51714693) (lf 210267) (lf 51714693) (lf 51714693)) (node (lf 87595) (lf 32252124184) (lf 87595) (lf 87595)) (node (lf 8177644761352328) (lf 14594320924718) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152843) (lf 11700579357704) (lf 29152843) (lf 29152843))) (node (node (lf 12336655) (lf 17064347627544) (lf 12336655) (lf 12336655)) (node (lf 32262677160) (lf 28476202012) (lf 32262677160) (lf 32262677160)) (node (lf 109141) (lf 58769484) (lf 109141) (lf 109141)) (node (lf 30729779) (lf 6624851509913614) (lf 30729779) (lf 30729779))) (node (node (lf 9857679021583380) (lf 30115938350) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25684698795) (lf 41442334) (lf 25684698795) (lf 25684698795)) (node (lf 113355) (lf 8953897938382906) (lf 113355) (lf 113355)) (node (lf 33618507964) (lf 13080364874800) (lf 33618507964) (lf 33618507964))) (node (node (lf 85667) (lf 17068653080640) (lf 85667) (lf 85667)) (node (lf 17068593) (lf 44079144) (lf 17068593) (lf 17068593)) (node (lf 27576901) (lf 14525079779342) (lf 27576901) (lf 27576901)) (node (lf 207141) (lf 6626916852327466) (lf 207141) (lf 207141)))) (node (node (node (lf 52240007) (lf 201065) (lf 52240007) (lf 52240007)) (node (lf 62215845) (lf 7049676660438040) (lf 62215845) (lf 62215845)) (node (lf 5984586550283113484) (lf 32266296366) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 25028547102796) (lf 15961199505416) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 12851721) (lf 28496930844) (lf 12851721) (lf 12851721)) (node (lf 7664854567) (lf 12806265531420) (lf 7664854567) (lf 7664854567)) (node (lf 6165082517612825622) (lf 65134712) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 126583) (lf 6626913094231054) (lf 126583) (lf 126583))) (node (node (lf 7616011) (lf 99916) (lf 7616011) (lf 7616011)) (node (lf 96955) (lf 30106239006) (lf 96955) (lf 96955)) (node (lf 24422989) (lf 8741143242129472) (lf 24422989) (lf 24422989)) (node (lf 33354305) (lf 6203878945082404) (lf 33354305) (lf 33354305))) (node (node (lf 5299825684777029154) (lf 33317492771) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 100933) (lf 8738940997632040) (lf 100933) (lf 100933)) (node (lf 64342693) (lf 28364533802) (lf 64342693) (lf 64342693)) (node (lf 210231) (lf 13080339181616) (lf 210231) (lf 210231))))) (node (node (node (node (lf 99973) (lf 204101) (lf 15968178829368) (lf 99973)) (node (lf 14107824679) (lf 20413167640) (lf 14107824679) (lf 14107824679)) (node (lf 60658375) (lf 8953895522463784) (lf 60658375) (lf 60658375)) (node (lf 12674634408839208) (lf 5005819820644360) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 13766479907972) (lf 215971) (lf 13766479907972) (lf 13766479907972)) (node (lf 14911036971) (lf 8952244107526168) (lf 14911036971) (lf 14911036971)) (node (lf 8389164117101710) (lf 33333768246) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819943) (lf 7328126371634188) (lf 34288819943) (lf 34288819943))) (node (node (lf 11416121877) (lf 17068644167710) (lf 11416121877) (lf 11416121877)) (node (lf 16257413687) (lf 17480549957660) (lf 16257413687) (lf 16257413687)) (node (lf 31769177) (lf 7895892329801782) (lf 31769177) (lf 31769177)) (node (lf 33485089513) (lf 16239310198804) (lf 33485089513) (lf 33485089513))) (node (node (lf 10069198377856014) (lf 26220206134) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062194735) (lf 8739489411272734) (lf 17062194735) (lf 17062194735)) (node (lf 15491736379552) (lf 33348972620) (lf 15491736379552) (lf 15491736379552)) (node (lf 211217) (lf 6697971986495524) (lf 211217) (lf 211217)))) (node (node (node (lf 5511685) (lf 215375) (lf 8389848737566780) (lf 5511685)) (node (lf 31319216807) (lf 11565293129752) (lf 31319216807) (lf 31319216807)) (node (lf 31325523593) (lf 17066889341998) (lf 31325523593) (lf 31325523593)) (node (lf 33483510441) (lf 15964429144072) (lf 33483510441) (lf 33483510441))) (node (node (lf 53302923) (lf 26212326424) (lf 53302923) (lf 53302923)) (node (lf 5444222897855681550) (lf 14591099686940) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 30119664840) (lf 63012928) (lf 30119664840) (lf 30119664840)) (node (lf 32409232049) (lf 12113433092108) (lf 32409232049) (lf 32409232049))) (node (node (lf 41759383) (lf 17065021599784) (lf 41759383) (lf 41759383)) (node (lf 8202774059) (lf 17483234322460) (lf 8202774059) (lf 8202774059)) (node (lf 47699) (lf 32261052474) (lf 47699) (lf 47699)) (node (lf 128699) (lf 15964972306468) (lf 128699) (lf 128699))) (node (node (lf 30249665183) (lf 32263468090) (lf 30249665183) (lf 30249665183)) (node (lf 17480567059614) (lf 8953894180286494) (lf 17480567059614) (lf 17480567059614)) (node (lf 120551) (lf 14525078206472) (lf 120551) (lf 120551)) (node (lf 218397) (lf 12941557526566) (lf 218397) (lf 218397)))) (node (node (node (lf 6907426824589445) (lf 207763) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10492234943714850) (lf 25004373016) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 20747787) (lf 17480549957678) (lf 20747787) (lf 20747787)) (node (lf 65919723) (lf 8385581150655496) (lf 65919723) (lf 65919723))) (node (node (lf 21243958406) (lf 26216517660) (lf 21243958406) (lf 21243958406)) (node (lf 10774259678340642) (lf 34124356636) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6128983214411523092) (lf 28508203086) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65922739) (lf 14315163262990) (lf 65922739) (lf 65922739))) (node (node (lf 21649239701) (lf 33337176110) (lf 21649239701) (lf 21649239701)) (node (lf 8809175004832938) (lf 14589757512734) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128735) (lf 8739493974675520) (lf 128735) (lf 128735)) (node (lf 130687) (lf 15966851354674) (lf 130687) (lf 130687))) (node (node (lf 20071465632772) (lf 14595423774792) (lf 20071465632772) (lf 20071465632772)) (node (lf 25954181793) (lf 63000616) (lf 25954181793) (lf 25954181793)) (node (lf 28625445) (lf 14525349788692) (lf 28625445) (lf 28625445)) (node (lf 202023) (lf 12942094397482) (lf 202023) (lf 202023)))) (node (node (node (lf 70153) (lf 209257) (lf 70153) (lf 70153)) (node (lf 62218917) (lf 16518484099096) (lf 62218917) (lf 62218917)) (node (lf 6020121941324106766) (lf 32267872302) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 63298283) (lf 6909074462504968) (lf 63298283) (lf 63298283))) (node (node (lf 18702438766600) (lf 33337176092) (lf 18702438766600) (lf 18702438766600)) (node (lf 5588619561984085014) (lf 14180660309020) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126681) (lf 7049680686969910) (lf 126681) (lf 126681)) (node (lf 33353271) (lf 15962004811790) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 58769443) (lf 41760395) (lf 41760395)) (node (lf 8740697647) (lf 6556821374921758) (lf 8740697647) (lf 8740697647)) (node (lf 115421) (lf 8953898743689280) (lf 115421) (lf 115421)) (node (lf 51571114048) (lf 7329778860313636) (lf 51571114048) (lf 51571114048))) (node (node (lf 31052354215) (lf 14596220692558) (lf 31052354215) (lf 31052354215)) (node (lf 13578312261) (lf 16519562039336) (lf 13578312261) (lf 13578312261)) (node (lf 27577895) (lf 14527771484202) (lf 27577895) (lf 27577895)) (node (lf 210235) (lf 6909079831214128) (lf 210235) (lf 210235))))) (node (node (node (node (lf 99975) (lf 211273) (lf 6909218880781372) (lf 99975)) (node (lf 14105727525) (lf 20421031960) (lf 14105727525) (lf 14105727525)) (node (lf 102985) (lf 52465710) (lf 102985) (lf 102985)) (node (lf 12674634408300584) (lf 6905775927597064) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 71179) (lf 210303) (lf 71179) (lf 71179)) (node (lf 14914708015) (lf 11566088993820) (lf 14914708015) (lf 14914708015)) (node (lf 21274189) (lf 48797754) (lf 21274189) (lf 21274189)) (node (lf 34288291535) (lf 7328538688497676) (lf 34288291535) (lf 34288291535))) (node (node (lf 28628560517) (lf 26216520744) (lf 28628560517) (lf 28628560517)) (node (lf 8739115545) (lf 32264720412) (lf 8739115545) (lf 8739115545)) (node (lf 31765017) (lf 13219123986490) (lf 31765017) (lf 31765017)) (node (lf 33484826840) (lf 6626776460582932) (lf 33484826840) (lf 33484826840))) (node (node (lf 21650812559) (lf 32260048438) (lf 21650812559) (lf 21650812559)) (node (lf 25954186911) (lf 17475986561054) (lf 25954186911) (lf 25954186911)) (node (lf 58981) (lf 8740320487450702) (lf 58981) (lf 58981)) (node (lf 220433) (lf 8316453114640420) (lf 220433) (lf 220433)))) (node (node (node (lf 18098693) (lf 212309) (lf 18098693) (lf 18098693)) (node (lf 31317117577) (lf 8737289582694424) (lf 31317117577) (lf 31317117577)) (node (lf 31329718981) (lf 14181197181998) (lf 31329718981) (lf 31329718981)) (node (lf 8742248285587624) (lf 6625950216243208) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 7608837) (lf 13425302336536) (lf 7608837) (lf 7608837)) (node (lf 12869161) (lf 17477328719900) (lf 12869161) (lf 12869161)) (node (lf 32271082184) (lf 27701320776) (lf 32271082184) (lf 32271082184)) (node (lf 32407659185) (lf 6697968765270028) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049811) (lf 25007256622) (lf 48049811) (lf 48049811)) (node (lf 8471209515) (lf 33348972572) (lf 8471209515) (lf 8471209515)) (node (lf 42571) (lf 7895892866672698) (lf 42571) (lf 42571)) (node (lf 65922747) (lf 12941583743014) (lf 65922747) (lf 65922747))) (node (node (lf 15418974878872) (lf 17480968371258) (lf 15418974878872) (lf 15418974878872)) (node (lf 8740698681) (lf 22568524840) (lf 8740698681) (lf 8740698681)) (node (lf 124651) (lf 29972568076) (lf 124651) (lf 124651)) (node (lf 215327) (lf 6697972254930982) (lf 215327) (lf 215327)))) (node (node (node (lf 10231303) (lf 217441) (lf 10231303) (lf 10231303)) (node (lf 61699755) (lf 27688737816) (lf 61699755) (lf 61699755)) (node (lf 10891859469) (lf 32264720430) (lf 10891859469) (lf 10891859469)) (node (lf 62772939) (lf 7330462296989704) (lf 62772939) (lf 62772939))) (node (node (lf 27690344070) (lf 24470383644) (lf 27690344070) (lf 27690344070)) (node (lf 32664022707) (lf 52465692) (lf 32664022707) (lf 32664022707)) (node (lf 8600134121530516) (lf 34145369166) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 25579782195284) (lf 11426506755086) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 11015690987656) (lf 48842298) (lf 11015690987656) (lf 11015690987656)) (node (lf 8809174868251802) (lf 17475986545694) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128715) (lf 17068231530560) (lf 128715) (lf 128715)) (node (lf 34291445439) (lf 13494292351036) (lf 34291445439) (lf 34291445439))) (node (node (lf 44386949) (lf 17069305270339) (lf 44386949) (lf 44386949)) (node (lf 25953919136) (lf 7894103744345128) (lf 25953919136) (lf 25953919136)) (node (lf 62247653) (lf 15348108648484) (lf 62247653) (lf 62247653)) (node (lf 203051) (lf 6909079025907754) (lf 203051) (lf 203051)))) (node (node (node (lf 10760713) (lf 204141) (lf 10760713) (lf 10760713)) (node (lf 49629837) (lf 8739488605966360) (lf 49629837) (lf 49629837)) (node (lf 32132931275) (lf 17072526508078) (lf 32132931275) (lf 32132931275)) (node (lf 123629) (lf 8386818101245960) (lf 123629) (lf 123629))) (node (node (lf 75283) (lf 51199006) (lf 75283) (lf 75283)) (node (lf 24608853655) (lf 13219120837660) (lf 24608853655) (lf 24608853655)) (node (lf 108183) (lf 8738530559816758) (lf 108183) (lf 108183)) (node (lf 65400503) (lf 8175712672446478) (lf 65400503) (lf 65400503))) (node (node (lf 12803069781130) (lf 122915) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740695583) (lf 7049677465744414) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 17481623705672) (lf 65119) (lf 65119)) (node (lf 201987) (lf 12116654317604) (lf 201987) (lf 201987))) (node (node (lf 15828072088710) (lf 17070927179860) (lf 15828072088710) (lf 15828072088710)) (node (lf 5840189336935760900) (lf 17477328738344) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62771943) (lf 16383600024618) (lf 62771943) (lf 62771943)) (node (lf 203069) (lf 8386823469955120) (lf 203069) (lf 203069)))))) (node (node (node (node (node (lf 9735) (lf 213313) (lf 8175717504284722) (lf 9735)) (node (lf 7661178405) (lf 17072546181216) (lf 7661178405) (lf 7661178405)) (node (lf 15694935983236) (lf 8740315387177000) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770887) (lf 31197024312) (lf 62770887) (lf 62770887))) (node (node (lf 22722974343) (lf 209263) (lf 22722974343) (lf 22722974343)) (node (lf 16241463478412) (lf 7473263518194712) (lf 16241463478412) (lf 16241463478412)) (node (lf 27836386959) (lf 25012237366) (lf 27836386959) (lf 27836386959)) (node (lf 17074789935) (lf 8177086256685064) (lf 17074789935) (lf 17074789935))) (node (node (lf 40708755) (lf 26213914654) (lf 40708755) (lf 40708755)) (node (lf 16930540709030) (lf 13769684058140) (lf 16930540709030) (lf 16930540709030)) (node (lf 8670640303869078) (lf 7261748993757238) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64868023) (lf 7331837491841038) (lf 64868023) (lf 64868023))) (node (node (lf 9998691925767188) (lf 65111672) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8471211567) (lf 8738527338591262) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 8951425916250184) (lf 114335) (lf 114335)) (node (lf 209815) (lf 6626916047021092) (lf 209815) (lf 209815)))) (node (node (node (lf 99987) (lf 211277) (lf 7331843665856572) (lf 99987)) (node (lf 14107828777) (lf 7469964983286808) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872708) (lf 122926) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333388969) (lf 6695219449309192) (lf 31333388969) (lf 31333388969))) (node (node (lf 40704651) (lf 199041) (lf 40704651) (lf 40704651)) (node (lf 8468059663) (lf 14177439071260) (lf 8468059663) (lf 8468059663)) (node (lf 21273161) (lf 33334816826) (lf 21273161) (lf 21273161)) (node (lf 17487022116046) (lf 13490529011724) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 28493292676) (lf 12804414010408) (lf 28493292676) (lf 28493292676)) (node (lf 10985779033828392) (lf 62953500) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 59093705) (lf 13768879804474) (lf 59093705) (lf 59093705)) (node (lf 33355371) (lf 16237689073684) (lf 33355371) (lf 33355371))) (node (node (lf 7821947101064334) (lf 13219146793018) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25684700831) (lf 16521170036766) (lf 25684700831) (lf 25684700831)) (node (lf 58915) (lf 17487014984788) (lf 58915) (lf 58915)) (node (lf 214297) (lf 6626778876502054) (lf 214297) (lf 214297)))) (node (node (node (lf 51712645) (lf 214359) (lf 51712645) (lf 51712645)) (node (lf 15965644998792) (lf 20421041176) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177645701663940) (lf 17479744648238) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 120427) (lf 7329775102217224) (lf 120427) (lf 120427))) (node (node (lf 20717067) (lf 14594741413912) (lf 20717067) (lf 20717067)) (node (lf 63267497) (lf 26862443548) (lf 63267497) (lf 63267497)) (node (lf 108227) (lf 34143796296) (lf 108227) (lf 108227)) (node (lf 16593398636720) (lf 8386818638116876) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 7656974857) (lf 51157038) (lf 7656974857) (lf 7656974857)) (node (lf 25685227187) (lf 7470652983365662) (lf 25685227187) (lf 25685227187)) (node (lf 6237280849675981850) (lf 8952248670928954) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64338621) (lf 16378094476330) (lf 64338621) (lf 64338621))) (node (node (lf 22051) (lf 15419385626688) (lf 22051) (lf 22051)) (node (lf 8740172337) (lf 24471694376) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 29972569102) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199973) (lf 8386822127777830) (lf 199973) (lf 199973)))) (node (node (node (lf 52236935) (lf 207203) (lf 52236935) (lf 52236935)) (node (lf 62218923) (lf 34131213336) (lf 62218923) (lf 62218923)) (node (lf 12502469133) (lf 33317492782) (lf 12502469133) (lf 12502469133)) (node (lf 121453) (lf 12937530994696) (lf 121453) (lf 121453))) (node (node (lf 12852745) (lf 42768412) (lf 12852745) (lf 12852745)) (node (lf 8527424342803602) (lf 122908) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 42567) (lf 63029344) (lf 42567) (lf 42567)) (node (lf 33484557013) (lf 6626775655276558) (lf 33484557013) (lf 33484557013))) (node (node (lf 79387) (lf 51216448) (lf 79387) (lf 79387)) (node (lf 42429610524) (lf 41457694) (lf 42429610524) (lf 42429610524)) (node (lf 25475669) (lf 8740318608402496) (lf 25475669) (lf 25475669)) (node (lf 17557083503806) (lf 14319999819844) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 13838868007) (lf 28505319500) (lf 13838868007) (lf 13838868007)) (node (lf 101059) (lf 7472303592996904) (lf 101059) (lf 101059)) (node (lf 62245573) (lf 14525086070822) (lf 62245573) (lf 62245573)) (node (lf 203057) (lf 8175853869497386) (lf 203057) (lf 203057))))) (node (node (node (node (lf 71301) (lf 198981) (lf 13081949796408) (lf 71301)) (node (lf 6587436553) (lf 34154301054) (lf 6587436553) (lf 6587436553)) (node (lf 20745735) (lf 8952246255009832) (lf 20745735) (lf 20745735)) (node (lf 8671741968485542) (lf 16247776401468) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022144137) (lf 202101) (lf 27022144137) (lf 27022144137)) (node (lf 6589011495) (lf 8740313239693336) (lf 6589011495) (lf 6589011495)) (node (lf 7825252091006094) (lf 28501911606) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12886153763527726) (lf 5217064030575628) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 76309) (lf 15419376713758) (lf 76309) (lf 76309)) (node (lf 8668436843023510) (lf 15418957791260) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765077) (lf 15417615620150) (lf 31765077) (lf 31765077)) (node (lf 31779385) (lf 12940775290900) (lf 31779385) (lf 31779385))) (node (node (lf 10069194215795726) (lf 13425310200886) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062196783) (lf 8738939655454750) (lf 17062196783) (lf 17062196783)) (node (lf 30255981217) (lf 17070110579788) (lf 30255981217) (lf 30255981217)) (node (lf 210187) (lf 13078728568868) (lf 210187) (lf 210187)))) (node (node (node (lf 5509637) (lf 218445) (lf 8317830725410876) (lf 5509637)) (node (lf 22726658697) (lf 11565285265432) (lf 22726658697) (lf 22726658697)) (node (lf 31325523653) (lf 13768341875758) (lf 31325523653) (lf 31325523653)) (node (lf 33481411241) (lf 12940772145160) (lf 33481411241) (lf 33481411241))) (node (node (lf 44899979) (lf 33337176099) (lf 44899979) (lf 44899979)) (node (lf 14914706983) (lf 44060700) (lf 14914706983) (lf 14914706983)) (node (lf 32401366729) (lf 27699223616) (lf 32401366729) (lf 32401366729)) (node (lf 32409246385) (lf 11426238319628) (lf 32409246385) (lf 32409246385))) (node (node (lf 8139287) (lf 15419379335208) (lf 8139287) (lf 8139287)) (node (lf 8471737907) (lf 15421642156060) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 8950599403475002) (lf 56988313) (lf 56988313)) (node (lf 130811) (lf 12254120535076) (lf 130811) (lf 130811))) (node (node (lf 7824008685366414) (lf 14593536337978) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13219823971486) (lf 8952244912832542) (lf 13219823971486) (lf 13219823971486)) (node (lf 124645) (lf 17488096066680) (lf 124645) (lf 124645)) (node (lf 212253) (lf 6626916315456550) (lf 212253) (lf 212253)))) (node (node (node (lf 43330181) (lf 212315) (lf 43330181) (lf 43330181)) (node (lf 14376787499) (lf 17062862806040) (lf 14376787499) (lf 14376787499)) (node (lf 8177645701663880) (lf 15418957791278) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 6626362533106696) (lf 29152811) (lf 29152811))) (node (node (lf 20725263) (lf 17068642594840) (lf 20725263) (lf 20725263)) (node (lf 91699) (lf 30089960476) (lf 91699) (lf 91699)) (node (lf 15725791765) (lf 122956) (lf 15725791765) (lf 15725791765)) (node (lf 64875251) (lf 11428945218574) (lf 64875251) (lf 64875251))) (node (node (lf 5047131659050690568) (lf 62998062) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25684694683) (lf 12528165346334) (lf 25684694683) (lf 25684694683)) (node (lf 128733) (lf 13769685110848) (lf 128733) (lf 128733)) (node (lf 33616410812) (lf 15966582919216) (lf 33616410812) (lf 33616410812))) (node (node (lf 87715) (lf 17480969944128) (lf 87715) (lf 87715)) (node (lf 11263474171670576) (lf 27692932136) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27576869) (lf 15352397864974) (lf 27576869) (lf 27576869)) (node (lf 208165) (lf 6697285597029418) (lf 208165) (lf 208165)))) (node (node (node (lf 43855495) (lf 202089) (lf 43855495) (lf 43855495)) (node (lf 62215821) (lf 12802243720216) (lf 62215821) (lf 62215821)) (node (lf 5984586550283110412) (lf 17070110579758) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 48883881036) (lf 16236078460936) (lf 48883881036) (lf 48883881036))) (node (node (lf 21240329) (lf 28505319452) (lf 21240329) (lf 21240329)) (node (lf 8470687271) (lf 13218583964700) (lf 8470687271) (lf 8470687271)) (node (lf 111315) (lf 66707582) (lf 111315) (lf 111315)) (node (lf 33354359) (lf 6697281838933006) (lf 33354359) (lf 33354359))) (node (node (lf 15481371) (lf 54101582) (lf 15481371) (lf 15481371)) (node (lf 99005) (lf 62995486) (lf 99005) (lf 99005)) (node (lf 24422941) (lf 8952249476235328) (lf 24422941) (lf 24422941)) (node (lf 33342017) (lf 6274247689784356) (lf 33342017) (lf 33342017))) (node (node (lf 5299825134215644166) (lf 33317492803) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 11428729413) (lf 8950047231737896) (lf 11428729413) (lf 11428729413)) (node (lf 60132005) (lf 14525087119402) (lf 60132005) (lf 60132005)) (node (lf 214327) (lf 14317294481456) (lf 214327) (lf 214327))))) (node (node (node (node (lf 71303) (lf 206149) (lf 16243057784888) (lf 71303)) (node (lf 14103629321) (lf 39860248) (lf 14103629321) (lf 14103629321)) (node (lf 52792967) (lf 47737902) (lf 52792967) (lf 52792967)) (node (lf 12673603213496360) (lf 11013942417416) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 7048439726935172) (lf 199555) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8468586023) (lf 17074682392600) (lf 8468586023) (lf 8468586023)) (node (lf 107089) (lf 34139077686) (lf 107089) (lf 107089)) (node (lf 32409243343) (lf 8383657542163468) (lf 32409243343) (lf 32409243343))) (node (node (lf 11416119813) (lf 17476666063902) (lf 11416119813) (lf 11416119813)) (node (lf 7664849433) (lf 26863505436) (lf 7664849433) (lf 7664849433)) (node (lf 25473561) (lf 8740317266225206) (lf 25473561) (lf 25473561)) (node (lf 33484559065) (lf 11427312061460) (lf 33484559065) (lf 33484559065))) (node (node (lf 5155429569463331854) (lf 14592999467062) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062194719) (lf 8950595645378590) (lf 17062194719) (lf 17062194719)) (node (lf 15491735330976) (lf 34154282060) (lf 15491735330976) (lf 15491735330976)) (node (lf 213265) (lf 6909078220601380) (lf 213265) (lf 213265)))) (node (node (node (lf 9705989) (lf 216399) (lf 8390123615475772) (lf 9705989)) (node (lf 31317118601) (lf 7259545943953432) (lf 31317118601) (lf 31317118601)) (node (lf 29180138181) (lf 13219120837678) (lf 29180138181) (lf 29180138181)) (node (lf 32407655081) (lf 5851894024521736) (lf 32407655081) (lf 32407655081))) (node (node (lf 72205) (lf 42807320) (lf 72205) (lf 72205)) (node (lf 5444222897855679502) (lf 15415736553500) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32267148488) (lf 33336389696) (lf 32267148488) (lf 32267148488)) (node (lf 32408720081) (lf 6626775386841100) (lf 32408720081) (lf 32408720081))) (node (node (lf 40185479) (lf 83502) (lf 40185479) (lf 40185479)) (node (lf 8202774043) (lf 32271024156) (lf 8202774043) (lf 8202774043)) (node (lf 47691) (lf 17067426224186) (lf 47691) (lf 47691)) (node (lf 66975475) (lf 11704633152550) (lf 66975475) (lf 66975475))) (node (node (lf 30249665177) (lf 17067437518906) (lf 30249665177) (lf 30249665177)) (node (lf 17480567057566) (lf 44063784) (lf 17480567057566) (lf 17480567057566)) (node (lf 124647) (lf 15349711927304) (lf 124647) (lf 124647)) (node (lf 220445) (lf 13078997004326) (lf 220445) (lf 220445)))) (node (node (node (lf 69127) (lf 211297) (lf 69127) (lf 69127)) (node (lf 10492233332311050) (lf 25809682456) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 61710027) (lf 26863505454) (lf 61710027) (lf 61710027)) (node (lf 62248651) (lf 12112896221192) (lf 62248651) (lf 62248651))) (node (node (lf 14177456166022) (lf 83484) (lf 14177456166022) (lf 14177456166022)) (node (lf 10774259140674578) (lf 47737884) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32939281045) (lf 30118821966) (lf 32939281045) (lf 32939281045)) (node (lf 8813030826419378) (lf 16376747580430) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21649239689) (lf 34134096942) (lf 21649239689) (lf 21649239689)) (node (lf 8809175004832922) (lf 15414394379294) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 108235) (lf 14182002497600) (lf 108235) (lf 108235)) (node (lf 33355375) (lf 25274906680) (lf 33355375) (lf 33355375))) (node (node (lf 20079519484450) (lf 15420057501768) (lf 20079519484450) (lf 20079519484450)) (node (lf 25953657505) (lf 33330098216) (lf 25953657505) (lf 25953657505)) (node (lf 30722629) (lf 28364587050) (lf 30722629) (lf 30722629)) (node (lf 208167) (lf 13079533875242) (lf 208167) (lf 208167)))) (node (node (node (lf 6558215) (lf 199021) (lf 6558215) (lf 6558215)) (node (lf 49635981) (lf 8738938850148376) (lf 49635981) (lf 49635981)) (node (lf 6020685853485732878) (lf 17070915889198) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 121579) (lf 7331286930716680) (lf 121579) (lf 121579))) (node (node (lf 18702447680524) (lf 34142485532) (lf 18702447680524) (lf 18702447680524)) (node (lf 25683650215) (lf 14592978742300) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 7260786921075766) (lf 111255) (lf 111255)) (node (lf 65400563) (lf 6697969033705486) (lf 65400563) (lf 65400563))) (node (node (lf 49102491) (lf 58803808) (lf 49102491) (lf 49102491)) (node (lf 8740697631) (lf 7893827524258846) (lf 8740697631) (lf 8740697631)) (node (lf 113365) (lf 15420031539272) (lf 113365) (lf 113365)) (node (lf 197891) (lf 8174203796737060) (lf 197891) (lf 197891))) (node (node (lf 31052353159) (lf 17070121873486) (lf 31052353159) (lf 31052353159)) (node (lf 11428727301) (lf 15415736571944) (lf 11428727301) (lf 11428727301)) (node (lf 29150791) (lf 15352405205034) (lf 29150791) (lf 29150791)) (node (lf 212283) (lf 7331292299425840) (lf 212283) (lf 212283))))) (node (node (node (node (lf 75403) (lf 213321) (lf 7331431348993084) (lf 75403)) (node (lf 7661177353) (lf 14588952197144) (lf 7661177353) (lf 7661177353)) (node (lf 14114132549) (lf 38958) (lf 14114132549) (lf 14114132549)) (node (lf 33483510503) (lf 7327988395808776) (lf 33483510503) (lf 33483510503))) (node (node (lf 11278859) (lf 211867) (lf 11278859) (lf 11278859)) (node (lf 14911036943) (lf 21218475036) (lf 14911036943) (lf 14911036943)) (node (lf 13040393801) (lf 27697650746) (lf 13040393801) (lf 13040393801)) (node (lf 8953355324476622) (lf 12253578421260) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 20440228996) (lf 44123688) (lf 20440228996) (lf 20440228996)) (node (lf 16257413673) (lf 17069305270300) (lf 16257413673) (lf 16257413673)) (node (lf 59093717) (lf 7894518477127738) (lf 59093717) (lf 59093717)) (node (lf 17144231350488) (lf 12939141607444) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 25677872791) (lf 32263466038) (lf 25677872791) (lf 25677872791)) (node (lf 34276212411) (lf 7473264323501086) (lf 34276212411) (lf 34276212411)) (node (lf 54887) (lf 8953900622737486) (lf 54887) (lf 54887)) (node (lf 212243) (lf 8386821859342372) (lf 212243) (lf 212243)))) (node (node (node (lf 18106885) (lf 214357) (lf 18106885) (lf 18106885)) (node (lf 31319216777) (lf 8948395816800280) (lf 31319216777) (lf 31319216777)) (node (lf 31325522569) (lf 14593515615278) (lf 31325522569) (lf 31325522569)) (node (lf 8460291869348008) (lf 8174062599686152) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 20199949) (lf 13426107645976) (lf 20199949) (lf 20199949)) (node (lf 17064495) (lf 23580) (lf 17064495) (lf 17064495)) (node (lf 43603) (lf 28506630216) (lf 43603) (lf 43603)) (node (lf 16593399697616) (lf 6909074999375884) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41758343) (lf 26221245486) (lf 41758343) (lf 41758343)) (node (lf 5658706694147429402) (lf 34154282012) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 42523) (lf 16521177376826) (lf 42523) (lf 42523)) (node (lf 65918651) (lf 15965240741926) (lf 65918651) (lf 65918651))) (node (node (lf 30115185310) (lf 13770118172736) (lf 30115185310) (lf 30115185310)) (node (lf 17071677) (lf 14591099690024) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 14522663326732) (lf 120515) (lf 120515)) (node (lf 217375) (lf 6909078489036838) (lf 217375) (lf 217375)))) (node (node (node (lf 18632199) (lf 218465) (lf 18632199) (lf 18632199)) (node (lf 16105366963338) (lf 28494047256) (lf 16105366963338) (lf 16105366963338)) (node (lf 14649955909) (lf 17069305270318) (lf 14649955909) (lf 14649955909)) (node (lf 62772907) (lf 8174887233413128) (lf 62772907) (lf 62772907))) (node (node (lf 14177456166022) (lf 26220194844) (lf 14177456166022) (lf 14177456166022)) (node (lf 12806297306258) (lf 38940) (lf 12806297306258) (lf 12806297306258)) (node (lf 8600133718083732) (lf 30120394836) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399539) (lf 6626088460504078) (lf 65399539) (lf 65399539))) (node (node (lf 14864921996436) (lf 51213370) (lf 14864921996436) (lf 14864921996436)) (node (lf 96829) (lf 24469072926) (lf 96829) (lf 96829)) (node (lf 104091) (lf 17480549963840) (lf 104091) (lf 104091)) (node (lf 34291441343) (lf 14318926078012) (lf 34291441343) (lf 34291441343))) (node (node (lf 60117669) (lf 17069324955720) (lf 60117669) (lf 60117669)) (node (lf 25953394848) (lf 16517682983976) (lf 25953394848) (lf 25953394848)) (node (lf 64344805) (lf 29973573668) (lf 64344805) (lf 64344805)) (node (lf 208171) (lf 7331291494119466) (lf 208171) (lf 208171)))) (node (node (node (lf 19149321) (lf 209261) (lf 19149321) (lf 19149321)) (node (lf 62225061) (lf 8950594840072216) (lf 62225061) (lf 62225061)) (node (lf 28105873039) (lf 17484844941358) (lf 28105873039) (lf 28105873039)) (node (lf 121573) (lf 7331424369671176) (lf 121573) (lf 121573))) (node (node (lf 13380115) (lf 12528863702046) (lf 13380115) (lf 13380115)) (node (lf 33199842983) (lf 13768878748700) (lf 33199842983) (lf 33199842983)) (node (lf 126687) (lf 8949636793922614) (lf 126687) (lf 126687)) (node (lf 66973427) (lf 8316450161850382) (lf 66973427) (lf 66973427))) (node (node (lf 8194897429) (lf 123043) (lf 8194897429) (lf 8194897429)) (node (lf 17062723127) (lf 12803049026590) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 7473269960645704) (lf 48671) (lf 48671)) (node (lf 203659) (lf 6626778608066596) (lf 203659) (lf 203659))) (node (node (lf 8104935117636742) (lf 17070935568468) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 30791799493) (lf 7473265665678376) (lf 30791799493) (lf 30791799493)) (node (lf 64869095) (lf 16795916888106) (lf 64869095) (lf 64869095)) (node (lf 205117) (lf 13080607617074) (lf 205117) (lf 205117)))))) (node (node (node (node (node (lf 9739) (lf 215361) (lf 8175854943239218) (lf 9739)) (node (lf 5513169417) (lf 17484863044704) (lf 5513169417) (lf 5513169417)) (node (lf 8036632260609156) (lf 8951421621282856) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 15971287879740) (lf 62770855) (lf 62770855))) (node (node (lf 27017941639) (lf 218023) (lf 27017941639) (lf 27017941639)) (node (lf 16243075667084) (lf 8951007156935704) (lf 16243075667084) (lf 16243075667084)) (node (lf 32132404879) (lf 25817546806) (lf 32132404879) (lf 32132404879)) (node (lf 12886153764588590) (lf 8317823746088968) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 47000211) (lf 14590448019486) (lf 47000211) (lf 47000211)) (node (lf 16930540709014) (lf 25789759516) (lf 16930540709014) (lf 16930540709014)) (node (lf 111193) (lf 7472855227863094) (lf 111193) (lf 111193)) (node (lf 8953906156129462) (lf 8388193296097294) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 9998691925767180) (lf 66649123) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8471211551) (lf 8949633572697118) (lf 8471211551) (lf 8471211551)) (node (lf 115297) (lf 8952250549977160) (lf 115297) (lf 115297)) (node (lf 222127) (lf 6697284791723044) (lf 222127) (lf 222127)))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 8317006091683900) (lf 6836920372497540)) (node (lf 14105727497) (lf 7892177451498520) (lf 14105727497) (lf 14105727497)) (node (lf 5911824443228325896) (lf 65073198) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33483510501) (lf 7328538151626760) (lf 33483510501) (lf 33483510501))) (node (node (lf 44898955) (lf 201089) (lf 44898955) (lf 44898955)) (node (lf 14914706987) (lf 14589757504540) (lf 14914706987) (lf 14914706987)) (node (lf 25469517) (lf 34140126266) (lf 25469517) (lf 25469517)) (node (lf 17486886587598) (lf 14315162738700) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 28494080644) (lf 13426111840296) (lf 28494080644) (lf 28494080644)) (node (lf 10985778093510680) (lf 33317492764) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 65389273) (lf 7472855764734010) (lf 65389273) (lf 65389273)) (node (lf 33355323) (lf 7331838297147412) (lf 33355323) (lf 33355323))) (node (node (lf 7824008820896918) (lf 13426116558906) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 34275686071) (lf 8740314044999710) (lf 34275686071) (lf 34275686071)) (node (lf 6381115388755739682) (lf 8953901428043860) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217369) (lf 7330466323521574) (lf 217369) (lf 217369)))) (node (node (node (lf 39131781) (lf 217431) (lf 39131781) (lf 39131781)) (node (lf 15966585310344) (lf 14176633773080) (lf 15966585310344) (lf 15966585310344)) (node (lf 7614145052117128) (lf 25789759534) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29153899) (lf 8174200038640648) (lf 29153899) (lf 29153899))) (node (node (lf 12328455) (lf 15419375140888) (lf 12328455) (lf 12328455)) (node (lf 63275697) (lf 19946524) (lf 63275697) (lf 63275697)) (node (lf 124627) (lf 54041676) (lf 124627) (lf 124627)) (node (lf 16593130201264) (lf 7331837223405580) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 9855475836790792) (lf 28505319470) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25685227163) (lf 16515264434206) (lf 25685227163) (lf 25685227163)) (node (lf 114397) (lf 17074691305530) (lf 114397) (lf 114397)) (node (lf 33618516188) (lf 23664291888) (lf 33618516188) (lf 33618516188))) (node (node (lf 26147) (lf 32262669888) (lf 26147) (lf 26147)) (node (lf 17070649) (lf 25008567336) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 14522663851022) (lf 117349) (lf 117349)) (node (lf 202021) (lf 6626779413372970) (lf 202021) (lf 202021)))) (node (node (node (lf 39657095) (lf 209251) (lf 39657095) (lf 39657095)) (node (lf 49632933) (lf 6556820569615384) (lf 49632933) (lf 49632933)) (node (lf 14649952781) (lf 14596199980078) (lf 14649952781) (lf 14649952781)) (node (lf 25028547102796) (lf 13487288905736) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 21241353) (lf 51157020) (lf 21241353) (lf 21241353)) (node (lf 93751) (lf 65073180) (lf 93751) (lf 93751)) (node (lf 36375) (lf 33344778336) (lf 36375) (lf 36375)) (node (lf 64342741) (lf 6697144399978510) (lf 64342741) (lf 64342741))) (node (node (lf 8141339) (lf 52528712) (lf 8141339) (lf 8141339)) (node (lf 50690747) (lf 27690310686) (lf 50690747) (lf 50690747)) (node (lf 25475661) (lf 8951424842508352) (lf 25475661) (lf 25475661)) (node (lf 17556546632894) (lf 15969267273796) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 13838863879) (lf 30115938380) (lf 13838863879) (lf 13838863879)) (node (lf 102083) (lf 7894516061208616) (lf 102083) (lf 102083)) (node (lf 62245541) (lf 14523476500522) (lf 62245541) (lf 62245541)) (node (lf 197939) (lf 6626917657633840) (lf 197939) (lf 197939))))) (node (node (node (node (lf 75397) (lf 200005) (lf 13494268229688) (lf 75397)) (node (lf 14105727527) (lf 34154317438) (lf 14105727527) (lf 14105727527)) (node (lf 5876288089845695494) (lf 17074686586920) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 119401) (lf 16383604743228) (lf 119401) (lf 119401))) (node (node (lf 11565309168772) (lf 205173) (lf 11565309168772) (lf 11565309168772)) (node (lf 8468586027) (lf 8951419473799192) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252632206) (lf 30112530486) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288819947) (lf 9776970865676) (lf 34288819947) (lf 34288819947))) (node (node (lf 11415071251) (lf 32263453726) (lf 11415071251) (lf 11415071251)) (node (lf 8739122729) (lf 32262619164) (lf 8739122729) (lf 8739122729)) (node (lf 23374361) (lf 17479207786550) (lf 23374361) (lf 23374361)) (node (lf 16271069753) (lf 13490531108884) (lf 16271069753) (lf 16271069753))) (node (node (lf 10069198377858070) (lf 13426115510326) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062196767) (lf 7472852006637598) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 17070915889228) (lf 15491736383696) (lf 15491736383696)) (node (lf 198925) (lf 14315683868708) (lf 198925) (lf 198925)))) (node (node (node (lf 9703941) (lf 210255) (lf 8388199470112828) (lf 9703941)) (node (lf 31317118629) (lf 22588444696) (lf 31317118629) (lf 31317118629)) (node (lf 31327621831) (lf 14592978742318) (lf 31327621831) (lf 31327621831)) (node (lf 31332864681) (lf 13490527963144) (lf 31332864681) (lf 31332864681))) (node (node (lf 53288587) (lf 26212317208) (lf 53288587) (lf 53288587)) (node (lf 14910508559) (lf 13216704909340) (lf 14910508559) (lf 14910508559)) (node (lf 32405562063) (lf 28504533056) (lf 32405562063) (lf 32405562063)) (node (lf 32409244369) (lf 6626088192068620) (lf 32409244369) (lf 32409244369))) (node (node (lf 14430743) (lf 32256378408) (lf 14430743) (lf 14430743)) (node (lf 8471737899) (lf 32267872284) (lf 8471737899) (lf 8471737899)) (node (lf 65385113) (lf 14181197191226) (lf 65385113) (lf 65385113)) (node (lf 128755) (lf 22053679140) (lf 128755) (lf 128755))) (node (node (lf 25946308249) (lf 14594750326842) (lf 25946308249) (lf 25946308249)) (node (lf 17480567059638) (lf 17074683965470) (lf 17480567059638) (lf 17480567059638)) (node (lf 117443) (lf 9639002118152) (lf 117443) (lf 117443)) (node (lf 215325) (lf 6697285060158502) (lf 215325) (lf 215325)))) (node (node (node (lf 51718789) (lf 215387) (lf 51718789) (lf 51718789)) (node (lf 14376785419) (lf 17475181239320) (lf 14376785419) (lf 14376785419)) (node (lf 8177645701662856) (lf 32262619182) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28087851) (lf 6696731277808648) (lf 28087851) (lf 28087851))) (node (node (lf 20733455) (lf 17480959458328) (lf 20733455) (lf 20733455)) (node (lf 15449482771) (lf 62938140) (lf 15449482771) (lf 15449482771)) (node (lf 6128983214411523140) (lf 65073228) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64349875) (lf 11703823127566) (lf 64349875) (lf 64349875))) (node (node (lf 9857679021583368) (lf 63014446) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 33738815147) (lf 12803044301854) (lf 33738815147) (lf 33738815147)) (node (lf 113307) (lf 7472856570040384) (lf 113307) (lf 113307)) (node (lf 17212680288444) (lf 16241460828208) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 91811) (lf 26894702664) (lf 91811) (lf 91811)) (node (lf 25954187953) (lf 28498241576) (lf 25954187953) (lf 25954187953)) (node (lf 30726757) (lf 14522665423892) (lf 30726757) (lf 30726757)) (node (lf 197927) (lf 8175029235770410) (lf 197927) (lf 197927)))) (node (node (node (lf 52252295) (lf 204137) (lf 52252295) (lf 52252295)) (node (lf 49636005) (lf 7260782894543896) (lf 49636005) (lf 49636005)) (node (lf 106063) (lf 17482429013038) (lf 106063) (lf 106063)) (node (lf 25028547102796) (lf 16373517938696) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 21258765) (lf 30115938332) (lf 21258765) (lf 21258765)) (node (lf 5588619561984091158) (lf 13768341875740) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114393) (lf 34156379256) (lf 114393) (lf 114393)) (node (lf 31780407) (lf 12938336301070) (lf 31780407) (lf 31780407))) (node (node (lf 15482395) (lf 55658068) (lf 15482395) (lf 15482395)) (node (lf 97855) (lf 33327476766) (lf 97855) (lf 97855)) (node (lf 24418845) (lf 17074692878400) (lf 24418845) (lf 24418845)) (node (lf 31769153) (lf 11429459545124) (lf 31769153) (lf 31769153))) (node (node (lf 5299825683971458054) (lf 33337176140) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 13576213061) (lf 7472853348814888) (lf 13576213061) (lf 13576213061)) (node (lf 118375) (lf 14525355555882) (lf 118375) (lf 118375)) (node (lf 201017) (lf 15966568214576) (lf 201017) (lf 201017))))) (node (node (node (node (lf 75399) (lf 209221) (lf 16380497262648) (lf 75399)) (node (lf 7663276581) (lf 12527360030744) (lf 7663276581) (lf 7663276581)) (node (lf 60661447) (lf 48788526) (lf 60661447) (lf 60661447)) (node (lf 6489412817325690920) (lf 9638995040264) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 13766483841670) (lf 201607) (lf 13766483841670) (lf 13766483841670)) (node (lf 6589009423) (lf 17486999256088) (lf 6589009423) (lf 6589009423)) (node (lf 10892384841) (lf 25818595386) (lf 10892384841) (lf 10892384841)) (node (lf 34288819919) (lf 11015017211916) (lf 34288819919) (lf 34288819919))) (node (node (lf 9712814068605956) (lf 17480961031198) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 16255315497) (lf 14183076237340) (lf 16255315497) (lf 16255315497)) (node (lf 31765065) (lf 8951423500331062) (lf 31765065) (lf 31765065)) (node (lf 17144231350488) (lf 6626089265810452) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21650814607) (lf 14594749278262) (lf 21650814607) (lf 21650814607)) (node (lf 17062190623) (lf 32253712414) (lf 17062190623) (lf 17062190623)) (node (lf 52837) (lf 17488066179148) (lf 52837) (lf 52837)) (node (lf 215313) (lf 7331290688813092) (lf 215313) (lf 215313)))) (node (node (node (lf 18094597) (lf 221519) (lf 18094597) (lf 18094597)) (node (lf 23800924809) (lf 7470652178059288) (lf 23800924809) (lf 23800924809)) (node (lf 31327621829) (lf 13768878748718) (lf 31327621829) (lf 31327621829)) (node (lf 33481396905) (lf 6203737748031496) (lf 33481396905) (lf 33481396905))) (node (node (lf 7608843) (lf 51195928) (lf 7608843) (lf 7608843)) (node (lf 90673) (lf 32256315420) (lf 90673) (lf 90673)) (node (lf 32271082190) (lf 34141699136) (lf 32271082190) (lf 32271082190)) (node (lf 32408720049) (lf 12938067865612) (lf 32408720049) (lf 32408720049))) (node (node (lf 48050839) (lf 99886) (lf 48050839) (lf 48050839)) (node (lf 16524801587) (lf 17072526508060) (lf 16524801587) (lf 16524801587)) (node (lf 63069) (lf 17479744657466) (lf 63069) (lf 63069)) (node (lf 66975467) (lf 12254388970534) (lf 66975467) (lf 66975467))) (node (node (lf 25812090008) (lf 17068651507770) (lf 25812090008) (lf 25812090008)) (node (lf 17480431529118) (lf 13216704912424) (lf 17480431529118) (lf 17480431529118)) (node (lf 118467) (lf 15352396292104) (lf 118467) (lf 118467)) (node (lf 210207) (lf 14315952304166) (lf 210207) (lf 210207)))) (node (node (node (lf 3936775) (lf 213345) (lf 3936775) (lf 3936775)) (node (lf 10492234942923786) (lf 26883428376) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 61707915) (lf 14183076237358) (lf 61707915) (lf 61707915)) (node (lf 62248619) (lf 6626774849970184) (lf 62248619) (lf 62248619))) (node (node (lf 27686409350) (lf 34332) (lf 27686409350) (lf 27686409350)) (node (lf 10774259677545490) (lf 48788508) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8600134121530564) (lf 63020110) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 125557) (lf 6274107298039822) (lf 125557) (lf 125557))) (node (node (lf 21649238665) (lf 34142485550) (lf 21649238665) (lf 21649238665)) (node (lf 8809175004828826) (lf 32253697054) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128723) (lf 15418957797440) (lf 128723) (lf 128723)) (node (lf 33349183) (lf 31180509240) (lf 33349183) (lf 33349183))) (node (node (lf 10280713976038404) (lf 32264783432) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25953925296) (lf 34135407656) (lf 25953925296) (lf 25953925296)) (node (lf 30722597) (lf 41985592) (lf 30722597) (lf 30722597)) (node (lf 197931) (lf 15965762908202) (lf 197931) (lf 197931)))) (node (node (node (lf 19141127) (lf 200045) (lf 19141127) (lf 19141127)) (node (lf 62225073) (lf 7472851201331224) (lf 62225073) (lf 62225073)) (node (lf 6020685853485730830) (lf 17483234322478) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63298277) (lf 8175711867140104) (lf 63298277) (lf 63298277))) (node (node (lf 18702447680520) (lf 26213899294) (lf 18702447680520) (lf 18702447680520)) (node (lf 25683650199) (lf 17066889341980) (lf 25683650199) (lf 25683650199)) (node (lf 108231) (lf 7471893155181622) (lf 108231) (lf 108231)) (node (lf 66974455) (lf 6909075267811342) (lf 66974455) (lf 66974455))) (node (node (lf 49100435) (lf 58769475) (lf 49100435) (lf 49100435)) (node (lf 17062723131) (lf 8738252460682270) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 32264722504) (lf 49759) (lf 49759)) (node (lf 199555) (lf 6274522567693348) (lf 199555) (lf 199555))) (node (node (lf 12529537205382) (lf 15421668114516) (lf 12529537205382) (lf 12529537205382)) (node (lf 5840188786643076100) (lf 32256333864) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29150759) (lf 15971283161130) (lf 29150759) (lf 29150759)) (node (lf 198973) (lf 8175717235849264) (lf 198973) (lf 198973))))) (node (node (node (node (lf 83595) (lf 214345) (lf 8175856285416508) (lf 83595)) (node (lf 14107824677) (lf 32252114968) (lf 14107824677) (lf 14107824677)) (node (lf 10890807817) (lf 54041646) (lf 10890807817) (lf 10890807817)) (node (lf 32407670441) (lf 9776433994760) (lf 32407670441) (lf 32407670441))) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 8468059687) (lf 41434140) (lf 8468059687) (lf 8468059687)) (node (lf 21274185) (lf 28502960186) (lf 21274185) (lf 21274185)) (node (lf 17487022118118) (lf 21511565324) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 14588969297028) (lf 44074536) (lf 14588969297028) (lf 14588969297028)) (node (lf 16257413657) (lf 17481623703580) (lf 16257413657) (lf 16257413657)) (node (lf 56994505) (lf 16518493012026) (lf 56994505) (lf 56994505)) (node (lf 33484820696) (lf 13488899518484) (lf 33484820696) (lf 33484820696))) (node (node (lf 25677872783) (lf 17066900647990) (lf 25677872783) (lf 25677872783)) (node (lf 25954184863) (lf 16520364727326) (lf 25954184863) (lf 25954184863)) (node (lf 58983) (lf 8741145926484052) (lf 58983) (lf 58983)) (node (lf 205077) (lf 6274522836128806) (lf 205077) (lf 205077)))) (node (node (node (lf 37032581) (lf 217429) (lf 37032581) (lf 37032581)) (node (lf 12117354301576) (lf 39869464) (lf 12117354301576) (lf 12117354301576)) (node (lf 31329723081) (lf 15418152481838) (lf 31329723081) (lf 31329723081)) (node (lf 8741766846058664) (lf 6203875186985992) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 9434638161548292) (lf 13770107686936) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 17064489) (lf 24441805852) (lf 17064489) (lf 17064489)) (node (lf 58963) (lf 30117249096) (lf 58963) (lf 58963)) (node (lf 16593399697584) (lf 7331287467587596) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 48053911) (lf 25812566062) (lf 48053911) (lf 48053911)) (node (lf 5660817894048293930) (lf 17488066179100) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 63051) (lf 8740317803096122) (lf 63051) (lf 63051)) (node (lf 65923821) (lf 16377557605414) (lf 65923821) (lf 65923821))) (node (node (lf 30115185304) (lf 26222827584) (lf 30115185304) (lf 30115185304)) (node (lf 8740696625) (lf 15415736556584) (lf 8740696625) (lf 8740696625)) (node (lf 120483) (lf 14525079255052) (lf 120483) (lf 120483)) (node (lf 218399) (lf 7331290957248550) (lf 218399) (lf 218399)))) (node (node (node (lf 37556871) (lf 220075) (lf 37556871) (lf 37556871)) (node (lf 46487205) (lf 30104666136) (lf 46487205) (lf 46487205)) (node (lf 14651005509) (lf 17481623703598) (lf 14651005509) (lf 14651005509)) (node (lf 65918635) (lf 8385993467518984) (lf 65918635) (lf 65918635))) (node (node (lf 3938825) (lf 26221245468) (lf 3938825) (lf 3938825)) (node (lf 16655125669538) (lf 54041628) (lf 16655125669538) (lf 16655125669538)) (node (lf 45651) (lf 63023188) (lf 45651) (lf 45651)) (node (lf 64349909) (lf 6696457205206030) (lf 64349909) (lf 64349909))) (node (node (lf 14863981684872) (lf 50364451) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740173341) (lf 25005945886) (lf 8740173341) (lf 8740173341)) (node (lf 128667) (lf 7473268886903872) (lf 128667) (lf 128667)) (node (lf 34290392767) (lf 15968193531964) (lf 34290392767) (lf 34290392767))) (node (node (lf 15690632610948) (lf 17481641819208) (lf 15690632610948) (lf 15690632610948)) (node (lf 99907) (lf 8738528680768552) (lf 99907) (lf 99907)) (node (lf 61196997) (lf 14525085546532) (lf 61196997) (lf 61196997)) (node (lf 216367) (lf 8175716430542890) (lf 216367) (lf 216367)))) (node (node (node (lf 19157513) (lf 197999) (lf 19157513) (lf 19157513)) (node (lf 62212749) (lf 32252139544) (lf 62212749) (lf 62212749)) (node (lf 32132931271) (lf 33348972590) (lf 32132931271) (lf 32132931271)) (node (lf 122479) (lf 8386955540200456) (lf 122479) (lf 122479))) (node (node (lf 13383187) (lf 13424767036446) (lf 13383187) (lf 13383187)) (node (lf 25683644055) (lf 24984450076) (lf 25683644055) (lf 25683644055)) (node (lf 126663) (lf 13218587115574) (lf 126663) (lf 126663)) (node (lf 64874167) (lf 8386818906552334) (lf 64874167) (lf 64874167))) (node (node (lf 8194894349) (lf 122947) (lf 8194894349) (lf 8194894349)) (node (lf 8740691487) (lf 7260783699850270) (lf 8740691487) (lf 8740691487)) (node (lf 115423) (lf 16520375737416) (lf 115423) (lf 115423)) (node (lf 205711) (lf 7330466055086116) (lf 205711) (lf 205711))) (node (node (lf 15829951136902) (lf 17483252431956) (lf 15829951136902) (lf 15829951136902)) (node (lf 28641168005) (lf 16520367348776) (lf 28641168005) (lf 28641168005)) (node (lf 61198023) (lf 29976719408) (lf 61198023) (lf 61198023)) (node (lf 208189) (lf 15966836650034) (lf 208189) (lf 208189)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd9c8a03486c205f9cb673484ce73a878a135845e6db83ba0ed84d284590f63609966744984a14d9cfa44684ba2e2869e1cd8c1606e89162a58e99446cb6a2dd83fe1cc84b943dc0d23038cba35283fe43d8b8a16d9119845dc3a74387ca74088ce4b5511b2e08e7601382ee1aa50f70348c0e0ffa1163524b3705f9cb673484ce73a878a1359d0e0e4911a3528656860852a73e869673186c63fb8ffa3bb8efe3f390f67458b362d18cd1860dcd21b083ba13584ce73a817e0f0848e4468cba2fd9cb61e2839249b98322e2a18273185d660a873237f8609860c69616d9cfa1769829745c38617585a5446c17e72d9d1214c8d866124ff74488ff53d4e13e7404f1f0d181a53c3d12243c4ea344a8fcd3a4c29e36dcf0e3d446c31b09cd12e7ce922a68ea11b0c6c27458b9e2ea8bda7404b9f2e78bce0e483be8609c3a05f9cb63c79cea1e286c274580a20269d0271382fe26686ca3fd8efa4468e1a36d4b9f2f68b9d85ac0de2824b9f05f9cb63c79cea1e286c27459d0e85aa18270e83927408b9e713809a0ef61872fd8c79843cbf631d511f441911d2e7c8ce01b87c22e782fe26686ca1fda10e3fd61830e4809213fa16a0ef614385086c585fc7ca204617b334858285c90ed85ac17e72d8bc2742844a36397a53c7c6c27458bda7408baa3c78bce74384f670e84ce728a16a842cc920e2813a233a1093c7c6c27458bda7408baa1f083920ef84ce13d84fa014809a728a16a70e9d0e713838a04e8c92233899a12a87f63eb912a40646c31b08f1e1339ce985dc0d20fd617344b8fc585bc3ee0fc802a2d984b93c7c6c21348bd613583920ef9c3a74380a20269d0271388ce3c746c32f5817e0e486c285b9ca21b09d0e324a16a0e284f62f69c3a740813a2338ba2842e10a12a616f14380920ef46c37288bd60e484fa73a86c21958666731a12600783bd85adca205f9cb6321852285a80d271146c313f9c3a13e9cea728838a2f5817e72d83920ef80160269c4e85a87921b0616b728817e72d839232185260fd8c0e74450fb083a1253c2cf0a43e616744a8f9d2f6c3920288bda0ef4cdf2338cdd3e9cefa3e950cf2d38f0a43361631f380d62448c0a20c4ca73298caa2b0615f1e28581856dca272d8c8614785ea73e6157160a1533e7912a3f042832e2804e0fa8b8a0138e0a0a08615129e1521299c3a32484fe743615304e84a1853cfa2852d12e3ec614707e85a11b0c2fe04e86c2128a1434458fed84fc7ca0288bda202613b1f280a22f6880d84dc7ca0288bda204511744a8fad3c8c00a16a417f0e484e613784e212f9d0e73a9c3a7288c9204e817e3c89d022f683be100845611c85867229cd27428be684d9c4e84e824a2e487ca26589aa7458e1e36d91163bc90d630b8836202613b0e281f60839cc619985d612b8fb64488fd216861371f29c3a73a821a0bf880a2048a3e2268a02837957a150853e7189c4673e833e0db61332ba89b584bc33a0de610f44890213c8c4e270e806e1399d0e2338ba21f084de73a84be728817e04e8c920e283923c883be2d68bd67458cde43a90f23bb8efa3eb902212b87f619586662669cc68439c4d3c8c4e270e84e674388ce2e884de12f9ca2324839211584727229d0a2f98f223bba12b43a8cdd3c8dd0e70e88ce2e887c204e8c920e29cea3eb90c612b8b4e19586663649cc6171820e7138f1f0bf95b905fc13a324838a0e4801e01480a20269d0271387c22e888ce0bf817e3c78f223bb8efa3eb902212b87f619586662669cc6745a12736785c5848ce22734611f43ca11b4488f8d845c74a06961132e980720ec610f08385c5842ccd63eb912a43a61070709c45840c8ce6ad5cff0e280b615083d972fcf2672cd13a3db5ca72f28e8d06cc1b200a81b56c5cd9e3745aff6c59aee24d9afd6c5c94a24f9b15727c0b22f983d9724dc927279cb21539cbd727c5261479cfd724dc92729853672760ff31c84722ed851183ec9de27681560578ac183dc15a32b84b92c6cafe2c68ec22ad8915410d10e4104c877229cb61469ca1320cc862d48c8183cc57a52560bf2bf898628e8a0971ec41e1019c7921dcb0282f485b21d885a28260ef32e8d4183ac6b2227ce7a39d8b890b9e0aa0d682e6013489322789e222460e71f289aa2f48811838ccb632c8ac1837ca5a0af60db42b8c3744c907530ccc362cb8c31835cada2688306834d07a4498f5d833cad20c18b12832cf5a44c90ad831c8a223460c32c18a0a3ad8ac182fc82224860bb39c8ec982dce7236985c5352ccba12e4d473528b6635160b30a791433db913a3d04f7f38187651a9ca5e0b042c73df90be45042b70b189ea0ad46a31a98abe1a860af3248cd182ac2720b88359829cbba31c60a32be82ce822609f33a8cfa2e2609b0ba834d825c9fe279a0930468895823d30a4c18b89822c6f68206087531996a1889925820c2620c7607f2b3894e234607b05281522b0607708385c181cc3820eb606f0238181) (ReplayFast.packedGroup 6 0x3d65c4f2b98b21711cf6e44e90056dbc26e381860d5e3c2ce82890fb0c290df3db913a3d550db2908e3540aca2a2c443af01e83ad3fecc163048a093fdccba34f4fef39c8fdf3818ec52dfcb7e2d980c60fd4fd32ed8c753e3cf8e44890f23344fcf85c8f8907dcc0207d4fb73f185813ecce223094faf0588ac1126c39e1264f9f3fd8f8d3d4ca5628245fb29782bd127c39e36885fa12783f93bfc39e43e4efb326855204f84a92cccc02119a175204c0b615083822cc83da2cb8b3a0ea881238c4b330e08f9e3e8912a44b8f863ec83aa2cc8e312c6c9e22798b193bcd1063fe4eef08385bb0e785b9390cbf634f4e3304f854212a45c70e785c5360c33e1d64b472b889b5204d1163e1477f00581a51b0d0a640a451f8598f85133d11612a44af5e4978e1af9559129c7c226687f1128c39e2d98b760ff849f00b85c9126c02a00e83fe2da85c90f8cc8e33443cf28f8a0906dcd5231e417f027a0e5019c17e72d86c210084ce728838a73483e206d9cea1e2806673e865e2d084a5019c17e72d86c273481b673a878a0f884022d083e201984ce728838a0e483ce1299cc619585ea16e85be00b8b6a0ff41b70f886c20ed83ba019845e7429cd21339ca20e2840205f9cb613e84f67439c3a8458c922e4813a84284aa7408fae3bb8fc2160877e0709cfa7189c4684f88120cf80d228f984a06d889a2448d810f8c6c2019845e7429cd21339ca2100817e12785ce8569cc638c83e2199849a73a84fa13d9d0e70e8b92128864a3f78fe23bc8efe43b90de3358c3223388363d444a31b08066117a12274243e338c817e133849e8569cc672885ce0e283e22d18c921699d0e3f384fa3bb8fee73a43e338c84ce728838a0f884fa13f9cea70e813a85084ad0f8c17e1b0806611783e236399450f8ce321b0806612783e20f9817e133a15a7289cb61489c461479cfa0ed83ba0e487324b28e4213d8146128a0e9390c49e1339ca205f9cb61479cfa1cc86c2019845e7429d0e2e48e320e29c3a04e84ae56c8fae3bb90ea05e8cd538cc17e72d87967344c8738c89e63904b433eb8eee3f085812cdcfca1d8d122436449f01984ce728817e72d839212742f30bc84a30bb804d127c5261489d127118c0e07dc0d20ff4067133817e3219c8a728838a1b08402734806607d9cc617583d63e88ef23ec83cf1339ca20e284a63f4866604e9cea13d9c3907dc06673484ce05f8c867229ca20e286c210081f673e85da0f58fa23bc8fb2129865e73a84f613e9c3a743813a32484a907dc06673484ce05f8c867229ca20e286c21009cb60f39d1232681f60f583da73f85ce0019c4612a8fae3ec8eee3bc8fc2440a1821dc878a73a9c621a2833e1d88ea634341f71339ca27448c9a0e286c2100817e72d8f9e3e88eee3bc8fc23ec84aa04e9c3a13d81f50f3c6c2019817e73484ce3219c8a728838a10083ce17383d63e78eee3f086c2133817e321840272d879616043cf05f84ce3219ca20e283ce12984a2127a18d128c6c2133817e3219ca20e283ce1238bf67349cb612a8c9274384fa13f8d5273a9c3a1e284a2133817e3219cb60e481c26db9c450f3c17e73484ce321a18907de15e73a406705f9cd21338c867229ca20e29cb62ce8b4284185ce17583ce731a18e3eb8fb63bb8efa3f08ef6860878a73a84f62cd9c3a07d820e04e80120199c4d863c4ce728838a0e484a612a865604e85be70e8d9e13d84fe2e761831b084ce05f8c86100a1816dbd8326db802e06987461cd8d3e2dd85bd6dbdb6e16e61071b09c8a05f9cd21338c86728838a1009cb6841800604e83d270e8f9e13d8eee73a8fc285761071b09c8a2ce9cd2133817e3219ca20e2840272d84aa3eb8fb23bb8ef23f08fa20f480aa02d9c46863a10673e618f12884ce05f8c8672d982a1e598321cf81a5841c77e1604fef3fb86c53f4c4ce728838a12984aa1998c9273a84fa7434f233ed8fa673f4b3705f9c8a72d839216e86ce1a29cfa734877e176990d128dcd21b08136133817e3219c8a728838a1009cb61289cc6175982a2cd9cea13e9d0e32484aa3ec8fb63bc8efa3e88fd20f583d22cf8f212cdc6ba199878a60b98321cc86a1128c6c200e84ce05f8c867229ca20e2840272d8392863a19273a878a60c84a216e85ce0f58f9e3bb8fc284144a304d84ce05f8c86728838a19584a23eb8eee3fb8b35864c6c204d803a133817e3219c8a728838a100839213e9d0e32484aa3ec8ef23e883d617385da16e868a73e618f04d84ce05f8c86728838a2ce84aa862cfae3bb8fc205f9cb61e586c2100817e860c58272d61071b0840205fa15e72d5b6f1ce85c2446cb7634f4eeb3ba801143dc5361604b3719586d21b19ce9133c17e72d84d270e84ce056a105133c17e72d84d270ea10605f9cb613586c22cd9c8a1179d0a134a11673484ce73a878a0ed83ba0e49b6e03490f67448d82612996614d9cfa4468b6633083fe1cf860206e89162788e3e38899d5446c392)) (q (ReplayFast.packedGroup 6 0x454509b4009109425d002439502f400902d3c5d0a63c54fe34418fe13cfd1063cf4b4f44a8b4d3bad12a3ba509344a90fd2d3d0c62d3508f4328b4d2a2d0a22a2508b4278a8940cd0962a24f3b4268a89275d08e2754f1b42489d53c1d08a275481f40c881d080cf3a08041433c68141004cf060044ef73bd8011133cc920e2a0ae13390e98d5cbe60f7c3860f76353098831f2be831d8d3ca2a2c4caee2c4608b2bea0891fecaea1fe5cc72c19cc58b4ca5e8b45c4f2c19c4d127cc1212741f70e581f53bec38a3be61770e5a17583dc39a83d5b172f59b15849c39e84960bb2c1a0b982dc39e82d4d4b0e68d490efc3920ef48031f28801203c7ca2034dab2638da9085c99208543fb0e583f90ffc3960ff4b272bf8b252c8cafe2c84b1f2bf8b1d0fdc3960fd43f30e583f10fbc3960fb49bb26189b926cc98626c48b31f488b1201c7ca201480b1f28809246cb022464b2b2bf8b2920cc7ce20c44bb0e684b9247cb0224749172c08915248cb0224849272c089253b0cb063b04ecb2c18ec9172c39e17245c30e785c116fc39e16f60770e7a0751a9c26e1a943572c283550d2cb0a0d2434f2c2834d0d4cb0a0d44ec72c18ec53b3cb063b3624f1d2a24d875cdfa8754b330e58b3182acb0a82a620338d8c868988dea880435b2c283598d2c82628263470c68a822396343097902b28a8aee0a7a1ee40a633f295a33b3188e2d8cdc07e04763332da8c758cbc25e17947fb2618dce1fe5cc73809cc58cacdce36fa1998c9ce5a3f76323339a21d8c7cbfa31f631b2c088222824feb3fa8f71219c86628263171d2827e18363131b786a9408cdee38f4f0f3358f0e408505b42f90598c3cc1e36b8c8583ac816831884e83a904d8c2c26e0af630736b8e358c0c26682661c7871828d8bfc36284862fb2be825a0c762f72b6822687262f308682b98bbce623978b8940fd12640f49a325e8226872a0d2268628b8a28c858bac10218da2e18b9cb8a7188dea38b62db33ba2d9405e2b61e64f6b4058f698b8cada089828e870a1c98b7cae68af62db3398b898b5cae6886626b187a2698b4cdf638f62cf05e9d4d3f7cb0a1d58fdd40dc2a240d62cb07a844607962c725e89a18b0c17a0c362bf2bf836e2c862bb2b6a0e7089a0e58adcf5a40262b3328a21d8abc6ba0c262ab20588518a9c2a23c9624b2b7a24984cca4284c5cfb2b69cf98a8ca5e38d629f38f8bfe282629b37b8e358a5cf763f685e53c0c0124298f018a4cbb62e2628f09682958a2cd522e7628703d829d820cafa1caa0813fbcb063fb61df2be8722820505f208a1dd3cdd0163cd4f2f3d28f2d0a8d13a417428f0a889c60a362831c9a25189fcae6888cafe0d8a22129bca8629b830989ecf4a4036133261a13189dc9422b48aee228a2723c98f3244e910e41790b623989c22c4627305e893607a626f3088a2e03f881624f885189ac5721bc8799899c9ea2818e35898cdf230e8e2d26bca0a38b8c6220c47fb1fe89ad897c5760f19f45895cb9e8958e3584ccdc684c620f287a20d896df862319d5d895ccee339a1e9894c3c6179487725688753efd10e3ef624f2c2827e0ba8359892c17a0c1624736b8b9d182cdbe2e246071818a061826243381a1a188fc26e29182b988eca9a2a786a9848cb0a84862372bfa22188cc90606c622f2c18e5a38187423b1622b29682b93fad1323fa622725e87da2674fd744e8fd5888ca522c8508744e9086275621f37e8e022e2621b2bf89622928b1d44fd13e41ad10e41a621703e829d884c17a03e9c2d883c2260a5620b2bf9c4d826cb0a1d4a099881cdf638d6203313a1fe2e261e71b4a1e587fcce63988e8d87dcb0a87d61fb28889522c461f71cda0992d1c9862d14f834058f8187ccabe3a54fdb4498fd987bd0b23d2d1263d261eb37c8dea2e261e73998e95878c17a28c80fa2059b5e0a789d63d0913a42161df34b8915864cb061d1834e2af8ec53dbe1923db61db39b8e6a2e261d72638e6a36a61d31549ff526dc98626d61cf26189ad42ed0be42e61cb0b686be0c261c70c2a1c33d68f4586fc2ce09690fa0c761bb450829504cc25a841412f04b801604c61b7396a1b32b98e9572dcc4e72d41b72fd8bb606d61af34c9c61867cdee2c18dba3708e5a86761ab0899cfb25e9cf9869cdee868cb063968ec5867cec2866cd1e3498b89865ca5e0ae619344e90a9863cb0a1cf827e0d35ca32979ca1862cb0a0d89c4d845cafe84560e7287897a839618337da1732958c6238f615f42a913744e9135856cc62363614306f8305848c74a09fa099845ca422b88b213fbc74e3fb5d032bf9d01841cafa1ba82de0c75c2b05e80fa70a507741da0eb44c9039734ca5e734507b4499079839c9a60a59d1341d91323d15d0f39c8dee2c1873a3b15d0b41d91323dc5d032939c4d73ec9a641e91263d78309734c35e09982b9731cbf63b05cb737b8b0630e8b8a39b8d1e3b05ca309b82b9722ce36718cdba3708b893d6d132) (ReplayFast.packedGroup 6 0xbb85c1968c25e09696b9941c25e96863fb8688e5a37e8e969418e998dcc27a8dc5d2f05e9d2d86ec22628782ce86e55f33778dda57c4b238fe8b2227989ea86463fb2a78a9a1d1a3fa97ac7463b15053831a4ca414903e38588498f0caf2205a3c1275d04227560e72b6825e83965e70b3a2f9978ccf62e765df28d80fa8e465db22c8ac1975c1a2951e5460ca61bb098a1ba8d46403205a401974ccf6145588b61f8ed262265cb289a5c9973c25a86ea2f940ac0fa40a640303ea401972ca1a28d951121fc87e2178a09971cbfe2fe8a09970caca26954f32848a1e28594f1546d51a28a9b3d96fcbd637465bb953a2ed96de5b6675654f2eea54d3e7c3aa3e786c996dd9ca3b499d996ccb0a2c1876d0a5c25e0a565af1f6a2c596ac72a1cb985d969cdda3779a2d968c25a5bb659f2578b25966c4b62e26597149a179852e14a3f16593208895a226658f2898aed962c6d295465873d6830d960ceb233f8d7d95fc25a9028f763868f4a883657b1ae8b9d093cf6e94b4243093801e0906577253817a2bb65732958c62222656f30083fd95aca4e881614309682ce28782262b6a1fa26990724209cb23daa1420c66567228a5634008f558d6cdae8d6651f2b98a4e947655f36ba299956d142820502f05e816e1fb902e0046557246a0ed954c7321eb654f2ed8b9d433d0ce03a8011952cc6e25d65478f388ed8a1c6428a16543031a33594fe19a3b0653b022a17d94dc7d22b0653316487ad942c72e942652f2b28b1194acd2e245652772c90aa439652336ba1e5947ce5a37ba1a63b087a28a68e3e3a6a51b3708dba2fda4f9945caca918a431944cec63b3a29a38f8e6e39a8bf62ee8b89943c722942c1960c94c5f1c58321312cc4a3178b89941cbc6374650372ca40993fcbc693ecca22e264f739c86a990bc19a90b88e993ccc6e38f64ef06681e593ac19a0c664e71d0a1da3b1640b0b7a40944bc0f644b64e340b8f9934ccd3634c8b89937c9b68738e8e08da4db2f2880992fcec23b18cfe1b7a4be23b60830b3a081935c2ce0c764d320c8a09933c19a8e364cb2b5a0c68de899d931c17a1f69d49930d00241264bf41b8f820c864bb3d59cb20a8a43790d831992ddcb20c864b32f4880192bc19a76964ab33b8809929caea371a479928c21a0af649f2088915926c2ce0c26497042826a17e649334b8ec18c8ccee8c8648f2289001922c096201648728182b9920c09691fcbd2203647b297a20191dc19a0c86473205a0fd91bca5e91acc6638f646703483fd918cf6e2c4645f396a45b37b8ec1915c5b636a645305e9d8d913c9e228082bd316cc5a2e2644b2538b11911d06a42d644309982c190ee43a269643f8b1a43b30d90ae2c4643727388e590cc70e0b7a35190bca820c6642b208896d909c0c6120642329289622ca641f3d68305906ce663a6641787ba0d5904c25e18ca20d903c7560d3640b1c7a2f9901c0962026403096819a0a4a3ff3d2a3a98feca060d363f7256a39d8fccc663214853205819a214a3a987ee1fa269485340f88518fbca4a2c863eb1f5821a26c63e70f98e0a30661ab86a828d8f8c0be04863df1d4a3d58f6c12200b82398f5ce723b163d33b18ec21b78cfe0c988ea8f3d06a3de63cb8338895234ca8223463c7744828d8f0c9d641088518efd05643563bb0ba83598edc08204863b300e8239215c8568ebd07626763ab3dd906644363a78878ec18e8e0e224388b18e7c822246639b898a3978bb8e958e4c25e18c829d8e3c816239638b02288058e1cbc638e63832938b1d8dfc25a0b383198ded04e41f637728ea2098dcc272013636f0d282ea1d7636b3078e398d9cbd220263632a088e5085c272085635f30383fd8d6ccca2e7466f19b90018d1ce5a3b251532b7822688387da454508f3c0908d8d0cbbe202628331a889187edd120a461bf2b88a3a2c761ab38689a585bcd2e851ce5a3b061138ca8ec183fc8a223860d72b4a34d833c9fe38f5c9f027880971ecdc63215153744a2c544ee2ee3b05133208888944bc62a8d0512b020808a26c51270328a09448e0fe320510f2bca345442cafa86f51072b6a1a90b9cb0a0b950ff25ea0d52bbcaee83350ef379a281417c95a41750e72bba1f90ebcbb20eb50cb0e6a16d431cb920f84e330e18e3142fc41a71e50a70e3a145428c42a72745af0e0a1110c8cafa0c843d30e183d116ac38e16a45a70e385a5168c38e16b44ab0e385a10f6c3860f643d70e183d50e2c38a12a47ef1f087ed1fcc7c21fc47f71f087f50eac3820ea43b30e083b1239caf223949a725e89a5267c97a267432b2be83290c6cafa0c643272be83253accaf63ac48f32bc88f123bcaf223b48e32bc88e123acaf223a43a70e083a53d9d0be3d94ef74488ef5407d12e4074ff344b8ff13e2d12e3e2505744b90ed413d10e4154f334438f313c1d1263c14f3b44c8f39080d132080503344c904d400d13a40c414344e81413f9d13a3f9481f400881d427d002))) (q (q (ReplayFast.packedGroup 6 0x3780d22465f132e99f067c3e11e3355f0b3288c0e355a2b17c1c06a81c5eef21ca13d7b6cb2e2ce8cd57a9c81624e88e54f1d3ca4f1804d7a8ca063b08ec630385fe0ff5e8336785c179bc07e9975e5b2908aea371a1cd770cd2a20b891521ec87a2ef808a2035c7f24da4ed499c9a6834a24948dcbb68e14b8f27089ce2c48f6e0c7465f12e814e14545670228bbe21e8809133e1a6396a1a237e86da19784ce2d7a6a68698e5a3b2a1a23808b8e19784ce2ba85661b68dfa88b87ae0128b5e16184ca98d85ca7ff93092e3d2662c1865e13387d286889f23968ac2012804200d85661b68e0237e8eca869a22e170a69216184ca13983fa9a586a20bd835e7a89e6e2e39e8214f9235499c6da869a3fa19784ce8688b7a800524b4cc918e477a0e64fb52432baa17d197c6da8688e023968eca869865e490a68a35887ad197c65e490c39a0e4802200f86da1618182140465f1b68566197839a0e786a20e483964909c7e7bb9f0a7c39eda14fa01249d52430e686da0e786a288b92424929dc286992660e785663889ff9770c70a48c5c7f19783960e784127d5465f0e6839e1a883967d8a00a8039f9e197853e49d44cf1b684ce1eb5c6f2f28bd22e75053251905120ec83a6bb5c6b71b8436107844e71a5c6f71b84421049c7d71be66e71b477f1df8181368c01e060467734b896636344cf19d84ce1638586869a22e36897a576bc17a6314da3648999a67595ca612817a18b83c67564b8f7969e6e1049ea5133c58e396a1a2279a6aa72986da9538b8e2d586761598e0227f8eca88b8cfa3a68b9e2b98bd22f585861318d4298d8da27d69f062418976225807e7e581361339dae7e69dda8039f5e10485425da5daf88b86da3968e9a98d8da21599dae7709f3e155984976bc65e65144cf7bb9f1276b9f0e15284cd7c1c6da159a22e3968e9a98d8da27d68ae62a78a9686889fe281891a0519f960058052069834e0d79f927c19f0e9ab9ed97e4df929a183b27e8865e3e68c928038f0a9a85f937e49f9a7cfa6af17699219aac6da8688dfa3968eca869a21e328a6a73a68b9e801caea3745f9706085117d6e0067e5a00a7c29f5a14f84125e05f5710f9f55804df0e1979eed7e8e0121979fa19a8cb9233446771b6a1a288b867638083f19a7c4121079ef99a5cd523f4667f0cb815606965170ab811d90ec03200da21d8acc9063504b63284a439159c6da8688dfa869a2b22ba85662d88dd29a58b9d159c5667f2c58e9a445671b6856619dc5861eb46673889d6d159c5661b6a1a2380a1a69a2a67e945866619d865a7ef466780f86667f26517869a516675669b3cd90c1945e22e869992299fa1a238086da9a2a2b22b98aea2a78dfa27f8a062798e5a3b293025e9a09e3088b9e6608dd22f4888a981835a945667f1b6859a8aca23a65166730d7834d159c6da15987ad093ca12093651767599ca66699be5b6894e289a515159c4961b6859a8aca23a2b98aea2a58e5a3b2a1a23808dfa27f8a06279a1a616184ca1638d4a83ba68a2e7802a00680420568dd22f482e6246892a25d889603986da88b856e166a2b288e8e5a3b28cfe64899465b6a43299f8f7a3cc8fbe159957a60e81f305e81f1159c19615962b31b68e5a3a6a2b2132a6918acc59a1b686a28688e5a3b28e9a32889e6869a3fa729a67227c8b069a6a2b280080421f48ac20bd835e1ec669b39686da3a6a69733d92f99a4c6da1eb668f0daa2099a2e54e31d668752995ae650993e64da683089a3598acc6da86889e63968eca869a3fa3a69ca68ac65879618f7199fc70e1c29695800c9e63968aea8009ca72ba8dce729a1cd99dcf5a0c0600399d8042800667b832830d99dcaea396a21e373a6763a3666f10a9ed5805c03a0925fff374a0163589ffd805cdd231d9ffd800c9e6919a672887803699b5fff800a0163869ffd800ce22385a00199dc9e698ea1ce2f2a673011804a887646700880268874313303a4650c0c30229c831199bc23a01387ca26c666b2ba8cee3738e8d999c8ea29aca6a2c4659331aa591998c096997c146060665b03ea62d995c14e0606653363890635f664f02680a226c664b2db8b7a35066473a6a1123a545e30e1838e17866433de906a3dd8afa06688163c18a7729d88e5907cf7205e8ade907663f28e8ae298ee1ce98e89b5369e09e3a64da316f8da63688ec598ec09e08e66372a68a9e1ab66330679dcd98bc17a25281e598ac08e02589b1989e2ee3a66113396a32284466238878ecd987c14606b6417905a20d40ac95240a4d8b2568d2e362661b30aa6174258f99414c7da2058aca41466130ba8351280c9ea28088950b8cb7637442730b882720d364e393887ed085c2e2085660f1cd8351982ca122b48f7272c8f5a30d90aa0c1a2c62308b118d6ca122b6894e05e8b122bb90ae2a0903230d88d68d689a540bc17640b6607241896d980c14e97fc07e06065fb24ca5f722888e974cc17a1f69d3197cccf63a665ef) (ReplayFast.packedGroup 6 0x60168a3189863e528507f41fa899a27c7daa26686f228a86da26ca1a2b5899d634d8f234b98d1964c11a9646897382a349a1fc19a228a87da24c57e604688f2f28801a22ce5aa21c75a3b16883257a1bda13ca4aa13687f0c9a3cea1b687b24da0c5a1dc57a07a687381288ce75f686f24d88e5933c94a228a4cda1adfd21319fa52d1ca3a2d1686718c990da18cf2607b685f28ea62a9fc685b72f81e92c6cd2e257a59e2c68b1da14cafaa1468573818ec1a14c8a206689369e9831a2728f3a3dc684f2558b1da12cbb631c684737389b5a10c6fe1bd9861a0fcdce33b8e9da0ece5a97c507f41a907d83fc8a20a89002272a0fda0dc0929f168330ff882e3038925a0bcffa0fe682b2db8b82383a799a09cb5e2db8c71a08c47e07d849172ecb6e1f38b7a1f49cb9a07c146a06c0be0696817185860637f85c551bc0fe51b681316187b9a03c87221ba136124680b201880284f808a2ef8491355cd563b0680771b8801a00dcc69a24f2f3cb81ed9ffc14606967fb3828dfe82767f70fb83f20368ff99fcca3a2d1a36626a480b21c912a202416705984b920ac82a0f367ef0e4839a14060a71248c4a82967eb0e785b20a067e721f8975829c49211f8c02829634321ba3419f8c8fa2b067df532863264a67db2f383bd9f5c58e1ee411320a811222567d354787da53e4277181861609d85c59bccbd29bc67cf096a4e917cc5f217b8a099f2ce063b349df2778ac14f0c7da4f044b312c86ad9f1cbd60ef4d8b34b8d899f0cf763d2a2858e9ce5a3a64d8b4178d8a2ad88aa314a3a59efc73a82e642790984919eec58e1eb642b1d087ad909e426048467719d8d7d4cec73a1eb53374cd933a0134893225a42a22467b70318125247c91e249882225d57e703e97e59ecc6425e942e32d582e19ebc1960c867ab005801a06967a7228819a0c6a7a38f388e59e7cc3e315a1d99e6c7ce2628a09921c9e692140e309a80e19e5c39e0e586119e4c9f2263a78f171861180de04280d88be80e678b226888e2efa17d9e1c0be01f81258ebc97a2b58f39475d1d6476804d46dd1ba46d804d47fe3ae21251fb47e91fe01365af3818dfa17065172b5a5ad7ffc4367ff62c32b7a2c18a1ca368a163a32a5a3a1943c0829454b632b28b61546e5ca546649b098a50d8e4ca368e4481f2b4a499080c98208047c71f1881d9dccb069dc467f2f4867d950c46295066972fda69599cc26699c5ea30369ea19e0ca4e8a6640f09fa40d417cb0641743af0e083ad90fca122b2a43d9dec2669de49ab28e89a99a3ca529a34b230d98b219dfcae68e047fb28f87f9947e51e740677b0d7a1f59ddce0237ea1da8668ec90f3c9860f348e324e881623867472b0a3a3057a3a1236c94e236a7467d75ea72289ea59dcc98a1f38a5e37b8a099dbc70e1c592719daced24c5676728e8ae2873676337b9bc172ecd3e2495c8f2af8e9971aced24674a632988a0942fdc6a72e90be7ba8432723675f1f287ce29688959d6c592319848d9d5cc6a35f650394090719d4c5921ee469b1a68ac19d3c65e141609329687ca1f38c6a824674b2c1898a1f3a73b381a73991dce662b05fb71c7a4754f0dfe677b85227ed53a324aa5724f0893225193a14f0d3c224e939d9d1d04e42d67439d08ede3b694219d0d3963b4939994ac7d21f3a52972edc6a72e9f021039f5195cc7ca1f3a57199ecaca99e9f5d9cfca5e26287ce37da73b09b8a099cdc26686567331d184cd093c24e0c7672f30d90ae439672b1f29e599c9ca5693c5017405a2f59c8c68a171671f16183bd9c6d37e1f693859c5d3e24ef87da4ff5133256913126acae226c467f26a880d19ec67e2a18679316cc46316510728791059c4cbf632c8b89944ca4e37ba5119c3c096691cbca85f5a434e6938a3b4939568eda4668e8ed2690670b005801a06e670764098f23b498fd9c0cd0a6b066ff0e7839a1ac50a30e190a19bec0c604766f79858c259bcc09685f66ef30083f19baceda60566e70b7a2f9414ca2e41466cb11aa6c99b8cf163e566df221a1859b6c88604966d7591964e9b4ced2594562758696223b496259b3c62a86e5b8b0669b89842cba284266cb30080c60fe66c732483899b0d67a59a8ed259d58a762698a63b498a19afcc0e0fc66bb03483ed9adcb022c296ae06698d5624c19a62466b33238cd59abc0c60fd66ab03183ed9a9c0c69a8cc020fd66932fd83f59a1caa62a3a5f199bced255a466f1479ff919ac66a19b661b2889a9d94bcbae3658db193bd56a3b695758fec0b27e8638730383f58acc0b20f760132c08b0a06c600f2218971802cb022c18d45800cc9a0e25fff2e68be298683a97fec0b61579fa32fb83d97e7cb022c18d523515f9b32e8c0e3535f930568d497d8d0aa7d7ca1294b5c0b4258fa9700cc0e85d5bff01a83a56eecb022c2815a03481b96eddbb67029bfe10d9bb96f0ca5e38f5bb76f09c0210f9bb56f0c42e1129bc17d6ca5629781297d5c05e81c5f3f)) (q (ReplayFast.packedGroup 6 0x3b28a0627ca7468ee6aa703783f5355ce5a37b8d568678e8daa8dcb639aa459aa7c98e2826a9b1a99ca209b8a5e37b8e5a8a6a45a8b48dba3708efe2fd8b8a184846a2df4bfb3a58c8638d8bfa8bb6a9739986d63a6636744aa365aa4cae244aa7f1aa3cbb63216a8b1608fca3e99ff93c8cf2238c57df300a17551bd46e03d97dd51bd46e53b480f2ef880daa1c8be20f87edaa0c86e2006a7f2948b29a8adae2a8a6a7b09b8a5aa2543e32e983e1842deb67509ec28429e85a9dd9de65b8ede67443e30f883b384783b119bc66e81c636f8db8769a9cc02a0068125a9bd5d25738ed25716a03a8097a9a9adfe67ca84067de6a6736585a9a98cb9a81c6a0f175aa0da97c40a81c4fab3ea8fbaa96c3da0018389a95cabe0d66a531c191090a5c6220a5513b34ba21e44e621728ca215a93cace253a34da92c0be9876a470daa2358f1e3c612869130a89cb20b3a9119e8c1a21bf83222e3a7a1a90ce5a9d18ec108bc1fa08b6a3fa8d889225d6a3b2f4a405a8dca562938975a8cc57e6276a2f00b803a06b6a2b6b79b523b69b596b8ea2a6b88ed26b46a2b3b58ede6d5420b08282f5a89c6da2e76a230e4839611f6a1f3508ec1a86c15a12e6a1760798123b49821a84e69a07a5e8f124848203183fd795de8e7956a0f8598ea28ac8b3e16a6a0b9f6850da81ca1a28999b9a80d7ae3b497a1864c35e0998dee86469ff021a9fb2f083bda7dc3c65e869f3264898609269ef5e98c2266045bf36785bda7ac2de098870e0ca460b2baa66a1828e8da79cb922f9884630a69e30759c59a77c0be048a57f00681ad940ca1e2b6a57e940a901a5ac392a5aa71da76c08a2f48dc685f456b0f18569a53cdf237a8b8a718a94da75cd2e91769d300a83f57c8c0869c75ef702d852e0f65e9b7bd9f221079edd795de56797844a7995e8f7a3843610b9ead7a3de9a10f9e8d934cffa93469cf1dca8a282145e737985e5a72c2a272ca435a71caf22b3a48d9f4c8a224d819e23aa2738a9a271541e7d254169c30828239a6fc74e9446923254a921926c94e918a4992a1cdde18ba25123ccfee38184ba32f8ec10c9c3260c889ce2748a822a188f244f8eb1a6ec942a5fa42ea46d0aaa4669b739c8ec1a6cc0562e488ce21087eda6bc6963526937a4d9ad1a6acaea371a1e5a69cdee91b65cf089a5cda68c226442699f1b78321a4bc26e37da795a49cc628b4691b0c98322271a919999c2a272ca92590bcf7a999906a27088ed3b3c19a72c82a2a5286de3b38cfe90b63a300c803e0694abb2aea3a1970ca129706517284a92d915cdfe91544a3285a515059ccc2059449b17a869612684a212e49af89889ad499cada49964df2baa4dd990c93e99048572858855454ca1e45464e7381a4e587eca1e87e60eb24ba0e929aca22254819a29a699b2908dc688160cf278a0cda65c19a06598d9a64c6f61bf9865a63cc0e3fd698b2509f63a5f9f61a34c19aa3488e9a61c4661654a6b2058a69a60cc4e38e697f250a949a5ec1a229c69773188c85443c9420668a22439881642a8a6a0a8910da5cc50e9f68501a5bcdf238f696b0098b89a59cc5a12457df03e97dda58cc4238f67eb16da7e9a57c99226385c1a56c6fe1c19851a31e8c636c695703d862a0a7695300d80421f381a6246694f3138c85a52c2a272c819a8d8c3260c889ce8d84a030468a01a19e86652a694718f94c9a50cc063836877065a875280ca5a28082bda4fc57a6206537262a535a4ec2ae12369372549aa1a4ccb5e2e08dd1043c10e837692f2b2899da4acc6a2226927066a42f90b89ce23b4c5f0b78c5da48c0fa07b4a6b3de9cb241a90aa29a88e529ccec23b18cfe1b7a6660c88a722a08b1291188e9a47c9422b38b1242a9cb20a8a911912cace912691b29c8b11a45ce061d08ecda44c8a290dc19a90d66673de9cb241a90aa9994c5f0658c5da43c82e28263531c882ce8d442c70b18329a42ce5a99aa32aa41e1d6866690308989a5a3fc0220118239a3ece5a99aa77526ec9b626e8a3e84f67779dd8ec5206c81a42357db5f38ed25f668f7017a8f32e9a071026c09a09268ef1f693cd534c62618f94d119fc09e19f68bf1bda8bda3ad09a3ea636726ca36626d51034159101537ca5a08d94dd186c39e0e58619a39cdbe91568e3106a3f9841dcb284168df0e7839a1a868db026a7c5213c81624b884d894c2621c8a2518a5c2621c8a1de0f1a295a35c08e08f68d341b8f820c647e31f8908d82cc25a82c83193facfea1a168cf02f804da32e2b60c35d3f05e9d3d7b3c17a1f690fd754cc827b49ebe78882fe2669d529229ecda31cb4e444685ba168321a30c57a07b68bf1bf98557edc2de7ed55e7577892e57968bb03481a541fc7da41fa471a2de62a06054df1ff912a98aa64e0294b1b2c68d2e2578a962a6891627f8ec1535d4de24b94d591cc92e91c623f086a23da2cc63e97364b792d9005a2bcac283888b192ec19a228a4ba0c368ab15f9555a29cc22) (ReplayFast.packedGroup 6 0x4118c3636da1a97b2cdc67b24f07285819a0ca4a7b03e819a214a3aa3078e3e375a6423c18a7a93a49cb2b782ce2bd88a224da7a693aa8d22728f723aa8f39a76c2ceacba249222ca4e8868962318a1722b88c8627f8889a46c95e9df67cb2b682261c1aa521e3a5cd8ffc7569f25faf066893e205825a8ffa2157dccdae8505de77dc9de61509fad3cbc25e3cb65872b7817a0b3a586822653b973878ea684bd33288d41222c88aac78bd294e64d385aa4d147fca161f6892e20591fd98bc62283960df008a8fe9fc60cb012802608ea7f1207c2ce20790de0c76097297a17231889fe321888aa76889981de0ca8b05f6f22189757c7c26e18487323bf5e7b367a075794de7a10f9e5129ac19a29aa97ea465eff37c8c3a38f5ee73cda62d72adcaa7f69f6e1019f1d72adcaa7bf84167b95cab102842e7d3417f281a096046817e83750db72a9c821019c7127ecaea2619e5a371a13232190da1f28bbe027a8fe27e8df237aa9c22e2a2eeae96c172da8e0ab04c5c618363db020a3d9b03c6d21cc87b1880caea2908dc68806c0b9178dba34c649b2b3a499b01cad20b3a4628776c03188abff097abfb8bda1c288364e705ea859725c7429f28d269395c3f7379c961549c3dafddf7210d9f45afce8027215c471e69c468286bef7d29dca1509f8dafac7da83a6957097a215973c2ce287a5cd8e6c25ea555c6f7968dc62ba9c6e8e64e030fca6be380a1450d4c3560d48a062afa5e90bdc04201282f694d6be736ba1b5af8c0feaf66bdf253912daf6cad692764b792d87990a6dd120a669a32b6a9a1858c2ce8586bd72b7a4b98dac0fa8da6bd30dba375af3ca2e9906bcb15e80fa06788a207ba2a623966472ba8e5a9916bc7258a1bdaf0c57a067abbf205a2713cbc0fa885857a0678f2daeec57a067a271aedc9328356bb32b38b11aebc2ce9756bab15e8d0a9f462df293a2ddae9cca63a36ba324e9f5dae7c9e68af483b2308839ae6d89e63c8ede3b698fe9179901ae5ceda5326b933888c31901cbbe9016b8f2f9842602d8542702405b0a2805a0416b8b2f88c2a434a16615190a1abac65617244a701d84a53c4cf120416a0f07eaa0d30bc5ce1724baf2eb8842110aaea3e48f9a447909636c8b3e30b6b872f99c097b4ce1e5315eb3ae19eb23889ed1ae1ce1a3859ead8c4cd9e8c4627b89e87998d8d0623dca3619bae6ea60963cb295a3c993cca5637da4f1433c0d206b40f303c90cdae0c6da97c640f9038abe3f761bb0df837a099a3b9409c6f6188a1b92d2cada08986ea1af91091cac0fa24f81e50cac262379872a0ca48ef205893e23b42031f08baa1fb901a409911e36c8b4a36582023ba6b7f3b68ed66736b7b3b49969a30c0e6a306b77089a2c5adccaea84c8dc67968e8e027a4d9adbcdc6290a299adacdee8f561f72b6a901499c226287926571fc17aa448f2671f49eb0d9a1f627aab51ad9c07e048ab6300a81810c1cada0898305ad7ca4e0d98b29ad6c6d63a56b5705e83021aea359ad4c3668825ecb9d98b460278ae228e9eca2c76b4f3428eb1ad2c92a86f6b472b7817aa1e6b432bd8ada25e82da8bd8e4e9586b3f2ba8ac108dca522b98b1e3719e5a84c82367b2e3423215d4f20d87da2529d4e9229ec9acecdf237aa09dacdc1961cb8321accc6a21ab82ee7a0687703985f972fe7ae72fa87592ec2ce05e893692e6b2fa448f55831c8a2930a0c5acacc5e253a4619ebc6fe9eb6b272958e3dac8c71a3428e4e3ac6b1f2958899ac6c90635146070e78396181400f003800617585aaa96cb3e0f75cff2fb8c9a151aa5938ce1664459cfe2ce8e31ac5dfbe7e0854277d5c0b0f69c0a3096273228a2722396b1333daa95ac3c7528696b0b2519f5d15ac57615a6b0718d8226040a3c5ac0c1be0a46aff1b7a3d6218414b0528181abec6f61ba99f5abdc39e0e686b5abcd6c61f696d1abbc98e17168bf37782621c38a2e06682de0cae6420ca56e715e98fd5a6c15e06b4863218a8be5b986e65a668bf1b886f25a7673b2c1a739449c26a44948631baa8bd032c8620328831abacbae7d56ae709b82661d648b383888f622c67e30d0a7e1ab8cae62c7636b2058af228c897a0898ada87e829236b8f423d390864108dd68daa2a9ab7c97a8bd8f6a3c64f5391c8a222b3a44531dcc7a31d8df63d44bfb2908aea2fe6adb358aaa1ab5c422716680310e84227b865477df840a7cb44b3396a8010bcc04e0bc84b1927c94a1f6885588dcd229276163205893e066a545841c9c68418f552a6ca5e37b82662c2836288d8a922a68a9e282a45a8588349a9fc362a9f6ad3297a4f1ab3cad25e36acb357aaa1ab1c33e06c6ac3017a2b2147a0715efd7b65ef8ede5ec6abf2e99f05aaec532344660f0d9a60d8f0c81628da3c23c68e2236da215355cae63556ab71ce84cd728dca21a9808209265d7205a5d5aacc3667406aaf09282bdaaacd2225963238c88d5a85164479118b11355cd569df67471d4a3d6)))) (q (q (q (ReplayFast.packedGroup 6 0x6082da089893605ea24a74d8f562c5900239182f5831ca4ead491614f1c20204c92ca293ab5248242034b682022b987ca79682de0c58afe19582f63918e5a22993a283a8ade0ca53a30b78ad60ca48a722882de2bc918aa94919d0cac25aa1442039df892a2b987ca79682de0c58afe38486564b68af2009804a010803646093c6096897a287a4ea0bd91ce3dc8f763918ada850822630d8f4a3ceab7690082922298062080413304c916e0ca93a22bfa9029a692da1f28026012804200da73e79691b64cb86be2b6a4ba4c9432b4b6a9029a693a22bf82de19587ca009804a01080368319e5a2b982f6396819a4f4a4224f193e24e78a160ca60c783191e296986be2b6a4b9831cafe0b78656822a0c6391a41f2b982f5831e4220b78f723dea41e41aa4cd4e8e9029a693a204c92da463aa12ac7a0c65036b1f8478e4e22882de2bcaa538eb8f727ed6a134e893cda40d3a204c92daa40a7ca4bc697b2bc88a22b7a2c205e81823d59b72400690346391929089bae457918245f918a1af82da8b087daa3bcf62413ab459f2c362740669b4e892da486921e1f2a42248292064688ade05e86be0b6830e3d8904ead187da6cede5a48453a36ce93a2195a69a297877226287ce3b6922e37ba73aa22669b6ce93a21ba82de3b6a57e9a6a0c688e669b09382529dc931595fc9424b660c71f3898a297a73a37b8772195a8894e8c1326ce91624b687ca4e89e5a3b6918a4678a1237b8e5aa5e91654e8d3a24645b3b3b6931604c87ca49491924579e5a4e886be0b6918a7d790ae3d6a2c24605253099a77104cd2da04ca57e2c2925209489c6097a0c69a6933261d9b3a29593ee4ea8adaa3b89a19a6c1324b6a57e494825e83182523b6a69a8bd8f5a42b9f5e4e8941e8c999219a6cb0a88e8dee9e68a428c9932d494d2529ca92e1969c7ca79693f1494d2da04ca57e287a5a61739876295a0c61af82da441a2f60898adaafe8dae3d78f5a26886363d290ae32182924948c66501aba24eb5253496925220f9f5d831d1de3b6a0c647a65a796e91b21af82da441abfa36b862218da3f2491657f0a18a4e61d9bae95fa5a64fca5bb4789ece6485c8f37b9c8e62b65a72939876097992195fc2866eb8a4e61da422410a1c294dd3a6b009321870e536097862287065374cb90fe4c961c30b686be009804a0108036afe93c68b0a1c28855043009804a010803646d91d647391c60978622287a21603e87da3d390422136423258a57104ce422195a53604c8afe2b982f6396a23a2d291e904cc1328478b4a47741331f29e5a04c9cb242aa57e83a93f24e8a0d595fc2de1ba825a2d2824e4e891e195bc932aec65374b6a4221f2922e3969e5a2c1921219591a20bda2f62b98f5a486920a42babb5908c2861dc8eda908a2de48664230a187728b78eda477a7ca847641f2bc87ca4e79e5a228a3ae4e9623b1f29e5a4ff611f1f29e5a4fb60eb1f28026012804200d9e5a47560c7009804a010803646d87568695f5703e90357b3c622afe5c8f869833a7405baf1f28026012823a26a5b2f3999b2d6ceca4237da7996cbcb0a0baa535630cb2262fce5a0bd58af2bf8a4e9e658ab9ca802695b588b11da9fd61dcdf661ccb0a09fa79961bcaea26c585b0b3a41e93558572ab8aa6282577325199a157ce176185549f3238ba6334a11e7d5548fa848b11522ca9e7234b2b3998b29346e69aa484d173458b3a34654835d99b2eaf59b3949de5ba3a64b2b88e8e990b0c7ae1ee833ea06420303a82010a6d84a1cd873e49d8366908a376275985661b987261e82c2520825e03e8b2a293988618c82992cad8728dd987a2b5a42261b87da2858b2a560895e05ea0ea61d42c361ca37661e8ad6908986e1f68a16099aa7e294958225782c205e9876039a0e90a6d48a285829a128548b0899581521d58a56387da5655427092801695f49d749da68e275503720587da228884e40d88e5275d2760d9a376908873e1d19d02ad48ae69678a0e2c9892a275949e509948652294925238af639382da2b5817a1f6897a83149d75dc95a2569957e562958e56595f25648af609780fa1f6897a20589d621357735dc985e63b98ea96998b2633825e2bd863203e9bae8f057730b6977262e985a62f98ae62aa4122bd8e4e228a3ae3d1577308980fa7b398ca38598c143fc2da28c87da05e822643f545b622945a03e9771622c0f603f948549dd8469f587a20d787361d19276a34835e51f957a0d789faa9482da28aa57660e527749e927656094826229886880987a089a9019f5c6da9f55c6f9ca9c6d891ccf68916097256a095a94c22661069038d6987171bca4271b68d36148ed261368c79f18c8595bc04a092646b71d841a7b863ab11fa56e124637b1029fdd8b1e1f6add8baaa3161ab37da1a98aacdf691a61ab293a46971fc93671f5faf41288d5214c0fa28b825a2148e227eb503b8b1a37aad14e170898ada28b903a8aa8e22385828e744a90140ed03a) (ReplayFast.packedGroup 6 0xaff93ed25fc97e3b78ece8b591563818b06463919a28f93ee2d2a326486519b28d863e0b687ca9e69872094921aafe86eaa2c93ee086986d456c7ca00987ce00d8a4a49189626e651578b5910f3b5940d3b3e2d6477497f26287ce296a73a3b58ede8b5940d1f8cd0603c828e04c87e223991e226287ce2928ece44391929ce897d443cb4a3b5921e5078e0661c4ecf6488ed65078ece464825e96e47e34fc80f20a38d0604c802628f87ca2ba89b2012823a3b5941e19587e22394d0704c8b7a2e08b6e2d7a08d28bca3e0fec7ca009804a2ba823a26c40f303c83f9239d4163b7940503cc13203c828e34186564eb94161f891e228b91926eb93f223993d1341c13203c8d060a3504f099a829341d41625fced650740f30a381324b683fa44380f2479897e2bf86562b98e5a1f882f63f7915e8329041260d1e625fced647a48e72b787bf1f689a103cc0f21ef892e2058afe1958ae639687e20bda326832a1c2aee91651efcafe1958ae639687e20bd91828c9a0ca87040f333d80f24558ade0b686be1f2a2c292e8f624138ed6ad1922e9c589aa28e821a062a18a467418b18f80fa87140f3009804206082da1af88162bc87ca1ef803645693de50888a224b8ade05ea2c292e8e4e3d59226a5e82a2400a0fe0d888e625f89826e19b823418d02048919a0628ba203c9b5d455ced64f8510f0fe828e04c92da4ee910e3b593bd443d1c61af939e2b7a4ba481a27e45f91c68c9a0ca94d47df26287ce291a7390fec28e04c92da0fe8ede4bc43fb50293ba288893a47986be0b68ad22c490ae3d6830e05e93dd0a3c1324b687ca0098b6e2d780364e587de4939a420fe937a0498c7e30880fe89b9d06411903e36d90b20a3938a44390e50a3c7ca9c6a37626a8362086917a190828d0feda421f781324e4924e4e592da0108b6e00d9bea4e291564c783fa4a081ae18b819e0f19db56fac7ca00987ce00d8a4a258aa7e6e6c11e2235a4348082de04c93964b69a426e2d38a289a91e4df5a431f7924e4b691c24df9c7e03f937a8b59391455e3269d04ecf19587e32c18ae6396a27e0bd47df4e481324b68ece4e69a4247082da39392464de881647091562bc87ca1ef8026010937e06088a224d817a2b79b8a26a821a8928f560a8a0fe40088e63418d0225f89826e0818a06487de1f85b8b4df8ade2288af24e1a71a25e92e3930ab45491c7ca1f392e13b3c6563b392464e252e32928962a4a52474dfa2d64de8b061f48e5a2628ae62b092da009804200d91c20bd814a05ea27e45e81224a081ae03e819e7094ecf04c93964b68942289910e3b3a0924de8b1242a82a24a0819e7a9937d3b3d10e4b689421f287ce45ea34e3b390aa03980fa0a8937a31a8896279937e2288e5a3b0928233f819e23a510f2b491c13b3d17a4b6894204c93968d390aa42c8f4a8e4931e38192da01080363b3920206b8acb1d58fde09faa55080c19e4a0413308092f204c916e4b682022b289421f29e5a4b8a34e42b8f5a46c82da089a24a4b549d70b7a7cd274d0aa95b44fb44d89d23ac413304c84fa0d798aa9cd49bf796824913ed10e487910e13e89d626f82022a28262501a0c6969510f13e89d608081324b68aca26f91f606682622a2858e4bc8942443a9ba0938cfe74d8c6229accf635f49d7275813219580262de804291784ba992a9a61638182a5c49d71b6813126fc70e1c4922d04cc1324b244fb297820204c92da010803613e931e9cf987648081aa0de9b8913eca5e08086564b68b7a26287ce0108b6e00d89be27584fa9cea73e37d987691b81aa12e8d4e491897229a894250152470468c6e9d74a6b7089b9a6fa85529ad44fb4cc99224b689421b780262de804a0108b6e00d8c66a69a092164932229a91fa0d7a7527a38d4e13e8d7d275c9be08086564b68026012804200d89d64cc8942491a9a68249f1e4d1932247e871e29a52471959922275cb82012a40126fc6562e0804a26f9f1e9008b6e00d92460fe89d57c7c04200d835e09981ae0d549d708093324b68026012804200d81aa47ea76e06689427789dbea5f8422105a86126fe4ea08092da009804a01080361b79f1e4cc894226f8a06099a17247e8a6a4c849bf93a9f1e49182024cc86de4b68026012804200da7724d18e4e4c989be47e89d6067857689d91b526fcace22889422bc82de066a362a4789be3ce5f1f29780262db803609b8df6860a20604983f67c782bd93ac6566488b820128b6e00d826e37d83f69e36463918a4d5900c26e37dac116cec7ca6ce60c795f824d2b2caca4778ada8475d371f29e5a4e94acb2b48aca83a53c73968dee2de8b6ea874a8b0b782da468420304c92da08093c62a2a7ca4804a8b2bfa73e4c786562bc87ca0c582de066a9ea3e09e5a2b991c20bd9386391897a2b68a8a228937d4f1e68e080ca4e04c82024b29bae4f1ab5248453c74b6820204c92ca4f1a0c622880266eb804a08f8afe1958af2010897a2b59d020d991a2)) (q (ReplayFast.packedGroup 6 0x60812245893ca87893a5458c25e1888de62bc897a287a20e3d090862059352456cae66cb4d3b7409309341d1be05e935529ae42241043534c28a6a293ab524e487ca009804200da42206083524df937a470817a341836245e9bae04880fa9c69c35341d37e05e87ca8dda71a752435390880f24b68026012804200d8366ad7a11624a8d0646f91ce47191d60d4a77a28581867d5915d341c3668458026010818290880f21f28d064d59352931935d341c04200d81ae0d44a6b08080f24d8938a1cd86ce9ee820250149d308092f10a3ca2291c82a227442034c28202341803601081aa2c380f24b687ca1f38d3a2598a563188896039828e2508a6a4829b3a2b38a124688b1205e91574308f360794a6b1f29e5a2508a6a83a9c7e4f24a6b7d790aa430a6663cd8cfe07b856e29a4d3b1f29e5a250a57234e819a7829da645593564d787da4d451571f29e5a2c3837a743a716385928e4a287da4a14d3b1f28026010920a6ce92061f6818291491a1341cd062c3896e00d804206a92da2c3921e4f4837a4664d0703c93662c3896e00d804206a92da2de8b6e7438d3a341819a4874d072509e0e4878d0650742032e0804a010803641382ea080873639986d21aa81ae89385c1080d30a4b689421f287ce455937e2b39e5a4e191c2284817a2c490ae43090323cdab469c6937a29593923188896039820207951574c291564568eda507515b4c287ca79691564b689421f38eda88e93e247a9f5e42b90c240c8f36ad1a7162958c6222580e607c857a4ab5157ac3904d414c57a9f4504f03c92b93b3ca562254e170688d0a1cba42e0c94d072508eae7d8a5a50a3c19a0a34a8b281a46d28bc6de93549d70898295229cb166cb46630608ecd0d4c2ea9834133342872678140f304c930a03c92da0d488a619848cb2c188c9229ca263b491e2507a73288b921e4a79922b0189324f446630d480f204c92da198a68e46491e219587ca009804a6eb8ae6229823e4fc941e940921e0d98b268fb892aa0993ae0899e1e788884238548a72b98afe6304663501835322986624f3866222991de0b6835246380f219592da2bc802601088a22b7817a24d81822a289d628b940e4fb8e4e25ea5620c14a8b463802600d812225993aa03e9c39275d1de2c1a732133a22e396921a1b793320bd86322baa5ce4fb46630d480f219592da28986622a2a76a2c1a732133a22e39686de0bd8aea275a6e63dd9cb23d290aa95b932690493c9275e732289920a275a1ee95b4a8b0b68a26460a56e42a9cb271aa73288b9162459a1de45c49d7009804a01080369cca22e484a41247e48cb9cc98bd198c6622b391cd198d2da03c835245789428d390aa72c89d6468a73223245f324c91cd0d4c8a60d485f24f3435317c80f24b683522a286de13386612a2c94228991ce2b48b1242aa94a48248cb3b491e9198ced24f8435303c835e0d4866203c835e19592da2de80422db80360a6873e06783fe12e81ae3539d9a767854676a46637c780f10d4c04200d835117cc8a64b6804200d88ca82485f20c582de06a8662289a91d198c2de009804206088a2477925a05e8936066a9ca3c9a2ca74745f32328a5a22985f2455921917cca8a2328a5a009804206092da22880f204c8af22e0898a01287ce00d8a262b3a56e42a90ae3d685f24688b0a198866a0b2a3ae41391d519acd061d1a671198ce4e9cc91e917cc6560b6817a8b09b766dc866a4009d3a19885ca17c9d452a2d2da24d8026010818222888a603c86562de835e2a291a24868ad205e8a2695b90ae3d690328b088d61ae8cca1638abf12e850d232c8a603c92da01080362598abe0d78a8a06a88ca4689206486817a414904e48448cb009804206088a21f28936066a9ca7499e0a42a88ca05e91c643991dd2afc8a625992da010803647b915a26588a62598abe468920605e9d4d2afc0f2010803609981ae0d28a9e2afab810d4c74606b8351456c8a6259915a4b6804200d91ef0c581aa466c93692b515b4b688a6259904e009804206093ee47689328b3504f22992da1f28a462ba89b2086915624d904d455c0f204c8b0a099a732a0a873e7c7504f2a291a2486817a96348a703ca68e2294d07863904d229c8a603c92da2bc915a341915e458918245f82da2b78b220d988a2467a376393918a25e87da4b84d074568026010818222980f24b68d063b38366468920643f9bae4844ecf009803604887ca01280428dd823e3b391c647587da03e9c5d3b3cece70a93a53b3c22674b4d07473920a4e7836603e893e8dd8e164f248a72bf86564b683164569bae9078e4639688a634193a247693a603e9c7d341d1ce4f8a5024f24a4b009897f0108181229c8a646047e34eb8c22498428f06791ed03ccd0603c828e1f88ede3b3897e292a2d60b686be4cc918e18986e2824925a15f879a4028f5a8b093cd292ca4a0a191560fea2d64fb515718fabfa097a2d64cc4a4b2968a4a28f8ede3b39332534918e) (ReplayFast.packedGroup 6 0x1a6504311890414a7ddf27ee9f7e2049f2d4a5c2ea93d528f34ca45d4a2e91a03c5287332a3a54a0d39215e929d192c64a1b185ceaba50cf0518906433527b2e48be2431a3be30a52730abab628ed525b359a605413c07a41348cbaad88c947fcad647f524b2b3abdd491ca1eadd522f28eaa91489cba2aa1521f066a9b9475c992475521b287a1f5482c8aa88d44a72ea84a546fcae696751bb1f491bd39dce7646e520772e80f12aecaaa2ae51fb94a80f126be966829460703c89ad0a0c6060a0502f1f0902d236cace23651ef291a4dd476e80ea0251d727da79146fe95203c51bb37fa8e5467cae697c519b2b8a85d464caeaa0f513f44f88ed463cdee9d88a5e133874249b926a60a918e9a398466128c667bfa172ab2aaa2ab68d2e0fc976a60d983e24e9caa7d39fda622842201950df437a2c1463c56e864a762743982e5a586da1ee836a90c984655e9cb22b490aa43998363189849460e5b20ff80da85a517f11aa6ad45dcdf23009bc145ccad2918481f098881d459d4ca08995d1458d9c63b499b9456ce7691550f71e190f5443c28a041504f2eca4e20eb5043031a3853d4c94a33546931d7829a1db413f148813e9b142131a482128494eab10684164364e173aa8e167a684161099f013aaceaaafd842e10f9f513aadede7b5844a7ba4e1710184128de4b5b2c28ac227d834d1fdcba23c387f52c9c27ea054b23160a1520f546631989e7e1499e69198c5321469e8917ccb5a8cc431b4ca932e3b68ede6489a2e68aa19e9178dee6858cfe34ba33e68889323d49a0d06aca5e0d7a44104cc57a24da4e503cd04e03c81324b686622c881aa47091deaad831a47a85f2385431baad831906ac0f20b38b2219881324b69b8a03c82ce41381324b6aab606a8a262b489422c490aaa47a97e4f8872e4a241ab00980424138182aad803603c831606a8b224b68b7a2db93ce503819a05e8d4e4a58d0a74a4b2341381ba4c046634c0904e06e866119acae62c9aae2294836d198c1321988ede44346634c0904e03c81323fb8ede47793324a582ce377a08a189a2963dc925a30d86d633da83a2e78aea4f38dae4fb924aa27a0924ea431b3b492ad03cc0f247d831a19a8eaa4d88b224d383662b9a3ee009917601086624d54b2319a80f23aa831a4d8813247d904246f91762c8934e18f8b0a1f4898a2b99bae3968fde4d78ac24c68ada08982ca904a0e63d18dae3d6a2ae86d50433b593753aac31a4bc915a47d4d3b00980360488042060917a4df91c270a937929aca068f7466b47d8b0a04c8e12099866a29a8d3a294a2fea0a4d3b29a91f619aa77a0c68132443938929ad1f619a826601080361d481ae8ee466b47d831a03c9362294836271380f24dd813219a8ed64d3466b2c28a520d88e1219a8a9ea91431b0c691f5274cdde0979085229caea6cb435b86ea6110c6c13238480f201080363b7831a4d3a7420ba87528f78a0606b83590c6c1323b480f20c6a7324dd431b04c8ed29dea73247a919e6cb86d24f88aea9a093fd080e68e6eb413308091f64c289d24b6813234e831a229939a37bab6aa6d8a6a62b86de33fa42209491c28589379229c31a34e89d24c29d0e47aa68e2b9a1e688e9f72467431b2748ae604c8eaa274930a2938b1e24a90424e18d3a2bf82024b6819a229a2de0b2a73e4c782620c6937d410e72a4c24eab27492daa919bae3aa918a09691da27293c93aad30a2748a4e2c7892aa9192da410915e287819a47391e29089f56471431b2288af20c68f723dea3ae41a8eaa97d50432b689d24c2aa462938b1e24a8d3a4b69042228a91205e904a2358ccaaa55043460a5228504d3b04c89d22bf820203c92da4d391be0b3a68e45d9bae4d78ada2b982f6391832a4d541334c289d204c82022bfa73e341c7728b748a72bf87d22628ae691d41334c289d208080f24b68026012804200d81324c688a64cd4a6b4f19309229e4224c9932224b88a64d18deeabfa9b662b8cfe49c8252aeb91b9229d32690893221c1819a933906e3e091ba0d4c2ce0c841bb2b9ab1104cd26e00d8b6e0ff804208081ba1bd87724b68b8201281a204c85ca1d69dda76f85d677841334b681a21dc80362db804208081ba4b68b7a0d48d4e1da81324c5435339987d22748afe2628ae62b0930aada93c61a3a5f1080c2024c292da0d488a629a918e494940e47793ceaea929529ac20222983521dc930a0a1837e4778286009804a010a11e265822608f93ce0609d2d229c3524c280f24b680260128d3a0d89bae08f88a629a8d064d9ab0e5074d07293987603c92da009804200da42206090424c5ab0e4d78d0606b927a089819e7464a6b467ab0e45d48a70d89bae1f280260108a6a45d915e464918a9088182460917e24d817a1f688a67634a6b6eb8a4e61d916229a91e1458ca4e61d80260129bae08f87ca0109162648932e9088226060932674c9321458d1624569365458c25e1888de66eb8af2009804200da422))) (q (q (ReplayFast.packedGroup 6 0x8883de5e645cb0f59b620029b9e01c80026f190426fd84aa6fb8b9a10f85aba988be23e690963ec45a76fb89f22769bfa38e8e1e5ea44ab118a6a50f7c1923ba43d70029b9e0009bc626189f627680e610e828a0af945e52e83de6fe899a6f884aa1199bce0f581d66de43d7025a3420f544ab6fe89f22769bee38e9ed10f7c9da00289f603982be6e7828a10e945e01c80026f183a23a19bf2a3d8f961b083de6de84aa6e381ca20144ab6fc80e60e58aae2aa898a26489ee27680d2051804e0259be24899be64338cc612a8b326fb889621094ad12ac98e2628986124a9664c843df10e8e86276800a27d80e60af9b9e0a2945e0e8816a142858a530400b26189920029b7a09280820279b6206f9b8e12a8e860f79bf912adbe22ec9b7a01a843a81c8f961b080026f183a26fca9b26fb8b3214243df26182420a1899209280826d8843a0279be22ec800a6de806a81c8f923f8911e386864e94b85ce169400b023a9f1000c002261800a2ec8ba62e69be26fc9bee9c3887a2d69b790f4c20e6ea400f0cf877d002c3de000800a1759bd226385ce26485ca1a29bda1958f923bc9351002c00e6de83de3e18ea2859800210284aa6f6800a6d880b28ac83d22fb9bf616a9b8e14b880516ac5aa201c4ea6f345ab16a880688c45ab6d883d70789be5002c4ea6f38f020f583d22cf800a02d85aa6e39bd20e793553c0c52e6e3a81e201c33e6ea44ab6ea800e6de83de12a9be201e8f923f88f868598002102878e19182863df9b9e448828a6d893566e380b619ba3560f49bf66fb852e6f387a6358847a165400f10280020f78f868598ea23e584aa6f8807a20183820038d826e782fe1e38f9d360c082a7c47a30bf95a9003dbda0039ba90f0ce12193400f1f087a208f9b9e44383c227c89f61849bd2175800e07e90a63c0865602d8d826e3510f26389929c8423f2618992020823d201cb5a00044ab12a9b7a26188064439b624d8c8728e2510f20380012d6db62203c1be0759b8e6ea820e6f3480712a9b7a1029be6201808a20348076f99b7a3e690962618b5a6fb8be630a88362014b5b261887a203c1da6d844ab3e690963e58f16102898602584aa6fb887a2039b6220d805e02c81062cbd10e0a187ab3df9b9d12ac9860258be630a8c2620d8e1e91f9bf90f7c3de10289861ea400310289860008fa23e284aa1eacbb22e99be26fca70e6ff9b7912ac0023e88f8a0f7ea5e014805e01c9b626e792e26ea40036f785da102898612a8ea23e180028d583de6fb8b2ea97807a0179be221e9b61000c40a261800202caa5ea989b622ec9bee21e9be1169e95e6f444ab6f785da10285a60f5852a6f384aa6ea45a71699bda6f785da27c89f60f086161028ab22ab8aaa2a48b3e4d89bd216a9d1600283d214a871a1b987166f3990e1ea8ec62d696f14d8c9f227d83c2185a95d12ac5a66f687aa6f785da27c89f60f08616102898e26483d60f7800a12a85c26f444ab6f785da27c89f60f086162ab84aa1c686e63b19a05169dbde17689f227d83c2185840a2ac8aae26389921ae86ae1729bd219684aa169800aa96535701f898a2648146a3353531e386c54b8c986264823f0ab823d448c9f227d839e0e5a7966f49bc617592b13dfc986264a8d5277c9da2774d13a3a8d113bfe13ea36a1cd308cc227c44eb72d48b5634f4b172549aed1a3c03601081a5083c33e1e993523df8e664d4833e1e98efe083836eab1837a25785963ad876a1808f7e27c8b1623e8b022b0a67e1a3810a12284e63a64eb70cf87a6ab18b02240837a2c589f20db8a5223e8a064b8895e165a23208391223ada67e00c8036034810a12284e60ee8cc688753530cf8efe88c87a64d4876aa6d87594d4c33e1e9820e0dbaac63bf837a25785962948b16240a2322c0826e8f998569e5a79a282931a263a09eaa55347285a2253dbcf6e31749ff27f8ebe24553370b3a8593bfc33e1e98efd242cb0227b890a2b053333b59b09083c7a60cf820e35d8eff19a8379083cefe1b5820d4cbc02e00e81a5083c7a60cf875a1d9837a08389da4cb420f0cfaac61e9a7aa2cc859611e93320de8f7e1d9875a2c0836eab98a521848a0a8c2820e035a0b699f824a2b88ac14ccc33e1e987661d6aac62ad890ea15532b2ada8554c8cbba374512383088fa2c74eff1e9859611eaac60cf836e0de8a523bf82be27d80ce99f81a605793213bfc7a60cfa7aaab18efe055815ea7c93213bfc7a60cf836e0a98efe0de8a52448aac54abc05e0e9a6e2041512306980d600ba7aa2c0824aa7ca0be2b8a5c64ab8b1e2c088fa255869a06091213bfc7a60cf836e0de8a52165847211e8b32ab1875a1d9aae68c28e061848efe9e0932a4cbca922aba85688c8b1d4cace062c0a73a8c6a5c6035a84a069814605685114c8c37a2c08ae62b08e6639687654c6c75aa1587654b8c69a2828f7f3df87594b6c3aea3ca04d1a7cc9a151869d4abcdf637b87691a7e3fa85383891a6c69e) (ReplayFast.packedGroup 6 0x1dd9f811e8ce3e6f08a4e0dd478b15085527e2477f72b842a7fb47771109ee11a2c992abb465b297a2050eccba60ec8cd516bcba67c385ad194c33e0de464f27c89f6183464b1bc86fa64045c72efaa8116ac79655745a73238cdd13dc39a263898a32ba2910f4c41e0f444a700a8d490f7c5ea8d74383263898a93f4247116a6ad08fcc9a01a8be23ee909a343409b112858101ac52680040030009bb201a988a0009bb2263898627c89da0269bfa2f58e3e374409b0269be201a9baa08f9b9e2668dae6fb898627c89da6f58e3a38799c1026c986000a1366ec406b6d8806a6de83820759bcd01ac0026ec84f60009bb226189920269bda264898e2ab8ab201a86b217085ce1ab873217a9bc60919b7a0e09bce6f5878a6e782fe56c42470e09bce6f5878a10580026ec8392091988a4d59bee6e38be614b8b21091c0026ec80920e09bce6f5878a26189926d883de0919b9e0a294a90f7c98626489f6276aaad01ac98e26485c60f7806a6de83820009bb227c89f618484a66d88086116aa0901adbd26f680026ec89f227d80921699bd6184806a117a9f901ac3826f3878a01a43df16a9b7a0009bb213f83dd01adb620009bb22ab8a926fb806a1749952ae09981174c98627b89da84d8895169c3826f39bda0009bb2024839262293566fb9b8e6f5878a11285a61169bc62f9852e1758b21169c3826f39bee11280026eca7c616945ab26389921719bd20e080026ec816a1299b62021aa0a1169bc66f585d66f68d821e89b9d129c0e66f680026ec89f62769bd616a898626480990e0c0026ec898e26484a66d884e21379b7a6f685d21619bd619285c62038381192c4a66d880026ec84e26de84de2ac8aae20386ad174c0026ec84e61378aae2a48e9e6f584a66d880026ec84e26de84de6f689f6276a8da16adb9e0af82fe0a29429129c0026ec808611b84de139a7c62ab8a923a743d32f99ef50f0cb9a1048be630a43a32ed8d6a31e421f14ca8e1064cbf60f4406b261821d002d5ca08999bd000dbd60009bc600283c26f3842e064806a3e48fe20e843d3263898a2eda4f90e8dbce0f49b8e0349bda1e283a10f4c1c207281d26de9b626f983a701f80c611aa6d90e8cc020fd83fe11a85ce6d8864607582860a287aa6de406b0f09bce10b83a60ea806a2e99bf1064c3c200283a214181926ea406b261807a01a9be29c39b79064c1926d889860f483e30229a450f4c1926d883c20029bee0e89be214080026f180c60f09bce10b8b9a0ea8f923f8807e4b89b9e0f48836048828619343d30f09bce10b8b9a0ea8f961b080026f18396263898a7ff84a66fd9bfa303a4fd064dbee0f09bce00283a226180e6124819214088429c39be10f0c0026f18396263898a0f09bf630390426d883d23288b8a2ed8bc62f29bee6fe9be23878bad0f4c5aa1dc80026f183c26fd90426d8843a017800a0e883a63e48fe214483e211983d29bb43e30e8800a0009bc60f09bf64109b62017843a16a9bda0e985123e4911e3bc8fe21dc898e2649bee0f89be21749bfa387a52e1929bd1174c9869bc43e30009bc60f09bf64109b62017843a0e98f963c586c26fc8842a6c92266de9be64339b8e02b83e116ac00a6f6878e16a45cb9bcaa3d16ac0026f183c26fd90426d88c0e0e5898e26289ee27c89da16a8ca22e28bb62f18bca6fb9bfa38e9be22258e1e2109aa516ac00a0f743e32cb92ad0f7caae2a48e990f5cd5a2f443d317386460a1828a1ea43c333f800a6f680026f18aae2aa89ee27c89da0f083d22498b326fb843e3b08e3e1e38e226099b5a1649ae50f4c3c20f48cfe0009bc62ab89f22768ec20f5a6ae3009bee38f843e38898250f5ccfe2ab89f23b089ee2a489da6d8805e10e83e26009bf26088d7235b9be62c7889a24f89425f843d30009bc610084621199b626fb805e2e685a90f0c3c20f5800a6f680026f1878e0f483de30084669ab9b6210e976e34297c50f7c9f22769bee38f8e229c098a10f4ccfe2aa89ee0f489250f5ceae6f787a66ea43c33ab9bdd0e0dbde1dd89f227d9bd2183865a17499e1087c836210a48a6f841930009bc67ff81ca6fd9c026e340730cfa7a9002c0026f1898627c89da0029b9e0f59b620f085ca6f3842e1949bee01c9bfa38e8e1e670822657340730029b9e01c83c21729bce10b83a20009bc60f59b621949beea988f961b08f862e683de0a180c60e583822aa898a26189921a2807e4d5804e9099b8e04d8836064a6f21fc9be1064c22608795ca8fd95be06491ae3ba468b3a18509194c98611a979e08995590f0c3d66d8800a6e780720009bc626389861729bce10b865211a887a9b2979e6f885ce2ec899a81c9bfa3e48bba3f883c2374465300285ca6f3842e6e780726fbaa623e48fe26f39bee193ce221e586510f7c00a6e780721729bce10b9beea988f860009bc60f59b6203183960e883822aa898a261899248f979e1698e865e9850a01f935601381266e3955a04da3f6)) (q (ReplayFast.packedGroup 6 0x376aae227882c62adab81565d99205e894a03e984250ecc5e06593bb3de8f3207952872b98e5aae048d7664832a1c48bd250e96d10cada7a545832a1c488d62b99b32a13974a664817a6d29b02902894a03e8f7a3cc81e606598e5235cae688b93ba6cca84e6c09b4e6d1432b69e95162f487122b999922b788d66d28e4e0ca96d1235c93605e88a22b795963d5904a8b088d61ae9285565dcb26d655670669c7eaf5a4ce51b86ba41ba5323e0a99d50ecae62b7832a391ab814eecae623292de94751af24ba5d52f4c2ce0b697011c4d9921c491ae596943a28a86d22f4965ea9390b24308f4a3cd95961cd93ba94c95ea8e69565565d99246b965a50e8712aad9666a9390aa72c954e096a50a56553bb1cda24e09f8df606186161eb856e2cca92238f8a5658c524b1cd9fc946bd4ba1c4999266faab61b4817a66e894ea9390c23cd93ba1cd91ae94c991a492979d46bc736893a53206181e603d946e603a18246b53bb66499baa9390aa72c894e1c4aab60dc93ba4d996d296a923d4eeec0e1c4491f247896d4d9d75268ba35263b4713570993e52e99ba4d999924eea7326e299bea93991a42a924a67191361638cf65e78e4e1c48de6319a5816e2c73e1b687ae16399bd4eed9ba28a82da6648ade95d93baaca96d16e1ca962ad8e954d9db862f4cbd2664965a4d9966688ba73257a954e92695956e1cbd266499ba458a73213386de52e96d2096894e45c42c70b78e4e1c782c529eca4e669825a28c8afa2058a796e0c19a205893e92f513fac88d0a067913d6d3d9226d391429775b7b1cf87ad2f2cbca9dd5b771849ac600b83f56dcc01a12e5b6337ba8896d6d74a31798e56d3d92290c97496cfc3721ee5b3b3968fde5b45a033b598ed0c6c31a68051632c391616c7c7460dc5ae703986a56b3e526acd55f391ba24e1d295f16b1ca5e7bfa46e0fda6ae005aaad691d95e3b699c5683da0e6d25a4324980f1685cfeea8a59e36858eda6785a176b28ed26b35a0f3b69ac5681c25a1bfa4d5678dace3b79b4d29aca6a82658fb39c8efd214c93e214569b956a3913bfc2ea2c2a74527bcfeeaa645ff17f860293449bb9938efe9f189b9242c0d627b8ac2242969963dc02200c8a5e2958121630c086a8258bfae594bd62bc0869f658a3024a9f961cd5b252a99566589952657822644a586f7188b9d60ddfa61509ddd385c50a3548e1560ac61e18d94a15f9d7e69ba58236088ede3b69905608d8fa3b598f5602ea76adfab7a65858035eb97923b697a13aaceaa10c9edd5f6d7da5f557e73b78ed66064e0f3af8d9a3834cef33b9e5a87a809e8cfa4d95f8dfc614e9dc52d6cb5a374576b39986b151acb6e0ff54671f387d224580f1518d46251a828e51955378fc95355d3e1ea38f56071b4a41928bc25a48690721eb9cb228b552331894ad546cad64d1407b01e8bb219b54d33618bf636354272ba8e5e36f8e9547fd93664e91fe64c516345899c1505d5026c7964e5059731508da7e581921a53854174869d0a97953ff25191714fccc3e8bb53ef2ad9dc28bb53e314b9f414f7c242a3f93cd092c986acf4047008804609253cf8bb86094f2ca5e7bf9c62a53a2a1463d18e51f53c700b801609253bf87a8e354eed84255e822651f53ab647992a3b499254e8d3a2653460f09b82be279860d4e9ced26684e433288d5239053a33b499494e7cdae88153979718c7d4ddc01a805423b0ab808208e42131a2821130ecc3a71853675988ed25964feb0b78fea90c53533b4959944ac7da251a43d084c2122b0487386f8ae228e89862bf912a048a84e21c89aa2cfa9c297652e337bab254abd2ae7949e714abd2ae7ab840a79952af104842679752977aa9c5a1149ebd48fc25a28a9171368ce6613c84c62e7948a1ac9e8200e8da146bced26025157a36988a3215123163911f16197a5446cb6a446510f25397ed43ec6da1ec426b5f99471043c26a04350df2ad8eba24950a73969cc5426d0de82042c7245891a33f81860b18eb1416ea2e5094e9f8678e9d3ecd1567d74f6718d9445234c17a3d9905a234a2c13e7c19606796cd3dfe8ca1e64f6f57386be6524f1fabe96ee1b897093c0d5ce67396deab399253bccaeaa114e9f2958dee8ce49f327ca0e287a4e873168c8539ae7667278b4538ee0d21284e1f1d49295360c0be2418d591fbcba201b87ed356c15a06b4d1b2e6844281c4cdf6a69aea3b69af52efcdba36a485b33798f10d1cbf63288d3e3af8eba7e78bbe2168346033a7aa05592422b0485b2ef885a2828c72290a88d033c0ce3c74cdf6278ede63f488f295888d2f4d51a9728a1228795212f2ce6a39ba19a988470f1c3871660a4bbb3db88992ebc2da43e8c5d1ddc7767214b5b7bf8b892cfc01a8ec4b2f1f380f21a38d2e24947f31fca20527dcbbe2eea1cd276cd1a226499b0078125226cad243948970cf9ddd21ed9461b99849203c57a612480702d8be614b9c091fccbba38f47ab6cf83625d34777) (ReplayFast.packedGroup 6 0x34b8cfe2b6880236b89a673e90724208a820b682a236d829667a99f223899e5200cdee85c8e5a916a1a62658c868fc8c4e3588d52357a6ee2008a9a60a86225e24a9b08989960909e1678c9e4a7909e2a78f833e22f9d9214b98391d3c99609087720dd94460899e1618896b915cc7d22cb456b34b80f10aed4d6536421337b8b0615c82ba3968ec215a9922a4ba73e8b4865a429a1ae15a9922196a2d2429a92e2c1a73ea6f826e5e782ce37b87723968ec21d38a5e06c974a3508ca232da77e2b9a3a60848612612a9862a68f9e6e4456b5e78dee3968ec233fa1a61b78ada8288f723de984a30d8fbe065856a5e9aad29e0998236b9346666579f1d396d95d5c17a5cb574b37b857e15e9782635aad26e098b52a6c87e93449ef48d8ae63708e8d1d3ca5e37b8b060998a9aa9fa2222a48a0a21fa0cd0aec5722c1877267282ba0de874e86989ee1d6474f1dc82ba0de8a12265874e64896da599d84a9269999542c57a5ab42bbac3950a0ae901242e9f5e2acc94e66642bb284ab0e203a1a61d599221b7a45e49482662978dee1e692fa651984a2ac82da8a69022ab48dae36e8dc26609cfa34c895208699ae25c82ba0af819e0cf847a77454cf1b894cd1d3dca21d385b26db49efa4ba73e27b55eb18797a1547c21aa1d550b1af9945533c6f26204ab318797a50d2cab20d25493872a2b689a544b5b5933265053ef8c19cf94ccc2ce2b6830a8419cf9484e9f664751af086a309186c6be65045731868571458c17a53f461b2938772411861a83c9c8e917a78236e8dc233f947e45a8d3252da7d252c461b293877218690470db9c4d186c226287ab0e186992209786220a5a2baafe8f4a36b988240386f2a4f879a1aea1b5186ca4e37b827e1d59876186a51115cd4c24588fee15c8b4a94e86fe62045734118571458d046458ab6a1b7a53a15cc5725cb516364890260978622afe9705411c22628787720df8dee8f7a40e648825e1888296afe8f466a18f5aad59a65273ca5638b463722881a292f89ce8f4457386986de94e82261dc975644a97225ab90461d6970693ca2f61af968e3d6863615c900a1e65047089912a5c88a563fb9922188a55e8394bd32b694ce67987da49149d367089d241199be0b18bd251294920b38ed65478ede5448b1a3968ae68b5950a8af94ee06889e65994bd341193ee41189d266f916206e92122c682c62f49332396a2d657aa85633f99926ce99a665e825a46b559733c8c5636353331b986fe5c052132c682c65a998ce2b9a2d68af98b2279a1a285186de33fa5e63de906a48449d367089d241182c64cc95965b4c37e29a559741189d24cc82c656553333bf91633b599c5274d9c241199be45889d252493323b795114cccb1a542a2d653b857a067881624fa27266449d366f9046274933241193ef3b799b94ccd1622c6a3268b5933269c99ee29d9a4d4ccc57a18f82da1af86e64a14a6703e893e07b49d341199be458987a2748ede63849d32c698ce2bca3268b5985e62c825e37780fa596a5de274893e8f08f460708a663d69439458d3ee68093323b791614cce2d615e933203e99922b7817a25281f23ca8f5a50e8ed66a05667205a4be24b999129dc19e274caf228da5de24f88163d082a229d89d1596c6be18fa5de1b8a27957acae6ae7a889565ced66789b41559c19e23b543b0b686be0c353fb1d483594a1c79a4028f5a4a153f70dba3ed4fbced654752878b09991484e4726644eff3998ae63bf51633b59b41411c2c6657431b0c69a253a4c4067cb4b8f3a490450b1c2c657049c722a8cc5270c03a06042c727082c62e3a77a5b449c366f92860b18b8e9de99922b782ceaad894e4fd91624d99cb242a90e62c489c6270a7a648453670b3936682093ed458d2862e3aab645853f766f8b8e1cc9fc94fbeb3661753e799585052e3d9be0b18b8e45cc35e9f54b8f64f96d20b199be6648b8e45c93bb1db9fc9484d97a82599a545cc26e4849842253817a2b78716aca943a28389c6039a4a26164b8f0b199be2f4999288b84ce4a186de2e38a5ea75a45e8a6a76236e80f233f9cb648793e52e3cade2538b8e4ee82629e991722898a224fd93fa6cd9b061638d894eeda2a6178a26aca52870b192139a399b91c4da4e0a39a710cae4ce8f39fb50b1d5c21c4832a06e82c5483e3aa29ec016ad8432b0b1871227a832a54548d705e8ade228a9127eb432b1c482c62b9aab6664974a6d298e6096819694289ca3de9b323cca84e9969b010b1c2c60ca87120d9a7d50cac7120b183667408ae68fb9b0254580fa1b6a812320812e719a8a66d142c71c499922f4832a8b582c6461918a51294ee5598a7a54242c7664832a05e87128b58bd223582c65c09a726938b1a25280fa6a0987a06593baacd42c7235832a1c482c648392125ce8a7b25786da4678cf616393ee9538d8d0b1c8d60ca87128b582c69df892a2578a7a6be42c71c4832a2359286096a2d62b995966be9b0a6c1895e))))) (q (q (q (ReplayFast.packedGroup 6 0x25ea62e09782961888de61be92463d08f463d290861f08baa3f5913630d85e6178980e17740bb3d2907a0a584a268440134bd812a02e87ea3b6801252f47eb53280130048eda00481fe1f1d5261f18dae44182da65347c737d82268fca33e0b497360b5d7f68ba9af50b4da6e44a9a5907fca1e2b6952607f82dab0089a24419a1e1f68daea5d9a1107fc22667e949669b401307f861a0048dae44182da650401300489960908cf637d8a1e0898ada1dca33e8fc82d20b5ab4226888ba0df9e250b5da52ac197b50b4da626baa2ea5fa4013186991eb00801269841ff6a282da1afac024419a3236b8df627540bb4bd812a4fb80ba04cceda52f40bb04a92f64fb8eda1dc982a04a92f64fb92ee4b9991e07f9845004ca1e0898af62b6897a98b825e0a5862237986fa04c92463d08f4636d8f1a1f08baa1fa8fd644d8f5a17785e6178830a29b8d9602e8bf20b582d23ac80124238d021f153ef53287724fb982b0dfa1215cdd12a66253ef4fb86ba64aa24698b53ef67491664fb992a525c25e0a58622491a4163d188c299d53ef6879166265824218886d678e539f1c086ee61f49d78cfa3f227552f760a92f69df892a4bfd84a5b682ce72f817a66652f704a982a4fb8a4e89f92fe61294c265192f60b686be648939e44152ff60aa27e5e78996090812a4fb8ae62938afe399985e64894964bdd4c24bd92fe07f549761094954fbe27e293985a5cd952645994ca653992a28782da37d93ed5cdd5265cd585b89f916626582422b98a4e2bf8e66616992a617c2ea37d827e1d2a24e2428a0a6e987826e8585b53298433998ae698b8daead6582b04a83cb6768eda67241ff1c08de60a5862298b825eb008f423d18f4a4918fd644d8c362ea85e617783ca07f581b00a83fd603cbf207f579f08994c15e6d92a5d2e586668573745994ca0a586220978f46afe8f5a0c0817a69b55271af994d454d152549477b94e877a0b38ada0c28f5e3d28a1e44287828a35727515973604c9729454d75a2d29a89422eaf25b24e4b285a641325c2920768305168ca0a3feaaa507fcd962878af62b6897a8b18db239291123ac8ea232585a207f9089275da8a5499b0e8ba98190a5ca1e27541330978622454412b04a81323db82965c9974a2c699b2667abd689f96dd04cc2965c9946204a96de0b3974a2c68fee66ca996613a99204c999d5d2c12a675572704a972667396de0b3974a5c9812a5b799ce2848fee6139926926999d5e2c6d69784e1f1b5a5ae387572704a8772673984e675857a5c9994a0b6974b3db9422667572767393fa3ef818634b99b289d999d24cc8a224ca7a121dcd2e21d56ef79d94f31509e85518c3628c054470b69423253817a99e456b15aa3453aad0563344a6751199f61bc98850a5c12a0a594c523bc8ee8a98a650a5ca1e0a5946204a87722b68eaa5bb8ae689093f61b79422a68970a5c989a21f69731508d46204a89961ae86be86d970a36b94f274294215bbcfee0a554f32d29a066214f1f5ac86e65c24eab8c9829704a94c604aa9ce51882969418f1e8ae8dae1b5a1b50a5c12a649812aa7382265188a1e0978296afe8f463d68efe3db8eaa05e9a69536c19e205893e89c4f1f04aa5063c794f2a6894d954ac226287825e1888296afe8f4669a9a5630d84a153cc12a1ae86be67d8622af9a0e5518c12a53194621dc8e5a53c8e0654a83763b186de94e82b9565c58a565552b3968fde53cc12a531877204aa9ce2658242089837e78554db5bb9ece5c25463518812a54a94da1b7a53a5d754db890946204a992254a90265d754d71e587827a554638c9812a5359461491cada8839d1249154d71dc96d1518da8e648ac0254a54471b986e26194e6f3b28e6ea8650df4378ec1436e14633aa21d429ddca8749f8d3efc75282e4f9f79b847d3aacada3aa4f678f78752281a3b91adc7520ba86b53aac30250e822653848d75a097965e689362354e1701faa720604a9b2e58805084d912af5991504ac2122a68129354d48a9bf4b2f352801a9f14a9b1dc8e5a9168d1e34b8dee2659bc23548d623858a9a0c5a8862cb83920e686d61414e1703ca92e4f24a9b37ba1721dc8e5a9168d1e34ba1a6a698a5e2a6aae62cb8032008804604982bd2cbc0f24f24a9b396a45a37b8d2e03c8d1e8f791f24f248032009ea929cc506a0d850d04ac21204a893b39688e39168a4e4088d5e9df48031e59e9104ac21204aa1a61b7a53a396a45a34b8dee85c94f252f947e52d94ae068893a29c412b084a1a604a87561dc837651182bb26582420899e163d987965a0858a784412b084874eac388e2200812a396a45a34b80f245aa19d04aeb0e396a45a23888023218c4e0ae85ba8fca6ee3578d6237ba1723478d2e33fa1a61b78ada52f946260a81290aecd2e03c916aa41412b00b803a00784ba0ef812a3859caa436816a0ae82da3aa8f7d238ce5a9168d2e03c86ba1af92b6867a289200c226ac38dee85c94f2396a45a) (ReplayFast.packedGroup 6 0x3718a428988aea87f9e5a1f2a1324c4998a33b87fa4f3468379687ca4dca4a66a4431b0b5ab6e67442d767182d649499ba66484de66f42d70c68ad2664817a0b5943a3d690ae439aa4e53b918a4618e9e54542d74d782d669e431b1dca1a61d5831a1b79a761a095120b686be18892851a0c57a63845e300484ea17840d703589123564607067a275178eb0e67144eb3718aea399ab59137e9d69178cfe4b799a63a7828e65e42d7a75a45e33f935a3a787110aec91a03c412b399ab71004c4ea0ae801204a8772137866a24a895e06c85e203287660b581321a0817a181a99672fa85a6368792af5460700484ea13782ba1dc812a19a895e06c85e21d982d61a086065ac468304c97326329b1aa65857a3429dce3599e05187d6b25cc8607aea9741177c17a6c944eb0ae84de17885de89f80120aea2d65318012089952a13a80fa18186be1e3a3c669a44eb0049a564ed93b213a460708980121309a6a4f593da13a45df0aea27e004812a17884de0ae9532287a2d617745e313781ba0ae45df004812a2b69a9654c99a21ef9b1113bc6beaf544ebad086ee39382da1afa2f63d58fe61a18c9e44186823658f5e41e91362b68a1e2688baa2bd8db28b191123788ea23acaa662fa8256ab744df00499d50ddca1624b90350c2caf292342bb0ae8eda0b5c01204a99dd0aec01267341ff2a7a1f104cc7021c196b1032c2ce0b6970902eca5a96440134bd801202e81fe04c82ba2bf8a5e265a2d69df895e0b58df609ba2d219681ba7bf8c1e36b91fe1af933208682be0328a0a2649ac647542d78b582ce06e82d61af993264e8f0664242d708482ce2b68de682882623dc8f5a0c3817a0b4d972392998d0aec99647d91f25b2817a8b5a77e2b996c6422892a2578a165b3a4ca36ba47904cc1fe02e80124bd82d63b6861a13782ce2bd8a5e2b69942393813237d826e8b4865a85c8c1e36b997e512821a0af80e60b4999504cc61a1dc991e828978e72c821a40181320ae97a10b5c1fe04a92f600480ba3b689961dc830a37da46e0b585b20de9ca10c2d2f24ba84de0b38a5e2658772647a0a20988f723dd8f5a3f6830a1aeab125e28dc236e876a98d84b62d6430b6478ada1dc830a08681325e88a6e43b98450b5ca5e7bf826e37d9b750aee26a61141ff02e80124bd812a0ae81fe222a1aa196a2d236b8c1e66297aeaf899a10aec2ba549979a5b842d32b6897a1f69346215907242090023da88b60c342bb06e81ff2b681fe37d865a85c8dae22e99d107fd9d25b88a5e7bf87721da81fe0fc992a5eba95a0b5985107fca1291ba3f227c992a614998a5dcac0504cca8a0dea19502ed2f6004812a02e82ba07f87728b781310aed4ca07fc2ba1dca2de2d281fe3b6994107fc2ba2d282261dca2de45481fe37da1720b442bb1dca2de13b84ea1dca2de0dd82b913bc7728b7945613b87c645444ef5c39456b0096f102ed2f6004812a1dc80ba8b784ee1c1a53a62f44ef1dca2de13744eb3b6944d137ceda5b540bb13780ba37da17253285de66840bb13a80ba2c3874d137c9961dc8c668fc82424598dae1378df61e89e161e386d678644df13784eb532902664a44df515a62e5bc4177089877902ed75a5bc888a5c9401304a92f6004a27e18780ba37d865a8b4a17291b8dae3078eda2b68175130c17a17841775e8997e66580fe92740bb04a92f6004861e181a27e1dc875e1be8eda4e7861a02e8a6e8069fd613a84ee13784c275ca0327c69faa05d817a32483b11bec12a4bd801218187721d7861e3b6a27e1be89d527ccc6605f49d789f861a8fc8dc291b8dea3198a5e7bf8b0a61192f24ba857a8b693ca1629fd67f894d635f8e8a27c8d220cba63266a461f181a27e54999d2653944666846072979efe181861e27583f23b6a27e02e8a6e1b5984666592122f44a6f57a991d275ceda89fa3f291b8c660ba8e662979efe33d86d6162817e9bf8d7e363896634892f261b46fb1c086fa3b69861181ca5e7bf8266181461f89f89d664a8a6e18797ad29bca6e2979efe0fc86d65eb985266883c62f4c17a7d18da27564a6f15f857a5e149d76748ada8fc8dae91b8c6605f88bb668998a9cb9345181cdf657c44af15f87e90b5c61e0a5c3c67da40bb15f857a5df40134bd812a00480ba06ea77e257a2d652c817a0a58af62b6897a52994b60b68e4e95994390a5cada26594fa541950e4598a1640e40bb4bd80129df895e2938ae68b58b0a1dc822606e80ba37d827e86a803236b921a4208f6a8bd993605e830212bab0664c403303ca26238b8c4e35a8e8e2aba2ee00c860502ec12a4bd80ba9df895e8b582d60a588ba4208f6a8bd990922ec2262f484a2ad088a26824297b0082950b5e77e257892a293a2d6644825eb009a4a8da9a5d02ee2d602ea1aa17782d502ec2268b588ba05e80ba3d795260c040bb08980b922eda6eb009a1d1fac94a03f81f10b5c2d669b45e73189131178ce3a0c045df662ab065eb42972bd8a1e)) (q (ReplayFast.packedGroup 6 0xa9048d3a88a96522ec15a0b048b710aab8922ccb029f848af14baa89229ca9622c488b108aa0d215ca1e26848332b88a3a1458506053a8b51ffebc25ad47abaf599b51e4e07aa2d475b99385010a7ebc62c68a3a2b88afe2618fee9cea8563498832005802a9fc820aa2b41333b5801300481f20a7875a66f89d2294a20a04c86be06e9a7d04cc75a00481f20a781326649a2a2748b0e96187a91d6c29e1e4a8821d6a2d68dd813207c877264987fe0d8a08622247ff07c81321e4875a64981f21ff4793229829e8dd88560d881f21e48f6e1ffc7fe667485704c81f21dca0861e48f6e0a78a3a229a1be24a8ae221586e25b98302667485721588a707c8132649488b21582da07c81321e48a660a7a1be24a8ae228e888a0c0a2c215e8f5e62e949a3d2a955222db1a6bc95023cb98c9215c1f204c8792299829e86f892a2b88a3a5389a6a621862215e83011ffe5865b7430305e8ade0c087991bfc9f631c44df03e9ce90c0d00a4048f5a234a3ea0c041330a78b0e07c80122b9813266f89d263aa2d62948b1e8829b0624a895e1ea99926cda99615eabbd04cc29e04c84de28e829e2b987728af44df07c84de8c999dd137c132137829e07ca2d6a2099b21bf984d1d6c29e07c87591bfc57a07cabaa342819e54088ee6bc461f065a4b504cc13218781f23db8fee677461f04c87fe07c888a18786de1bfa2425d9461f07c87fe18796e6215488b4a996b264192a263286eaaf598d904cc7fe18781f25b981f204c885707c829ead298fe6c9975e065817a4cd47ff89f829d187c26e0a78ae607ca2d6a20a22203c8856187875b1ae8f6e399919d187c1f2520813218782cea6583523dc8f7a3d6906a8b098ca6bc86866c6461f07c861d1a1cd0a559429f07c99ce1e484de07c80121dc8ad20a79a7e66486be0b6817a253a2c26788f623d68f3242b90e66c198ea15e860607a9b3606188750a7c79207c994a07c84ae22286861e4829e1d68a462ba89b616f821626c87ca3bc82da1af8ad213781f23969306a3ea90a851a21e1ff998643990ae3d6a2c2667488b07c87726028ad2086a1ca3d690ae43987921d68eee1af84de07c8e5a99a88a6613930a4c19986524a90a5ea90da22248a707c875a649488b162a7551ffca4626c82662c2898688a87fe0cc8ac222b810e01347eba3ba2c11dec57a608475b07c86868c984ad1a1c7921a1829e1dc837a291877aa228a068bc87921a181f23db8f011a1c1f21e484de1fa829e291879213781f2222a74a381a16e1d6868685192224fa8cfe487488b07c87923db81f21dc837a2b4829e6088eda5d9a23e2eb47eb4da936e1d687e9215ce069e587591faceda6a547c734884b627147a32c08e0aa4347931e484de2baab110bac2ea39c8752abd88a6a3e46fb22886f91e4c1f200499c11dec1f212b429f07c829e12bc772602429f137801207c89d212b829e15c93061d6ce068518d263478e5a33d860912be3260a7c4ae00481f227484de1dc877a1e487a215c8e5a99a87c61d6857a2f2829e46547c715c81f200489d24c186d699147a307c84de00489d21de84ae1e487725b4857a1e8829f07c87723dba0860a747bf8c88d7247e429f2b481f21e6900a40390123d68f4a42ea34e6498a2a2b481f2097829e65281da50e47a307c94c51e4c6de1bc93424cfa8f91dec1f2613476b1d6a8f91d7c7ce1f49a411bace5aa158e0609b8a4672989868c68d3236f91ed1a1c6ea3c744df07c99d512bc1f267343cb80b9fa61549ddd07cc01207c83ca13784ae15fcdc61a144af3418a4e2bf875e8aaa92e9cfa2d22229efe313857e12b86ba1d9e2ee46744af0b399928b0abd63d88f329df895e5fe84ae6be457f1d7888a293a2aa664817a2b7968a5c7857e1fa8f2a3d6943a06e97011d7d99205e8ade1d78ea61da93663dc8f5a50e87651dac75e66496a6aeaa91a5ce476706e993d1d7d9921d9875e5d48b1a396a45a5a9973a33f90511d9c6ba2b9a83a671475f961abd668b8b1a68847033718659137c3ca137823627e84df00499bd0f2c1f20f284de2908aea371a132796a1fe89887ca027875e37d865a1c0a33e92a93dd1d7c75e2b487663b6ab6e84c821a64a93125e386ba71b47671d7ab6e1d98eda48a476779687ca880475f1d7a13208692ea6479c6e1ae978e2b799951d7de5a1f2921688044df0f2801266e87726919992a7580f213743cb00499beadb83c91d3ceda676471303d9c551bdc6f671147032908dcaa6046fb24ba38d0b5c6a297b86ad07cc0120b59eca9df892a89f8ae61be870266fa21a86a999251b8ade05e993e50e8f623cc81f215e857e5de46fb89f87021be99bd1c0c1ba66f46fb664817a2b78ae6886993e50e8f5e3d294ba6468622097a21665e46efa8ba0a91a1cae28868a4e39a89f632146830d8a3750b5c0120b58eda84799ba67292ea88045e32b799910c6ddde157a02d0b5c01217882d6adb89fa0c68ad284c821a1a0a1ca3d690ae43999da) (ReplayFast.packedGroup 5 0xaee94b1062c2562c6a2d60628011095e3265af418b529982e642993229d993903ac64a0a7806e07c89d22b68012286994e54994ca4c39852459a9460b6a2e2215818aafe86e615e9cfa03a8baa095902e3df429f0a786ea06e868218f46eb1baa27e19296da8b58b1a5a596c65b394da5b2464b294aae224aa27e5d8a2d625786491bac29e18fce662b9801206e86d63a58dae1ba863e83999223fb99d91bad4523bf952d1a0c68251895091a0c57a640429f01b81f20a789d1142c63e40544ef258a2810a7ca5201b999266fa2d689faae25c7892a257973aaf096a501bc0123b58ae21a0850a01ba2d6a13994666684ee66b406f28e8ae201b8b1e1a0850a1da86be1fd829e4c092fa67686ea25a429f0c5a8820a787ab1ea99a11fdc682142876a1af979a1fd999a96199211fdc31614280121dca882a228dd6084a586828826265cabce663476b651994e4ae92b6a20a64664e99361aeabd51a0c50a01b877289f96e247c91f65b6829e1da464b19297450a7ce5a0a7464b66887fe5ca450b06e8a3a2b88b1e24a92fe1a0806f2b88772142806e4fd433396686ad01bc332004863e01b999a2b7817a19299461af82da21e880e3df450b01b8a3a1dc850a04c9046676450b01b99820cc8012192850a651a326648880e596464b01b8ae200498fa3b599d9142c132676433301b94c10c0c64a648406f00483021dcabd201ba3263b5a9450c0c772af4806e8c98d0101bc012a288a3a2b88b1e8828772af4a21a6eb89862bf81ba3408e5a99a8e6a36f85be8378ceea42a8fa991a11294f86de0cc833e0ce86ba8878ac23228cc224a806e05e8302747856e072850a35f9c2e11d89b901bc1f200494b265c899603e8c22162850a35fa13e11d9cce7369c2e01b87f5308c98604b89ba4e59cda70b9cd63089c71340c77228ea20a2b8abd2886801233b8ed6668817a340858a759878675c833e74781ca70b8d078f6922d340c12e70b998a03e80fe51e4cef28e8ae298a81822cf9199327c936a764c4f01f92712fecaceaca4bf32fbaab92f4c40eab048a72aa88a52efce663544b5b3018e0d2d2cb929ac47f337d87f1215cada2154af710aa9e52bcc936a4446b739c86b52aec05e34647ef23387ed2a7cdea2ef4a8b018922529bc2c65854a67025a34127dc95a48249d72a88ab9271cede00441f338481f126dcd263478d2e03c8b8926ce45e3478d26a7580f271849af2659d51268ea2226b492f3718bf923bcb06))) (q (ReplayFast.packedGroup 3 0x9586be0b6850a66f8ada18fa242a1586de5428cfe5ab972e05ea7d28b08f7e5cf8f5e386a84e41e951a5c8463f01b829e03a82561af82da14299be2b6818a89f8012218950a64886265d58f7d142c18a89f806e8b58b1a5b3908a1fa96c9095c0ea0a7818a89f8a525a79706ab8892a8b58b1a5bd96feaf096f9062c2561af818a01b81f2274801218fa2428c986de542850a514463f01b81f2274863eb00992118fc2da1af806e07c89d22b6801283c992253386264588f7d095d946062c18a0b686be2c6a2d601b81f22748e5a2b98cf63a38dae441947e52b94b6205893e) (ReplayFast.packedGroup 0 0xeb04c80e9062c57a5e040eb03a829e062a27e3968ae601b8012))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,32267842069),(3,13147066669706),(4,31490589),(12,603209015174944373011225750),(17,55658133),(22,4758338403678032390),(25,14315832778760),(26,20493315102218),(27,30254858781),(28,25677864581),(30,3910212324706831),(38,10703273264964142),(46,16589229740697),(50,8738527338576411),(51,25675243146),(53,32130291343),(56,6977933679333511),(58,30216043549),(60,105667),(67,27017947271),(68,8177644760814215),(74,33476153531),(75,26887663753),(79,20493046666767),(80,7442553117661992971),(82,40704644),(89,53310635),(93,5849887816217),(95,8707407369032345),(98,16515240059432),(100,16455825729186),(106,17137095488136),(108,54082703),(109,16455825723560),(110,63292091),(124,65307165),(125,31320526479),(127,64059547),(128,30254925505),(130,12803069782666),(131,25682068111),(132,7260495662300701),(133,23932512403),(135,20218437193225),(139,9714395154229764),(141,33479305881),(142,21648188553),(143,2273726899630396938),(144,55652501),(145,30913940105),(146,17209721459866),(147,1750392832935080982),(154,8458015785111561),(156,25543392915),(157,8672011197443750),(160,1144975072032787807147140),(163,7572182309449),(165,3428580590706515497),(166,25954172462),(168,211791),(173,21515020424),(174,14320815146638),(176,6803526734648457),(177,55673428),(180,2650825785665018412566),(181,4512127327398620330),(184,33350342356),(185,1792762621681473227908),(186,17555868972703),(188,1182384384255812207971460),(189,8811378325157022),(192,17487007089215),(193,9998206727893516),(194,7444245411029359130),(196,32125832847),(198,4294051273442876967),(199,19662099985430),(200,19662099985422),(201,5156593958729039374),(202,4473854447875615),(204,605607847985859228422980762),(209,581415229148358062456012431),(210,14521326185614),(211,13078217176214),(212,19662099986958),(213,13078217174158),(214,7894519037902478),(221,2996110820121608),(224,8636626986706594),(226,20492643227146),(232,8354738748100776),(233,16039733435017),(234,39217811493),(235,39209685029),(236,7504669985284),(239,30645766788),(240,24753123380773),(242,4294053208595132463),(243,8670639898856598),(244,20217631886863),(245,16455824940209),(246,10351220965264902),(247,16449637535366),(248,31865277065),(251,24471752326),(252,30917873831),(253,30914203270),(254,29046965912),(255,30917873286),(294,25682597543),(295,16998722261159),(296,23376050819604),(297,32126883463),(298,31319215753),(299,34156429377),(300,8989089586313384),(302,31455794826),(304,2995972840897044),(307,66945726),(311,3753618908530374681),(314,65383099),(315,8494922584904328),(317,16317849118379),(318,14539889449663511),(327,151333),(345,61180553),(346,34288797374),(348,34288797342),(351,33483506389),(360,4439367835573112470),(361,12814753958234637),(362,6766951976423452),(363,7504669985301),(366,25012299410),(367,32932195507),(368,32528492178),(369,31328412357),(370,1178133312017409350376072),(372,15971291318920),(375,17074673957389),(376,28478580765),(377,8777499089408708),(380,17075108172456),(382,17131724417160),(383,2051487105161052909223),(385,3418323278650909),(386,2310192798877575644322),(387,6697630292060296),(390,7894094072543773),(391,600638190020219125274),(397,1206513730503195508882970),(403,28369841842),(404,15418982744719),(406,33484271257),(407,4259644135578883748),(408,8385585190298159),(409,6624298947344396),(410,30253613214),(411,2003119425784651268),(413,4602167302585159856),(414,11052161512006698),(415,32935873173),(417,22969371628079),(418,55407795),(419,51199119),(420,17480431529006),(422,4006951489216804523),(423,3908425618297865),(424,13081982624938),(425,17135753573000),(429,17548612031647),(432,207685),(443,27698740883),(445,1173050821126929949),(446,22962928652814),(447,2291727934576021056200),(448,33476144793),(451,24444171807),(452,11013384589849),(458,9575587851279372),(467,34154267201),(470,2033040465400282290309),(471,62490254),(472,203625),(473,4349578144656226466),(477,2143214871364120891942),(478,17488091841073),(479,2143215221273492738599),(482,4294052922707957263),(484,4511425705306072205),(488,8142461599575702),(490,8951003649949213),(495,17555875259042),(497,8812686153195195),(503,17552106155673),(504,8458019413226089),(507,22279759104525),(508,33480356023),(510,60140233),(512,12942925922876),(513,2165429058742013455),(514,4115038294071675529),(516,2960316451343),(518,141381939357435749225548223492),(519,1749582217047980564),(522,8670639898832007),(524,8319002332979364),(526,8458007310797325),(531,5911824375046506504),(532,8325679037977),(534,17074701303854),(537,2273154701721233337481),(540,4511848260949840518),(541,17555867406990),(543,4439755275993715350),(546,13690644608068105),(547,8775229331048584),(548,4331633838806894728),(549,3447375862455889934),(550,47270105629),(551,8847113526539938),(553,8424348757865610),(555,3909869935545871),(556,2309813579994122501775),(557,2003299475244469769),(558,6803526741991049),(562,34283292353),(564,2300987368114447796360),(565,7259546757124125),(566,3806589403564044),(568,17557086397153),(569,17074701305409),(570,11759150178276366),(571,8988949456958607),(572,17555458446986),(578,8811378326189199),(581,16383207118022),(582,14321487285390),(583,8460634656445582),(584,16383207115918),(585,16383071587470),(587,8776605330143394),(588,896327197103316811290),(590,34290918113),(607,51190404),(608,17488084238876),(614,13766482530950),(615,11970670340647492),(616,1159216176038122522757256),(617,11970670340647444),(618,30254925972),(619,307600220758769172207347214877),(620,17556951130786),(621,8988677405264034),(622,7755433907409061),(623,17137495516292),(624,38607492),(625,25461277),(626,4473854436850198),(627,17144231350473),(628,17070924277789),(629,62756495),(630,3417907064484366),(631,17209454072986),(634,30249678495),(635,8813237249622744),(636,4494292637438005913),(637,32408182473),(638,65383064),(639,8989016565060799),(640,8176613290488468),(651,1783503710465117927961),(658,99981),(664,600790978725648272820088982),(665,31327619725),(666,34274623647),(667,28476211228),(668,8636414237430952),(670,72327),(673,10915477798539807),(674,22279761463817),(678,2165426928438234639),(679,33619830450),(684,62964305),(686,39219120649),(687,4259644135578867850),(690,34273574542),(699,1750498381620848652),(700,28391767293469),(701,12673878489058825),(708,24202299093072),(709,16519543431756),(710,34288812751),(712,1839724165221339175),(713,6697837124992658),(714,16243347257010),(715,8636620126113957),(716,31319215759),(717,185137),(719,39922315),(720,20555726347304),(721,32808217236),(722,25028816327244),(723,7011619336587609122),(726,8742730934877878),(728,7984500744212),(735,31585291913),(739,11581713253936136),(743,64084156),(747,1659439785963174420),(750,3417908545601053),(751,31724762787),(754,8988606929140898),(756,3595685158734345),(758,51728549),(764,12885122293981735),(766,3418941756825119),(779,16655124866103),(780,24755145314344),(781,213845),(782,4494221992884798626),(786,4367733621030212258),(787,13765543533193),(790,4494115958587740834),(791,38401760799),(797,581386830296207356271087766),(800,17074703667368),(801,65399016),(805,687992941347127918919429140),(807,5439181568532),(809,8354875116201114),(823,8952250567268424),(827,15490523148429),(833,15490523148425),(836,10387031881980974),(837,25168269057070),(844,4602202692574348450),(846,7050300527554624),(849,34154340046),(850,32126883466),(853,8989158437913762),(854,27693751942),(864,16452051345033),(866,4602165305551708322),(873,4512130080474495138),(874,17212950832818),(896,34273317031),(901,26887658121),(903,17556667448978),(908,26737658318351),(912,34154076905),(923,8988395668330127),(925,32670840503),(929,4494186877221950114),(932,1921853866328222618151),(935,8989158431622306),(938,52776195172),(940,13449173917031486),(941,34154340069),(944,34291182830),(945,34291182782),(946,34291178686),(947,8776878598490248),(954,7009925527627107332),(955,25012299413),(957,7154040715702963204),(958,40026002959),(962,208749),(963,22348487510092),(964,6992122648472062980),(965,207625),(968,3736558609911311),(971,739295473364090248729),(972,217873),(973,221969),(974,7516303143849202714),(975,204565),(978,215833),(980,12814616116634185),(982,213789),(985,34274623118),(992,221983),(994,201509),(995,39354422372),(999,6204085402410637),(1001,203559),(1002,7317582353863036967),(1003,4511425704497862283),(1004,3418735989233672),(1005,26946637683752),(1007,34288006815),(1011,156453),(1012,8742248823245992),(1013,211767),(1014,215863),(1015,34291150495),(1016,204601),(1017,211771),(1018,2199942180328199199),(1019,66942647),(1020,201533),(1021,17487022116011),(1022,8142874722520726),(1031,201541),(1032,34290913496),(1034,3419216097063446),(1036,213837),(1039,215881),(1040,32124522121),(1043,5232362016805),(1045,201581),(1046,28508236431),(1047,17555867407561),(1053,174921),(1055,2183831177381321289),(1060,199535),(1061,208745),(1062,2290541937913772570),(1063,208769),(1064,20217631100425),(1065,2198555455842092605487),(1071,8174891275718697),(1073,48884406889),(1074,12806295212199),(1075,16452050296461),(1078,8988401987585186),(1079,4602343358522293902),(1085,20905635635752),(1086,50691232),(1087,2995972840634905),(1088,188269),(1089,4087236378506265),(1090,1659510221278818836),(1091,16515248464424),(1093,199467),(1094,34155127023),(1095,32262939176),(1096,50684456),(1097,4439367835569164935),(1099,3419217036333593),(1101,211839),(1102,2356309588417957430434),(1103,4476534775903791),(1104,147225),(1109,17133741615753),(1110,32812922551),(1116,32397147801),(1117,33480855193),(1119,31333109385),(1120,2273100447004601445543),(1123,17556937399320),(1124,17212275796668),(1127,33617724092),(1131,14868008996885),(1133,3283766948358286364),(1134,54625950),(1135,32405560992),(1142,14596632305833),(1150,34288804035),(1153,34154317454),(1155,6415673073932936),(1158,23380213643801),(1165,17144229513944),(1167,3418389980396057),(1168,30659676804),(1170,32397162143),(1172,17556937981593),(1174,16454074589839),(1177,4087238660207641),(1181,4259611841992947874),(1182,7642519212072),(1184,32263471153),(1186,33483506371),(1187,4602449189337400482),(1189,8175715096754217),(1191,983989290679456355088424),(1195,15965241819177),(1206,2697482941874086889988),(1208,34290913481),(1215,16513901822493),(1222,8812474077639838),(1224,17075377132244),(1226,34288015031),(1227,41494159),(1230,17549419968176),(1236,15410240183324),(1237,14521590422153),(1240,28509047433),(1245,55650955),(1256,17488081895994),(1257,34123072076),(1258,17488091900982),(1262,8953417857330334),(1263,4494186326666609826),(1264,474788352568642395183544367),(1265,55650951),(1266,8777501501899929),(1272,1737062235410834150415),(1273,8316454739974788),(1276,4530109501844050594),(1277,7931629033045144),(1278,8987433864347278),(1279,896255068865249950230),(1285,2291220887216281655358),(1288,3418735598647834),(1289,63810236),(1294,9998692604721676),(1297,3418735598663197),(1302,13766483794953),(1305,62496963),(1306,26220252806),(1313,14595390725148),(1314,61962395),(1315,1750639675715886092),(1319,7642502154761),(1332,16593129939120),(1335,15146926027397),(1340,3392699266219396623),(1350,23380213668425),(1351,17131724352009),(1352,8777501356625944),(1353,8949629261740573),(1357,4494186798261484572),(1381,32406610089),(1401,3718015485207669788),(1409,31733154491),(1417,8953903055929372),(1433,16505716633119),(1446,2292089703466545672),(1467,3392699691961441807),(1490,4580094927125102109),(1491,4493834345506768034),(1498,12944407090330),(1506,64086715),(1511,16513097808405),(1519,4475465348847531048),(1526,4584398364663119912),(1527,31316856463),(1528,2198555242800705986090),(1529,8953903049638440),(1536,17484862279720),(1538,34156429504),(1542,30917873291),(1544,17488091841070),(1549,3392698029271178791),(1557,17281662946454),(1563,4493904851952564386),(1564,7895894770921536),(1570,61164169),(1572,7261183391841807),(1576,31316855437),(1577,8953903055929390),(1578,65373845),(1579,31853726345),(1584,3392911074173196425),(1588,8988468927568942),(1597,33477183113),(1667,8953351689519700),(1669,8742247067645623),(1678,4584398364667838522),(1715,2291247826798919194),(1720,17487018164345),(1721,17135753572873),(1727,32266358865),(1733,17075369240229),(1735,8987433999614616),(1739,29579114143),(1743,7894587486059672),(1752,8989151851015326),(1756,31455794821),(1758,13288140005535),(1760,4602484628553743898),(1761,64067260),(1771,30254925464),(1773,15972895377449),(1774,29975465615),(1776,33484820633),(1792,32122162831),(1807,4293417964945825288),(1816,8777776389260450),(1819,17143552112802),(1822,65392853),(1823,5439181568520),(1826,4494256695679222946),(1828,4294123993434185224),(1829,4602166747720937122),(1833,33614573781),(1836,211743),(1839,2819222849467404),(1841,34291176167),(1844,17137095488148),(1855,10505161318092839),(1856,65389216),(1859,34290893499),(1871,11013926973469),(1899,32224328205),(1913,4185333223974268975),(1941,15966583996457),(1942,65383108),(1947,37558921),(1950,32931145365),(1952,32931145362),(1955,8178604278108836),(1960,34291142295),(1964,32810025081),(1974,48883879500),(1977,15240134319676424),(1979,28103232137),(1983,33483509464),(1985,20079519484429),(1986,16455819415183),(1987,20149464254540),(1992,15693991201417),(1999,14321487269511),(2006,8775843361131652),(2007,47270111824),(2011,16524005974665),(2020,32126883471),(2021,8316453934666884),(2022,17486879217319),(2024,10351839440555526),(2034,63275710),(2046,20218434833935),(2049,17075377129693),(2050,63037151),(2051,8460291059063945),(2052,114319),(2061,2180469704806582484028),(2075,39131786),(2076,20079519484420),(2077,24268325796378),(2078,8811378329066123),(2079,11687887676934156),(2080,19670830431773),(2081,8738942885097529),(2083,8742385858758776),(2085,17143550546585),(2087,16661983364258),(2088,19662508932637),(2091,48883877931),(2092,1587239527471389704),(2094,34288008379),(2095,16935246204054),(2099,65392839),(2100,174877),(2101,24202295917081),(2102,181077),(2105,4087235848452633),(2107,16524812852395),(2109,31858448015),(2110,17209454042763),(2112,4474334490777649165),(2114,2180253249171360872494),(2115,8742249091680424),(2118,203557),(2120,25146769567),(2121,32932193938),(2122,26677814544460),(2123,15418982744727),(2124,65383060),(2125,55675557),(2126,28506688165),(2127,52529829),(2128,7982875949593),(2129,66972910),(2130,156459),(2133,20280848440360),(2134,8777501774025392),(2135,196449),(2137,199463),(2139,34290131663),(2140,33484825289),(2141,30914203279),(2142,1967305861525429288),(2143,30657317508),(2144,33483494071),(2145,8460704588861608),(2153,66974398),(2156,33618510524),(2157,34289599164),(2159,59091664),(2161,849633063622406318088),(2165,34289608370),(2166,8989294401258658),(2169,32806896315),(2170,8777913827689634),(2174,2092913033848825864),(2175,32812422876),(2178,59093152),(2180,2526806167143856665),(2183,8989020060222626),(2184,30256742041),(2187,66945719),(2188,32132906127),(2192,66944183),(2194,19526673773588),(2195,25146769038),(2196,5588619149530911263),(2197,4494186806086564002),(2198,2180108357854895044646),(2199,6203864451407401),(2200,17143962128088),(2201,65398935),(2205,3418323278641678),(2207,59063961),(2209,19257704591894),(2214,34290919640),(2215,4494256488447059094),(2216,33484826777),(2218,17143552896681),(2220,10351222039006729),(2222,4087235841634838),(2224,19526681901594),(2228,33481125529),(2229,63292105),(2230,8531211309384866),(2231,17141399108760),(2233,2300843185038520583330),(2235,17279518606498),(2238,19662099985433),(2242,14868009003144),(2243,65333865),(2244,4512236522647139391),(2245,16930138055839),(2246,8670227180917398),(2247,8742729321386152),(2249,66940575),(2250,4602308384607536290),(2251,5588619561984085017),(2253,11565310218886),(2256,31327619716),(2257,66968766),(2258,4439684908055106198),(2261,10351428197436934),(2262,6621339170650644),(2265,7755433907398793),(2267,4582425770739182734),(2268,6836922120737924),(2269,59091616),(2271,19657938711054),(2272,33479309520),(2274,28506688137),(2276,19257708261896),(2277,4403621339513583778),(2279,14321487286926),(2280,42810511),(2281,34287499452),(2282,6415673073930374),(2287,187241),(2290,17142341011592),(2293,34290105531),(2295,34290103967),(2296,13764333998724),(2299,30256763552),(2300,33484300969),(2302,10351839440555529),(2303,34288004767),(2305,31325260429),(2306,19670831480345),(2307,34273575071),(2313,4186389445971357828),(2314,17549419966128),(2317,6026877340765142554),(2318,17556679805063),(2321,23034067988560),(2322,47270113357),(2323,26749511816),(2326,34291184366),(2327,66974446),(2329,17556679805061),(2330,1736990112672209195556),(2331,17144230531737),(2336,16864778488461),(2337,33193800340),(2340,17557085610703),(2341,17133872687239),(2342,3418941755776543),(2348,32939020485),(2354,1071499419523797518348),(2355,22962928652831),(2358,31862131332),(2363,8952246238990364),(2364,33472999081),(2368,2292091768809470489),(2370,19670828334614),(2371,11566520275590),(2373,23380216818244),(2374,4494221855848498338),(2380,16587347818665),(2384,12185801661065),(2385,1921853942472090087977),(2386,8777432656093865),(2387,61196988),(2388,13288141057712),(2389,2217922836815307953806),(2394,33484292791),(2395,24202298039885),(2397,3418941748950036),(2398,64084029),(2401,2713671484325405),(2402,25953136304),(2405,1025761601952405542440),(2407,16591650660000),(2408,24469058071),(2409,33483228756),(2411,34290362002),(2412,29980718262),(2413,34156437728),(2415,17075377121445),(2416,23380216818196),(2417,8213862748890262),(2420,16586673047692),(2425,19662099986969),(2426,17557085586079),(2429,11759150178277902),(2430,11759152459979278),(2431,37033097),(2432,44898953),(2433,16524811281039),(2434,5173551107811849236),(2437,185125),(2438,3826102565609973824),(2439,27686410886),(2441,4259506151437727906),(2446,8600134121500818),(2447,16797807227026),(2449,8988604915873954),(2452,8495682662785167),(2453,44898948),(2454,9575450413380110),(2455,37558916),(2456,51715725),(2457,28395928854047),(2459,7892861297381404),(2462,1750392832666121228),(2463,21649759878),(2465,63291068),(2466,8742248285567144),(2467,59081369),(2468,16455271796358),(2469,17074570515112),(2471,3392910653373043239),(2472,31316856454),(2474,24471752329),(2475,30914203273),(2478,24471752335),(2479,32125833383),(2480,17488096116764),(2481,20493045880330),(2483,1533409089457764889),(2484,17471012902940),(2485,17488091846684),(2486,8212343651896452),(2487,4331880749499502729),(2491,31320527015),(2492,32939018893),(2493,10317281478887464),(2494,11567326368388),(2497,17488096116782),(2498,27690344069),(2499,31865277069),(2500,4530145099213014178),(2503,15693991201412),(2505,33484804777),(2508,66945695),(2511,17140997254809),(2512,17488084303969),(2515,8319617452302500),(2516,16587347284640),(2518,8777495992421512),(2520,34290913433),(2521,32808217284),(2526,25953123993),(2527,65389264),(2529,13766481484425),(2530,3898583485611839620),(2535,4602519490029769378),(2538,41492101),(2539,19662506835482),(2540,16515254743577),(2541,13766487773828),(2542,32397163708),(2543,34288009915),(2544,19738740929046),(2545,32927468164),(2549,63275680),(2550,31853726340),(2551,8949357889516089),(2553,2273281190090261504662),(2554,1107140187307116556260484),(2555,25279153804),(2556,15490523146372),(2557,7825802244214951),(2558,17005571305122),(2559,21243959942),(2560,3392558803611570697),(2561,28506688188),(2564,25953391264),(2566,21243958409),(2567,21243959945),(2568,6415673073933960),(2571,2051487103507484191878),(2572,7297070828166278),(2573,32927468173),(2574,34288810172),(2576,7893819194637855),(2578,8742248823246024),(2579,30256766665),(2581,34291178679),(2585,6767926818668601),(2586,6624359466688554),(2587,22962928651278),(2588,1921998830070982023740),(2590,11687544348772364),(2591,2784866206236182),(2592,32405564111),(2596,8459665037886001),(2597,4169151857939541654),(2598,11971017158466116),(2602,11553609112604),(2606,22455852682),(2607,4262747674799647),(2608,9579574530956814),(2609,17142332344964),(2612,34156364334),(2614,32927468181),(2615,25550747299),(2618,188199),(2620,20080727443972),(2621,20080727443977),(2623,42807445),(2629,34288009911),(2633,17143548964505),(2636,33350330563),(2637,8459669358027328),(2638,4185544539601449621),(2640,8953906156134070),(2642,28391902051359),(2648,17144227934409),(2650,4367733418495402661),(2651,33481150168),(2652,6626779441731716),(2655,28394183752735),(2658,6677218491423),(2659,17487022085799),(2662,65383095),(2664,2994940296313369),(2665,17556950045337),(2666,33476149947),(2667,16449637537418),(2669,34290130107),(2673,7444245754626742810),(2675,17066897736249),(2676,30914203275),(2677,34290918095),(2679,14183095672457),(2680,6625675338342925),(2683,16519562064489),(2684,55388804),(2686,31316855428),(2687,31316855433),(2688,17488091893800),(2689,30120407641),(2693,8953905211854888),(2694,31455794831),(2697,64084161),(2698,17488096116928),(2700,16518457089065),(2701,33483240145),(2702,32935873165),(2703,4494045451200596104),(2706,27686410889),(2714,1811173830022269007913),(2715,34156429340),(2716,26887657097),(2718,8142873914863257),(2723,33484298981),(2727,8672084219759766),(2730,8495889228341960),(2732,33479295647),(2733,66945723),(2735,20080727443981),(2737,27699004047),(2740,17144220045977),(2741,3392345773233689127),(2744,59093200),(2752,5047129528343731725),(2754,24202297252425),(2755,34290890399),(2756,63289531),(2757,2143215012239865051183),(2758,17487022105231),(2760,13449173369910831),(2764,4512232880514886826),(2765,19670828334618),(2766,17144363713698),(2769,22825489696797),(2771,6885977045511994415),(2776,37031556),(2777,26883463817),(2778,34290891963),(2779,66974421),(2784,33617721537),(2785,2165429058339360262),(2787,2165429059816541711),(2788,24753123389992),(2790,16524677054510),(2801,32405564105),(2802,739295614653216087577),(2804,15490521054360),(2805,5439189171741),(2806,4088545416614408),(2810,850138490570293909512),(2811,1737170469836129591343),(2812,1736990112672211292710),(2817,1750498385116020253),(2818,4602449395495830690),(2819,25953136288),(2821,8140671665646738)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33691,get4 s33691 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33691 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x980851510cc43271d844e7cc443310d843273b4ecb07d8eca71d84467c54ecb07d843210b9cc93aae46a10c84067214ea30cfa8b93a2c7ba200961d39dc51639ac07e4f94e3b43d9f75387c94e63c4dff14c9fa107dc1f614185160538dfe97f9cf537fc1f614185160538182014807e0259c7673c92da3238deb2e98f8d2cdcbe238887963098b36160453b29983a67399c420eb853a3e28fc616087967324d131e58fb52ddcec21e1cc120ff474b2e99f0ea3d453720d8842a8e9fe507dc1f635f80e6124956d07dc1f63879ef9147c8be7f9422f07881ca77c41f714581f608b81e2817422f14581f608b949e078a05908bc1e27cb41f708b81f5126cbee344a3f908ccc8e340422f02c8a66141821e7be9ff601792da3e1a1667fe9fa2772855a7f8800e7a4421f08c822e08781ca77f421f0878fa23e2a8f62dd423381a9f36087805e14792d908bc22e7ca9f3a2e88c8e0878eaa3e8422f141805e4b68f863e2a1663f1821e08ba0460039ec508bc78614a858107dc1f6392850637a8a66053805e4b68f923e58f9a3cf8f163c2822e7f99dca7fc9ff67f48bb202b8c8e33581820239e360a2805a1f6823108bc05e4b68f923cf814e0729dde38e849a775822e81b9d9508bc28a08b41f71d285060538dfe7be9f3a7b880d207d9f1606987966de989e14d9f260039e6137fc74a299850601792da3e28fc639a9f4a37f9f8939ac50605380d207d81a66de8e0e387dff25279ff5383d59e15e961d1d2c74a3838e1e392df4a0729db938eddee7729dfe77a83ae3f390f5387cc020fd80164f94e0f14197de7d29ee27e19f8aa3d8f8a3f18dff43d9f7679d800f053800d1d2c0e611f8c563198c6a30f8a661d281bb06e8deb7be8b770729db106ecb760eb8f9a3c28bb2039850632f81ba3228cd20729ff106ec14e0e6865e06e89660608016009a3aa44ea58a6024cbf77f949e77e4b777f981ca77b474b3158c6630f85060539bba03481f698781a623c88fa257874a2dd8cbe378d48a2e7824a374474b0e6865e1d286821eb8b8a9d091dd375cd6688c8baeac68c068f74dcb718915936fcbf645f4db73038cba9d383fe3fb8d3d36ccc0e32e89067e483123fb8d4d18ed64e18e960d368c86e84f4d9735a9f6d35ccd767db4d5301fa6d9346c8be4134b172538b15340c21ea3a8bf1330c08602fa65211d8125068d58e59081a25514c7355880fe58a4c2358d80fa50f4baf241a0ed2eae8926b446f334b90dd1b9d58606796111b8c6f21b995821b8957d1bcd5f6561870a57646e71b986f25754b1f2b9a3a52beccbea864a77a8da319286ca1a0659891286d71206796a124fc1960669591227ccea718489759487da58f487b32b81663eb84b9218cb92ae148572be8f3a3dc906290d480f01fa4251ffca460b147f765587eb1f699511eadaa21f69ab11e6e132657479315d9811026e14a026475b1d6a9711dac9861e446f7a789d410ccc89e0cc46eb61286bf34299ad1a0cdfe16da315187c6da33d858ea04861b29c8b9d0b4c17a75f429f7b185467a1406f0df9e75004c9c60048ed601b425772b9fea20f9fe5084c26e39989862918e7646487a22e241f37efa03e14f9f8101bc06e07c82ce095821218699d23968e06a158ec61b7829e0d482d23dc429f065819a6344257084829d07cc06e07c96d5084c2561ae81f201b87720de96d667498463fb82ce9eb8f763f68f7230d857a01b92f24ba8012084991e377a25267297a25e2a6461628cf66658dae66e9e9e05ea89a22f9cbd095c25601b8fee674425701b825615e9845095c1f201b8682004806e08481f209596ea0b3a842187425707c806e09596d51a0d6aa095986107cc0123b581f1192dcae18fc1be772462732680b22fb8546178c3daa3a8d0d12bc66676041f327181f28c984ad142e01a2259ea912bc06e67441f307c829f01b829e618857a01b99f21b982da1af8012084879a4028f5a8b09a190a7c06e611829e15e801218986f201b861a1e682da01b861a40282d33d6a2c2665429f01b9941084c62664741f301b99ca07c875239c8eca8f78d2e1bb8e1d07cc06e07c84ad05dc87e31c406f0048ed601b41332b685e103ac95e19a406f04c80ea0b383162b98772084829e19a892a01b86ba1afa83a6208176699406f03a83161dc866a24aa2421b78e060b480ea01b99bea688ada0b3984a65194c2065a7ae2eb8a5209b8f7a08682be3cca8c10b4c92a8b58b1a39680ea0b382d205eabd672f983d0b4d98e6e099710a7c13203a83161dc99da549866a25787a9095c01218986f5084c0ea0c58772095866a04c829e64299221af895e084429f396813203aa0a23dc8f5a0a78ade05ea58650e86ba46799450a7c0ea098a0a20048dde0c5877219a806e666a2d625782d2664425704c80ea64a95265d2417705e9cbd04cc132294aae224a80ea0c581ba4bf41331dc80ea0c5836e01b81f22748e660b38ae64fda20a279817653094ca52ba59e6e094b5) (ReplayFast.packedGroup 6 0x34b87ae1eeaac641487ba1eb87460dc80ee3afa42a4ce8d2635786760468a5a12385d2460467703b8d5e19d505336384763c3504f561857655750475688ed656942c30b0848d10dc436101841e7cc44377b884367e0503b60898a5062c18a15daa31062c18a5f45037021a9fea31502f7df88be7de50273eda606405dfba1469f7d404cfee7e4500f32ea6bea74a55212e482b2959efd09eccba356a232353827a0448b0a301882a84d500b75e81c277b4947251a049286ca1a768500735389662939efd400ce228404feb06ca3de7e44fcf30382453edc522771851a76e4f6f070852e757452314893e13cfc1e20759d7d3c3c22e73a81d27104c231208c0e7a3480f3cf9da118bc80e12441f72339fe503bc62e03b9ff27fd964a30881f62e78dc684d965e7f988ce1f69d6a58da83631b840249e9fed333d3925078eda5014c4b021a6f9308c62e03b81f61699676333966a2b9a68e3a6943e3978e62308956e1909fd1308d1e20e49fd23889fee31284763089cad333c62e03b9ff259d91e259281f60e48ed259e8e5a2e7a1468e98bd68878a962ba8cc684d84d2330dfe6307c8ce75a496323388c67f98da27fa462f07d80ee7fc8d8635f8da27f9862e75a88ce56e462f07d862e35f8c66628463b24f953918bc63a03b81f63618d7e3689fe63079ff27f487ba3339d6a2339562593864218b9436578836a90aa6d2591486f330964d18ecc1e07d8d7e2f08d8603b9ff67fc9fd218e886e258a13e31f9fe630088ce7d29d6a3859cae108869d21bcc1e03b9fd218e8d7e3619ff207d8cce75a8f0e233886e7f9463b18e95613c3cbc284fa31e7f9a14623396266688ed65934ccf3078d7e62881f5307c1f635f8bc203b9ff27fd8c8e0e4840230f8c6a11d845e84f9cae7d29fe60e18bee1f08ba230787ae1b7869e75a850e233849659391ce33396462b9a625333ced25948ccea45a7be9cc90ea57895fe5518b4e3948fe9307c0ee07d8d7e31a845e7d2847672b8c3e1008bc23619ff67fc8392307895e03c87651a7c09213481827e381361a74c1f84f9fe63238c1e75a88ce3a8d64e5838cc33b79645307c4d27e3854612688de25946f335f8bc20e48bca3a98d867fd8c7e8c789662ff8c0230786f27d29f8e3309cae10886253a2e742503938a3b59409178cbee1784bf30a6833e14940ef03b8d7e5724b1f0568ea123ec3e61db45ab056a8b903bc1f662280ed030c0c204782aa1ee45a75878b1e59d4447851aa2903bc8fa07d8bda03b441705680cd08cc23270c9cf273d9ce67218c8e2e88bf244085a503bc41623e80ee1eb87ba3e897de3e8aac623782323db9c3273c9cf67399c8623385325dd441723e81f603b84163a280f216a8c6220d8bc20e48fb63c381d675b879611197d116ac1f623e80ee84f8fa25f785a93a2c41623e81f603b88de2f083923a287ca3edc92e84d4e8b3e897de3a244171058e0d3ebc4b2a8a441723e81f603b84163614fab3e897de3ea4f0f70c9cf273d9ce61fb8c8e2338ba23c34fab03c8fb5105cbc20e48faa03c8fae21b89623e897de1058fb70759d5e75b9d421068796ab18bca5f64faf2f0a13e31f8c0216ac4160759d5e75b841a16a4fab2f088de256a13e31f8c023a2c2321054c1f2f28ec21bca9b62be441770c9cf27219cca73984161e588ce5f048fb03b81f611788fa3198c6e84f8c1e1eb87ba3ea8e8a237aac63e84fab0da964a3089c3273c88ce7394e8b25d8232019dc320778065307cc1e08c81e207588de25a9d7d307dc3273c9cca73987962339ab123ec1f611780ee23e8e8a3e88e0e1ebaac6237959e08c9cf614c9c8523ec1f61178bc203b83923618c6a30fa13e30787ae1ee948a23e895e2b980f298948fb2598b022378fa223e833e1a3a2ee092823273d9c86739853252142330759d8a76182327574fa33ca9c320709c41307c0ee07d8c6a84f8fa21e58c3e2f08c1e0e4960e58291c25888e1a8bb8e9a2ba8a6e1f6abda0759d793e8dd6e0759cc93cac1ca0759d21336c1d673d40ef3ca8d7e03b81f61349e6e3364f8f718a1ea38f89e23064f2b03b81f6134847679b8e161498886361959d37fc12604b8a5e4494b1f3b78ed659a8b1e59e4cdb149959d03bc1f602484d23ca818205185265678d7e3db955631a958a3368f4616081ca03b8fca77f9dba3e98dfd113c44e1069f813dbcf6e7218f7f1059cc93dbc41a3dac4467d94f630789eb93d7c84249e4f477269cf6721851a1608fca3f08fa64459cfd336c796732a02e80a9f667e98c8e14c8bee3ea8d023c28cd23368ba224da01e8d0a0213cac1f60248f2a060802a3ce84029a84f3f0729c593cecf3a73b84468094f3b113844a7324f2b07d809213481820518526555852607d845e35f959d3c7dc9a73c813e7104f1b73281ca77745275f885261489dfd3c1dcee0729df53c0df4a1029fd107dc51639a81f53b2dfee10f9fd107dceca7be81f672b843a7f44eff1059f153b2ce763b24ef3)) (q (ReplayFast.packedGroup 6 0x9c9895a03ca1e901dc0769b0838e2e7860a15e80768e9a22e2ba9b167f3992218e9fee59d8e227f4463b12c845e7f485d67d2460b03b80760e3908aaada6c10e3c07616941a31039cad063c64a75a4077068807606380ee0e38d1e2e7aab6174438f068807615e80ee437827a1438cba0e38d4e7e68bf67d29fee1099fd10e3c076068827a143857a75a9ff221b9fea231a6d509ee8362e741a31418516053857a7be807606380ee422aab64378182005807e72b84421039fee9a49f4901dc38e063857a7fc912603b807634b80f29cca64606ca1367729fe618e81a230784d234b80f2349809206083ba00a814672583feafb40770e3818e15e9ff203b90e601d9d6a1438cba1828d8e21b8d4e2f79fee2e48402259883630a90d640787ee7f99eee21a9cae09e863d21bc0ee32e8b9e2f5818e15e9ff24498d2a256915284f8aea7f982c623388965938ed2591460b03b857a35784767fa81da72b407715e912603b809213480760609f8e00a8146772abee152893e0678c0e0ff9fe21cf954901dc09225f8b9e2f59ff234a8d228bb8b8a18280763679fcd0e3c0ee06381fb3bc8505063c57a7fc912603b913234b8b9e03ca32a3a8818e42381faa0da13633041fb4229efa3fba6be3c0418f44c8ea24498d2e03ca32a36b9ff21008a022f5a1366c589b67f99fce36487c22e8838e21b9fee2339d6a1349f8e324a0ae43a90f22d387622f99f4a1169cae7f48842ae440770e3a1367f98ba21f0809213481827e38136051937682b9dca78d90f2063807607e8ef521bd13234b8cfe3578c6a7fa907e22f886d280dff21459efa9bc8ba67f983ae3e68f0a4258ce233488be2ce9fea3579fee30a8836259477b7008d827d2842a72b46770739dc915ed12603b8b9e1de857a2b98e9a32c86763708a4e28091e25d34a0315e86769df8ae63a68e5a03b8cb28b5895e4014677572857a1de8d8e8b5867603b8ae63a68e5a257904e9a3812e3998cb24228d4e30387ae1ee8f3aab195562808fa119dc57a1de8d8e257a2d62b98e9a3978e5a2e780ee4118bd619da68e43b850e33b8dd143be68e2b98e9a3978b9e2f5a2d63998d4a0ed8b3e9fc8dd1411c5061459f9a053a5fe121467715e877a3638ae63a68e5a257a2d63978e6603b8cb22e7908a3538c0e19d850e280904656146772f58d4a43b83b600a8dd29fc8122a4ea37515ed5ca19d857a18650f793b955d15ec57a19d80ee43d877a41ecd8e414d10234a912919dd1262e7857a03b8dc61de8d8e24a8dae45fa7520b1a5324149182143809225f907a566829a2d8837208693ca84d8d2219d518303b877a45f8b9e15e8dc694c90520b1912626c8d8e32e9162134986e35387ca473895a241900a1f691c545fd1262e7857a03b89b21de90ba1b9907b363907a458cd2a363912b20a896541ed12661b910234885061438966024a4f241e46e756695a63b69585187d1ea3b691c115ecb9e03b861e347857a413aab642285d39f19b7229c457b03b861e34b8e5a3a68ac61de8cfe15eaab6174908915ed086363892a15e961a58396221b99612289a44697d4f6f0468371187d0e61878576437461f44c877a2e780ee1878bd6414a531187d0e644c912a1de80ee3db850e1878c0e34a8fb6366ea4a123461f1438506024897e1de8d8e2e7912603ba2ee0608e9a051a6862a48aea49082e21878a6e3748d4e366895a23f91623c6915aad94f1b3c18e223c65163568964e4f096393dbd1322e780ee3bc8f6e2da8c06302a00645851671cd8371458ccba2e78e9a5818aae2a984ba43b83b600a8dd21eb87ba4568372048833a0f3515b0ac82aa2824f6f03b84d232e877a3639126353895a241a13e3e8900a09191522ba94863db9dde77e9df67488e22233964d454ce9a581a2ee01084b944cd62644ad12a3b78eda59f512b59b8ed659c51270e4839a14151132fd98a2a7e850e009910142ed1c24778eda47a508f55c955e3b7956941fd60a588960e29b907e584508756895863b79599383dec27ad88be7ae477b03b8bf62e7877a38390baaad908a421a68a4238a71421c77a38390ba03baab6422845e11d908a43b908614350ef7e484d23e850bb03b877a2fd8b9e3fd850614380929f1845e421477b03b8d5e1de90ba9ccaab634b908a06c988a3c350bb95380ee2fd8b9e42e90ee43d8a72440c39a32e986d43dd1a615d926d43bcc7e8b590de15d90e7568935256950df55ca66e55d50bb1de80ee43780ee35790b9437cd5e3bc847613480653bcc516422814e060801601fa5321cca3a91dec0ee357904e319877a3478d2e47e8ef242ec5061438476024a65e3c34ef3953839a8878fea3c384763bc477b9538b9e1de8ae686f8e9a3978dd11dec77a589508f7438cba12e801aa7e508b1418cba9d35087280959d413d04e15ea8a9420e9a66c7507b060981a280506b6dea2d20dc50531418cba9d387323084a0302484d206081463ed40673cf806519dcd5e2808965174c0ee) (ReplayFast.packedGroup 6 0x61a9896626944662350f71478d62359ab1615e842a4614e171b98d2700498311ddc4c61dd4d1f6b4801259a47773859e6e3499122385807e34984e21dd8d1e13381821e992124a8922a48b4d1f34984e21dd90f62e78dc234987764818e161389212347a6de4874d1f147929a34750f7484a54e9c1a10e1474e1734984e24824d271dd8595347c07e0608b9e3708152a9c8c4261ba2ee3314897225908d314d0f6225c0125f4477713184e216387762258d623598d1e3498c5247e986e00f80220604c5310490ba42348971dd8d6210498011ddc58e3148e1635da45e2e78dc69bc877601f8c2a06088960548e623314e17314a45e35e8c62385918260050bb0049791314cc5235e90baa0e8b9e2baa6f21dd8c2a147908600484125db50bb40e90ba41f4c5335d94664ae92de314a83a396a1462a58cc6887a46600f81814b7e146953a31d4aed04e40e52ab0368c754a9c97621f8aaa24752a3221aa7149ecc0e9af927a0fd529345d928738f8a5604b527f410a9169aa527b00a8fee3524d732f0a1851dec4124608d72159877a48852735ff819a5a3524701fa7b548bd226488522b47191621029e75489ce1e6315223951a021487cbf63518d3e3ad8cb68e7a185485c976310aa3d3d7cf5e73a52131049121482d18244851ff7df9fba151a05d47bdbc28f88489475d4024e38eda5065183460abf27d95183460840ea009f15460dc761029cc943cc0d23564c73726853e7384c1f7268c7273d44133078412809840a7cc4f5f7cb840e7df4f0373a9c320719c413bee06a7e1855a81040ef03b9f7d353ce22ae34bb32e88f0122dd0ea43c9116846884222d9ef27ef84420eb48b722d8aba7ce8efa76c48b78198efa77d48433539cf51ddc7763d78842813a0525279ce5210c7760eb8bb23e68f0a4318f02818884222d4f0326ea0ae7f1477b1dea04e1de8f01152c54a46051c760d9f65469d0423588439466e0622319d81465c1c676051935bb9da1000c0026e585426f2518b7af9c5a79d8be63b351877108542726454b1529dba14f9dc5152c5561529f41460ddea7dd85427ec517f85c93ca04b51637bc9ee21509db1104c412307515395393f143bdfbe153a03d431dcf273d90c673b4f5f7cd9f3a7cc9c763d79f2910ec43a7cc9c761149f1510ed0ee10e843e73b512b5db97863b6977d225cb9e370875e14788964aa92923b6927d43be0261109cc9439e0667ef855277d50df2a98aae950a6aa9ab80c6049826e220a89542ec77630a851d225c89661b441310984127c5507f5f997d920ac82a757507b7629d5e1519d61413c51e411ca02083829d21bc77a816886e7614f032309d85313cf02313501f7508b9a7984fcf4018fce1049f3a1569f25401e066156a03d3f3cfce1569f3a2e69d893f3df262e69d750fcd0ca0fb83f212da9b62d4a4393c8cbe23b34c4f20a886a3bd8b9b2f98b9a309a6167c1477731387753c0c86a1048ef7819855e77d4e6f82e8e6d3bcc9262594c4f313841210a9c7522de06a8189f367f09cf27e18b9a22d4ec3a0c83fe2ad8c123b04ecf2e684429bd8ab9353dc9a3be9c41330dc9a73d85527104c731519c85313df3273b840e7e0429f0a79e75280cc4e2809f8a14f9fc5313dfb281185467dd4c2b9e1895aa924c1f7e09ee210f9f65306e6ba8ffa8b9280c55a1539f4126ecc8e33490c62e99f3124fcece259489787a8c1a209882e259486f230a04d21adf3a1579db120add8a1579d211e2dd5e0719db91dee87223188be75e463b2cc8c029ab9dfa0739cf115edf7e72181ce76e451f1479f8a7d0855276e451f147878a1519dfd147dfc61579dc503be05e1579df101dc57a03b80762b98e9a2e7877a2f591261479ff23968e5e18e9fee20aa84e351482b592963684f9fe61f68842233965e72b9d6a8dd8a3a313a36518ee71201091ce18e896275a477b03b80762b98e9a399908918ec026060451f01d8ae63a68e662e7857a7fc912603ba2d61479fee363895e03c908a2f5a13e8bb9fe62f78c0e7d2863a1de864918edff275a850e2339f9218e464b02484d20609f8e0518c923c89dc9147c0ee15e80762b98e9a3979ff24498d5e953a7127fa87ca14791cd18ed642563819e77241fb28e89b907dc43a1029cae9ab9f4901dd5ca01d857a7fc912603b8b9e07d861a32e81faa0da7c62f69d6a00980867f9986e72b88ce20a8c7107ec516292863907dc0762e78dba3718dc21928e1215e9ff244980ee31981fa7fb8d8e18f9d6a1438cba458838e2e2a13a07d91cd1dedfd210984527d28fce72b464b01d912603b864a3478d2e34980f261b464b01d857a03b90ba2e7860a7fb8d8e18e886a43d861aa0da7c61de9d6a021864921ac0ee15e807642e863a7fc860a7fb8b9e3718e1218f907a14347ef3b6964518fc4022e484d27e3a0ae43c876230c8c2620d8be69209f4a7f9845a2109cad18ec60a7fb8b9e37185064408c0e34a9f4a9a78a01182cbf63199102186438f))) (q (q (ReplayFast.packedGroup 6 0x1c81ca0a243c385590a10a2cd8e1eb908a1cda23277d9db27778be608bce223b3407373c8506145814e01d80121ee87ae01c8181016c0762e790ba7fc9cae7fb8b9208b805aaad8b2e186405ba369e362f980b21ee9fd2388828a6058c26ae1982651d8ad2438835e3c59692197805908bcb9e1459efa2ae8f9a42585360f0421f078842e0028d7e5e941e310b97a6002821e7219f4a08b8d5e0789f7d08bc21e7e2800a7e19f4a721842e01d801208b8c8e07281d676e9d5e9989f7a1348ba29659f4108bdf865279ee1087c42e5e9800a10b822e08791121418cba1828d5e44987ba1eb908a1cd837246e93c9182c076004924e182421f087822e10b800a191800a3618c622e7a8362f689662378231197c2ce6b346477fc8b9ea0d9d6a2589795087c00a10b8646361851629985069958052087877e73c464772b9efa1418646145422f10b822e12caa15178e14641f422f178822e1978d5e19b8065197c65e178822e2f0842e002912601d8012361866e1a487ae1ee8f2a0cfaac69ea88de8d082311a4d24e41f92de3628fa919bd8a208b465f178822e10b800a01d8012732865e357806601d801202484d2146dc9a14685823f091169978f1d197dcf273d85322fb8c8e197850e1608b223f085ce17685d64249ce27308d0e1a58ea61a4465f1348f45178c00a72b822e10b85e23579fea1dd8d5e7fa9cae024a65e19d45e37f480b27fc9ff61569fe217887ba1a79d6a7fc912625897ea5fc925606f8ed277297f6ab18d8a1bc45e37fc9ff6323912601d80125f3924e41f97d63b486f236285e25f086065f1455b3238eae15685e1191c05e7fc814e06080964b6949e7f98f967fd86c23578a8a7fa422f002842e191822e73c8516141814e07881828168d5e087422f002842e191866e08b87ad01cc05271d8ba681c8f8a3f1858214b8072710422f002842e19b8506145a65601480961df821e3578cba19787369ea822d087c516025821d1dfdc767398ba681c8f9a3c28ce233488be3239cea3579cf519bd12601d8012493907e953a6463968bca5f097ca7318c7e36297c641f80125f39422af582da5a187525ef4647141851672b9efa7f4805e19b87ae2e79ff27be8ba601d8012995805e007808e78d828a81c8f863e4888a3f89fce1918d9e1a58c2d19bdff22e9912601d80125f3924e41f8b9e953a64639697c29bc9cc67f98c7e22f8d8a7fa97c63579ff619ba275107ce2638a841d103c40e7be441f2198dfd106c77e107841a73b444b7d28f6a721442f10b8d723bf9c860029f4a7d9844a6229f813bfc00a35c8f6a7d24d7310b800a3d78421331e8da2e7477b72b9fea1ddc1da75a4423108841a3df442372b84227f4442f00287767d29ee210b9f651ddc00a1038efe7be440f10284067f441a33aa81a27be400b331800a1dd877a103988a37ba7624a1440f00287761038d723584f5f0218cdf9f18b9d1ddc776337800a1de8f5e10384be0218b9e88b84ce8e98bd664887a64909e760f1a1093d7c4b2104477b1de8cc7448840d1dec00a1038cc61de8d731e9a1a5331c00a337840e13384b222ac7a64a5477b79daad67aa400b1de8b9e1038bd67c8877a2f6840e0028cde1dd97a625b84be2e78bd635c92a23a88dba485a96a6128e6222a8cc6496854a1e99e761509da13a8c42605ea6c135cdd5e75b842270c477b0028cde25d877a22184125e9477b46097a510adc5a0b4dd420769eb9002ccde10387762e7800a1de84be0b48bda21b8bda3518bd65fb8426631854a7c88912487888e35c84290b4ca02631959e48982d11deccde1dd97a61de9999109db266c88ed26ca429f3ab9901002cb9e337840e1dd87a64488d622f5a8da0a784263718bda7c8886e0ad94fe0029e19109e10e7af9e761099ea90a7d12235884be0a79849358de6279d840a7aa4cdf163840d27fc01265549c75929ab22719b21231db2a6ac8eda6c847ef21b87ee592440f10385951fbc0126ac440f43d84be2e790f60e6877610387ee39689b23a6908e2b18aea00497ce5f597ca5f08a2615b894e8d6817a08a9d867579d5675f948e2e9866e3599d891fbd802103d0f61dd88c61fb8e5a851a3463a6a8562a58cde0048f5e27f840e6aa99fe6239aae0f189427df4cdf0e68b9e26c877a3a8440f1038d79231cd6210447ef1dd88c61fb80123d78d7a318877a4888cde2549aad1fbc77a59487ee58348c71dd88c63d7cd7610448c744c801235e920a103c86e1598f5e89692ba1039f362319d554aedcf22319c314a8df427e9842272650f71dd851243d922b0e48b9e5229802a0e89b22ba908e6c580125da97ca5f397c251197b143dc7761448b9e42190f5482daba6ab8ed26ad50f71dd851238590f64828d62359922948bcd2a61b522b10a921f7579c860769f7d10ad21e0838c7210a81f1487debe10a9c59482c7761448e1641190f71dd85122e78e1643d9087021a7c5385d48a2e7839249b8e1699189b26c590865da8012) (ReplayFast.packedGroup 6 0x78dff27be9cae7fa9fe620f8d19001c05a07885823f28fc23e991160d68e3277e9df69b18be600183d90d6dfbe0f49dc50cbc09205f805a0cb83c23c1432f7fc864a2f99fed0c6c0720b9c48e00242af01c848200241f301d80124228f66286411704580929978072134805a349807505fc51a72b411701c8e76042411319d9fe9042c00a01c847d038c80e7a44073002858604280e201c867e7e0800a2e79f6679d8e220df85da6f08dc605fa4b225d87ed042c0e201c867e3479f860029e760df84e27b8848a04682ae1319e2e7d08c9216b894e25d9f7d01cc00a161807219f80e20028402347811212f810a8189d867cd8b9a3848ede1a485a5042c07219f810a12f860a0568112038800a10081f20b9a01202fa81a15581ae083837e0cb811a045831a7e48d82243835aa8a8e72092a38a1fb435b7e491eeada8df23fd431b39b9ae23f342e700280e201c84be12241f312f860a1009d827cc9ebe2e9aabe0838f9a4018f0a7e48dd6815919a338410b044867e01c80e200284be150860a12f846e0e684020c685560df837a0aa810a04581f20b9835a0108d4907cc1f216985da00486661a4c17a6ac41f36f08df207c45db16980126b745574078e227aa431b3138e220c64543122800911bdc0e7049df67608ef64659ebe06f8556815837e0de9cee80f811a09982b225c88fe2828c0607ccebe3fd41131318073002858619f80720028112144846e18290461a481f2083925a0eac2d214f9d620769fb90b4e03a0769d7507cd25a0b4407300285860028112144846e0cd867e0028112144846e038840201c860aac591c62f98b923888c26435905607ca0ae77141f306f8542758411300285860ea867e04485da7f0411300280e219f83aa07c8146061816a15b860a34786aa24aa66207a8f3242d9f5e411890625c81ae0448a3e66f46ab18284e21009e6e1aa86c2083877e7bc9fbaa3da6162bd46e730990d64158ce11aac69218241f3182866e07c43ab19f800a0ea9dfa1619fc215086090eac00a16184e219f80e200284021aa8be62e4860a45891c63888c264358f8a0ea46ab1009fbe77d88127cc467f162800919bc20e7af461b1869ce115ec69e3c0442f157ab850cdddfa73c81be761407373b9c9a710807273240e3038800a11e857a10b858a19b84c619f8336487467f19b857a00280e210b858a131867e7e1466f00280e215e842e11c9ee211e9c867e184021449f42324866e496874a998902d19bc00a15e858a087457b161800910bc00a038847a72184727b8805e7e18402a3c858a3e58f167219dba02b857a19b9e75038c00a11e84720389cf210b8512761858a20a86e60cd86a91b9c00a038847a73ca02a11c842e1449d86161882a7b0820e3be8e6e81086e61e0817a623482b06f9df91aac1da816442f038800a11c858a16184c67f0842e77e85db182853e810820e7b0442f7cd840220443372fd8bad038c00a161858a11e8472100842e14480e2176867e2fd8ff67e48bae39c8fee0b4820e0df837a0cb83368f586aa27982be79e8b9d19fc40211c847a16185da144867e1bc820e39ba54aa8a46f31009ec67509e623238deaaaf467f1618472144847a0b4820e0df837a0cd8e6ea8a8c6e17e8b9e19f886e23145db1449c7670c8ba6aaf8f9a3c285da73a8cd23228c8ea868dd673d45db70caabe3e68f0a2e992ba33840e3144839a182800a10085da1a786f22fd8ff683ba00a23f87760df837a09980e24fe8d4a00680420b98ebe9f99b9606f9b7d1dddd4206f9da11bcc86a20a81be32f469f1a79d7e06f9df11a7c1da0739d21176c60a6d99b6a70c9c42071855e1559cea73d9ce22fd8ff63af9c5a0df837a099a7e510bc00a161858a131821e10b869e4968186131858a161860a11c856e10086f2083837a1dd877e7bc9fb22e9a8f61e085da3e69ad22f48f0a7b6894e7ee477f14f8c927c9874a998a0351dde86a14f85091bcc4021b0de627a18c921d2a662383469f182847a1a4cc72186c20e716442f002858a16184c6182847a11c8402458842e46180b2017a8f63e58f16186866f0df8286041864720d897510bcba6161860a11e8472100842e017a8f63e58f9a3c58f0a191865f77c85427ee464702c85861828402186837e0a181060738f523249dc5186d4f2768460b5678012627442f71d9cea7109c9a2e985423248e32387a129087d04eae6405b3edabed002c00a0168b9e4218e75078dff27d29fee7f49dca7e380732e48d4d016c42e5e9821e078800a01c805914dde9277286527f84073363861a01c8cde009905101ccb9e3718d8e145814e060a6f2009910234a8c0a24f405b078842e002807642e805a7219f4a0729e7676ea652ab187ad016c072002842e078821e016807642e853602c81ca1ee87ae191860a0a29df9191c28a3e8460b134828a3c18f1a3ed886114dc05a01d90ba73c9cee2e487ba1eb9cca3888806710828b994aac501cc00a01d842e08790ba078805a)) (q (ReplayFast.packedGroup 6 0x180b73038a7a0fd4073015800601c8596115846202dab9a04d817e7af9ec67989eaa2f8822d05fc0d20df820e05ba346a8a416f8b491760ff4137726813673d40b7015807200185962e784621158d1eae68cc202d892a05b896e29e891e4ca8ec105bcdaea8a8dc66839f5e42b8c3694588b62ec40b702d9dfe073a05d02dc0b62539df21549fb901cc58a0158d7a00180720518c2a30684e204fc43a6004137153861901cc05635e856e00184e201ca542491a6ae9aa807e437826e220a6863a681172a48ff901cc00601c8a7a042c0060fb83f6382a14501cca7a01c40b7323810a1549df602d9db1042def27ef80b7110874901cc0720fd8bde02a80b68199f3a3b38442384907d02dc0b677d9db2110949d02dc5527bc9fbe3b38e22a1a40ab10e912901cc84273d8fba01bcf0a26e40679a8801600a9f95015c006119800b29ea6a1001c00a01c807600480067e19f4a01580b61238066143810a7574067120840204f405701b8e120019f8601c9f4a0028402015850e1459d5e0199f8202a81de0709f7e76e81d67219e76360865238e9f8902acb9205f406700180567578072145806e7e18076004800a3198c6e0199ab1015c0067e1807201d80120028402045805612084d279b80a901bc00601c9f4a01b81361439d5e05b810b22e810905fcfca3f187624158c3230988360199ed905bc006002807204d848e7d29d5e14584760759c8504dc06e0019f8601c8076004800a100811604d813f134806202a41370ab81170d6805502adf4a7d09dba0168b4204f406f01c80067d2800a02a806e1438516757851a11d8d8e35f8d82042c1c276e406f02a800601c8076004800a042aa2a3968b9e3a68aea66fa6f27de87aa046806d042c16a02a80e60019f8601c9f4a01d8012002840202d9f823638b9224a82ae1349f667d08e223249ad679d837e0469aa622690c23cd81e6148a17902dc07200280aa11d8e7502ac00672180727d280560759d5d019c8ce84f9f79015c00a0019c8601c847e024a65e00180723924007045807200280561eb87ba001851614391261008066021847622e906a32180b62f5854202a99220709dde1759dd61a585bd02ac7ba41a88ba1eb80764208d8e35f8cba0e380aa0dc876e91b869687a926e14b817a7779dd6175932502ac35e1cd84a604840670458072002805600185169d6848e31b897684f886e01982566bb405701c8006143811601588ba042405702a805601c8006002840205b40b71009ff27f49fee77281363888b9202d842e7fd416f01d816e15081c205e9df67778e226c9416f7f49fee75a8e22177413714384027fc9fd27fb9dca2f98e222e480b630990d2859a35617385d67f3a9ae1a5803a16e410b015831902ac072001850e0158d7e363800a02a8d8212340ab01580723638006145807600284021239eee02a854205e81c277d9dfa7778be63888b921b940ab1009ff27f49fee75a9fe62f98e222e488ce1b9405701c8006145811601d800a11d87ba1eb805614580b2ab1833e23780aa0198da2981823102ac5167fc9cae75a89623a89dae0769b266c8972e1d08a26b019921015c072001850e042815a045851600287ba1eb833e06980aaab188de4cb8c6a11d807684f80560198d5e08c405731a851684f84760e184027fc9cae75a9fe625880561f081da2e89fea3579ff62fb8c8e05b8cd643aa1663ba8b4e8ac8d9216785ce1709fcd042c00a01c8006145847602ccfa2063406305182c1001c06201c80760048006002406301c800a123832e045807201d8012002840204280921ee87ae134855e299818225d81360518836016829a0dc828605f80b201885823f28fc23e991160f68b3a072838a771406302c9f8e7f99dca0188e323c4455f01c810a024832e1348182051805a3c392267fa432f01c800a0cb807600480070d6848210080050d6c07215780090cbc07201d801200284020d68486134809206081460cb467728893fd192d9ce18c94bd0d6c00a31aa40604580724498402522a68611f8092134818225f87ba1eb81460549152016824a0a693760dca44e0d68d5e3bc435b3c3835916bcac21a6816235240071349e6e001455f11d8e69156c05a1824117045851b01c846f01d82e70049965045c072045800a11b851a0b945370709da1146c51610085368fc8bd635f850e3638d8232e807600491267bb855a150851a87a817a4df451b85ca46e146455b01d80127fc9d6a7f988ce4dfa1ea7a4a46e0df453735f850e3638d8214d45437609d8674886662e4880514dc51601d80127bb85364028542070817a77d9dde3889ab5150dd8274886662a645377fc9fd27fb9d6a4009fe50b9c07211b82e5146c37e1438d7e32e8d8e01d8012449896634e922d126ca5a0df446f01c81160028c6a145847611b8d5e100a13e25988de08c9ff272b9ff602c8c8e126855a157853511bc3c214543d311d83c301987790d6dff272b9dca7e39fea7f98e324068a89) (ReplayFast.packedGroup 6 0x7e68e8a49d8b8a2a59f3e0ff868201480060de85aa038410b00380520019c020428dbe02c410b001800e014810a9a8927a005a9fa141410b0038d5e0018c0e0e5810a7e6a6a27cf80362a59275042c0526288505041cf0e0449cad003c05235f800e0018052145845e33780169a8408f1178886021a7b5017c1ba0e99cae71d853a73d400f017814e001805235f8d860e984d2003808e04188f2a084107001805235f808e01784d236183a600383961d7a79ea15920d023c00e001805235fa54e5f7875e3008396876a8569bb400f01784d20538496001805235f8d860e9816a24a8c0201d80120e5a54e0418c6631a8e8a2e7948a9a192760608a922a58ac62ba8966023810a16aa822240903a045837e003a30a1838a0e1668d9e0cc9a3a0b6830e3d58f5a3f990ae19e8b121c69ad9045c27e0d382b61808a61042c926913837e03841070148d7e02ac00a001405f0148d7e14180570248006117ab629a84053001805601780aa3038ff601480af4048311014c052001805602a805e3038ff616184c6118846602b8dee6f0837e037c77671640af0148006015805e16184c611985a617680126ac817a12b40ab0148586014805612f84c602a86f27b040ab015805e00184c601484662e784620df837a05f80aa3d98166247857902aea2a371816e01bd3c6925405f16280530018056017810a0144067300a6a203792a9014c05e0149c16706800602a8c029a8a6ee03780da041405f0148006015805e13190427008335017c58e014a06a001805612f9f367059c1a131805e8188d7a2f881ca73c8066031a6ae2df8c16304806e09f80ae168801a22084ba04b915a848406f0de9ec1014c006015805201b810b303927a3fd406f014806e02ac006015859644784c612f80aaa45843a9ab8c120428ea28b49285042dd82755843e75b40ab447800601584be9aa843901bc006015a6ee9a8802a23c80da03784aa2cc8c02014859602a806d041e54e31d40ab00180569bba6a20368b32131869e0228df64a98aa2247408b300a68901bdcf66d99c426da806e31d9ce22d5873212e406f158829d014c00601584be16380524698c0e49e907e0fd8036440405301480e601b805602288f200a8109022c0e601584c6163805e12f813d01bc056131858e017800612f83f204f405301584c6163805e0018396019805216aa17643c8b522d98b6a2dbaa1a848837e8b48b9e0848dd1014c056131805e00184be014a6ae01b40531638056131805e0198d7a00184be2d98c1630483ea02a80ae006805202284ba893837a7989ec67509eb632388ce0ec40af049811e220826e6158e9a9a18a92a2540ab01584c601784be01bdc3271d9cf602a806e3e640ab01584c601784be10eaabd019c00601584be9aea6aa0fb83f26da9cf66d99c42036a7f602a8562738a36e0df8a5e10e907d017c0062cc84aa35d8579015c066001805614480ae017a0620419cf21158596073911d041dc1670684569aaa6ae02180c6312aa7a04940af0018056144845602b858e01980060158512041a0627059c1a1158d7a0459cf248a81cf114a029045c0c6312808608b8125041c45604540670018066015851211580af30383f60058cdd01cdf5a38f406700180561448456017806601c859644780e600180561448456165810611480ae80b9fa615388aa80640af02b9d6d041e0660159d820018512115859602b88aa43b40af76b959d01cc0060158512115805e019858e01c8186039922a38580ae114a02e7e9854e4a5850a0de40af819866e43b4073144922a38590e611483c9019c0060158512115807201985960918b527c8406701c805e0159cee70c9c9a04e806672690c643a911604da6c5019dcf62108cc23ee959e3c2806501cc0060158512115807202182462d483bd01cc056144858e01c813638540733308e15019c17a2d2405f001805614484569a88016a7e405701580061389f36019840211984621628586818a02a73c8aba388805e3e58f9a3c5909601c81ce4339dfa19180ae04182860df9ec1073e062816884630c40738188f2281a406701581ce1389f36019a06216580724474067138806600141cf00182324108d667009cf281681ce77e423316384e27cd9c16706800681a81168188d7a2f881ca73ca542491822f9aba6aa09b88823fe41cb1108ece384907e178818f3818e01045cd7618ea05901cc43e80a4057138800601c8586015a542491a6ae9aa8a5a09b8c1630498563a68a8e045405701c8056163843a4474073015800601c9042063859608b840211580d243383129ff8d1e07286c20df816e8c9aa2908bc18e001807241080561658402115822e2e780063038232182800629e89760ff92e22b285a60de801276881965c54233a8a8dc6172422f0018c0e34781ca08b82320de831b2b282af29e83fd08cdda20739eb908bcd3e351aa2a32da0ce24641cb7269c7673b9cea7328c922e98e222538952335a3be30c418f1628072)))) (q (q (q (ReplayFast.packedGroup 6 0x368aa3648581d638da7da0099c61075d26287a40730218071049cc66318812504ec06a00180522f38392917813a33d8c8633a8cce3e341cf10682167d2413b01a817e014809604e847631b814f053800504ec052622809604e41737f988c27fa414f13f89760f0413b05f806a9178212314406b05f806a053805200183929cc81e204e414f01a805202580060e4809b02d8077239939101ac006014817e01d81ce025aa2a13f87720758402053842601a9eee3a881f501ac1f207781727eea05680891fe817809a01a41f37609d7e199894e6d441d7001805205f807613f98c1073c076622805104ed26e02d407701d817e07c8ea60878216014800613f81ce08f81d63079c9a04e9ced087df4a7e39ff672b841a18941f301d809605f821e07c82171068215087df4a10681f3123aa15078c05a1a380b501dc1e207c8ea6087840205f807607381d673287963d141f30878402025817e014822e0f081f208c423f3369d8907cea2a1dc896e23781f20758f4508cc17e025814f053a70508bc4fe001421f025817e12c8212a8542171139c8504ec13a08f4213108844907ddd8a41e9d7a7609d6e2e58b3507cdd8a7579d6270c8c9a34041e300184fe01441cf7629d5e758862670c407701d9f4905fc05201ec4e600140777e39ff61899cad014c07614080521008006025817e11f84821eb81ce0a6a81e1598d96489807905fc09601480761408f9e05f41cf0168a0205386622fca81e11f4077014858601d821d05ace863168f8d01edf7e7cba05e77c807a8124077162805305a850201d805200180965e0805a280814e05180ce07881ce1e492624978cea33e910e87a91fe25b8a7625d41e3a8587461a3a3a202d41cf6f2853270741bb604926249799225ee968e443892e09882de0939805068cbc6aa3416b01d91220144077014807614080da04f809600187ba1eb81522fca81e0168d96489814901dc412014809606891829178e121dc8d621e98a0205a80763ab9b563ab81b9072dbca6ef840a70141bb3b8914a4248d1623789428039221068c41202584b2413a70505ae01a7dd840a7c940530258052314a45e2254053014850202580da068813e3eba45e05a41a302f817f016ab9905ac13e0368d5205281522ea894e23141531039f49053df4a7e385467fd414b7fa8e927df413f10d9f4a9a79fed036c1a23aa9f49014c0520259046ae640b733e90d9025ccf60014093718a395014c51eae68006014912a48c87bd01ddf8a7ce840a80b40530018d6e104400f221812d002c37e1bd9e91001c0520038516143800a01d80060b9809211687ba1eb8b1e02c4093014800a001800e5e985163378016021a6a2017400f0148006025800e04f809202d87ae1d080d904fc0960028052001850629e8db5003c0060258c0e003800a0148076a638506024845e0b987ba8028eb64468d3e32d8cb2378906a036409702d8052002800602584d21ee87ae023984a045c52642941133008c1245da72618b40970148506053800e025a5fe1244097014800a003850602d80061eb87ba023875e044814e100839611a92760608a96025891e3c381e1044cb9e0538b662daa5fe26840b7014800a11b400f00180b609e800d02ae706a858576429408f034833e9ff405f3ce9fee7f4845272b400f0148006141800e02a805e014800a00187ba01597a641aa6aa013405fa4583f1015e706a8585763b29ef9013c4327be9cae1109fed003c00a014807600493925f4850605380060e5800e10e9e566ed80c601fa3360aaa50e0de804e0ac8992085a82e16c849e8b48445003c052002807600497d20018c020629efa07d9fd1002c0060038052017808e1eb800a11680561ee828a02c400b01780920608152010808e0ee814a003805200187ba0449b7a1eb8732015906a05a800a0a2845a363892a30380760e58b9e9a1a2ee09282c60458f1a032a67a67341177fc9fee7f48e2218f41130178092001800a036cc0ead883fd023c0060028c0e0038052023900e143408f00180b6002405701780060028c0e0038052117900e014850e015805f001800a0038052145908a30387ae1cc82ad002c0060148d7e361800a023800e2f0845e30087ba9a8a6ee0369b7a0dc805e31f865aa3685f9017ccc6043400b0148506003800600287ba1eb8b1e35f8c5631a8c6610085163618a66300805d002c05235f80060028515042c0121fd899d003c00e0448d2e014810a36380063038076004813e36c81162b28f6612983fd04fc00e0448d2e014810a36380063038076004850e433831a0454113014810a3638006003813e36c811205f845a13480b105fc112042805239d849104fc006014810a363800e14381121418092303839625f8a7a0ff980a61ba4f2aaa41170de8a19044c0060039c020148c0e044a6ae02c411300180b6003410b0038d5e0428c6631581120148006117850642280ae3d98d2e0de81f1044c052001845e141908a32e846a3038396) (ReplayFast.packedGroup 6 0xa241630e4801e01880060148ca2135896e981897634d805a216926e31b9c6205c41574059fe9036c07682740c34f4a5a64eb94061f68945007c01e018800613387a61398d6244840871979f7d007c0060078052030a696018a73288b9922021813e5e0981e60497ee5a38a26926408701880869cc80060308bce13f809a9ea83bd030c062014a22e0308c2200180522fd801ea1280c2018a7321ee8f6e11f40c301880521338ebe021a73246ea22eaad80060e48bce13f80c202681b24cb8d3216e898e8758e8223b81560b040c300184fe02183d1007c08601880520018dee74380c200780da9d8813e5e0981251c97ba5fb910e28a8bfa7fa9f7e5a3902614a852e1d1a5ea2be9e01036cdee2c18ca22fd81b6350a73246e8a562088bb61ee8e360918dc6008a3a2074a789030c06237b80860018052328a72606887ae1ee874646e80c2120847e2fd82329fb8245030c08601887ae1d191ba001805232881a21ee839213f824634daac6026401f7438bce13f84d69cca22e030816aa5c801e5e0a70a01640c388b9d0e3288bf60078d41021c05225b88fe23d806234da60625d821600180da06e87ae1ee87463af873a021813e09e97820168d4a00680420588eba3af8b0633ea09e092898e85f8372296915a2244087014896e23f806234da60625d82162c180060e484fe135805a49b80b282780860308882aa7428b2c18eba16b4217001805201880da06e89761eb87ba12387463db41bb3288bf63f4a84a3508886241847e13f80b1007cd363288bce00740db01880da9d887ae6c787b9036c06274380060148ca22ed8bf635082160e8888688b801e0368bb686986de88ba73274381b909ec39a0169231007c3920ef801e00985ba34c9c6287542170188dee9c9897505ccdee27340ef347874e61c406305c806203b809600180523288e4234f8c06085848e1208e3e6f08086295a3e1085c006014817203b80620258ca234f8c069c9821625d8099085c0520018e4205c821603b42472e2a1ea36ea2a20dc4233068823108fd1d60244233ad98a5e97f803e087dc624ef421713f848105cc0ee1618171078c20e10a4173025800601481e21398ca234f8c06351890eac68e42132806203b8c8638f848a39f8e82295a0fa277a81a0d0860a3478b1605c41e303b858601480960018ca234f8c062dc92063ad8e4201880ee13c84e6001892e38f9bc2295848a25d83e20df9eba7ad9d4220e9ebd024ccce02441c73338c59018c00603b8096a8a81e207180523908062ac681f71098ea207c41c7078809600181c69c184d601641c707181e212080ed078c096a8a858603b41cf0ea8c7105cdf7e7ee853e80e40ef02580060148ca205c81f60788e4203b80be01c8df234f40ef001805202580ee39081ce5e942138bb8daa82741f703b800607884fe62b80b1078c1c603b809604f97a5075c1d638b926271841df136805a5e041db00180b2041aa3e71ea70d074cbb636580a22468a962aa8ab60248e9600880c210740ef00181c603b84e648440ef071809600180ee31441c70018e42014417300180529a58096a858172070c13e2f3816905cea169a580ef1398411026c09a07080ed053c14e75a416b04f81ce02183bd028c7ce1f482b9026c16a74840530018052028809a9efa0f605c41af1d780b5026c0a200180520e6809605ca0f639ca45a02641730288006014875e0e680b504eccae0e6a21ea6da0f503bddca0719fe9028c00601484d602880ee12080ee028813e03b8096a858006014839a32b926204e416b75a81d275f413b0688139053c13e7d29efa2e69fed052c5367a4413b3e38c8503bc05200184d604e85660018bb6025805232b80a2053814a22e875e1eb87ba13687720e68d9606b816a31b8c4687a9c6238da2a227889220dc9afe03b829905ac4260708171052c13a15980062ed80960148cae05380a21368d9605a94660e6a1ea22e87ba0528a563109c89052cc7a04b8bfe0d789226bf814a49c9df105aea16109816a05288c2a9a41c307781c277c41af75a9d8a757816a22b9d21053c13a053800615980521328d9606b814a7cb9fea8179f7e81283ae14c8f8a344a02106bc8c605fc94e347414f053813a014800632b839a2ed8d6a519a1ea319800632b839a45f416b75a9d5e1019d55053c00633daa2904ec0a211f814e02580a2036813a0018052136806a00184da2ed8cae0e680b225d896ea8d8c422178b0213d81d628284161eb414f0288096036847e314413b02580a2036847ea8540a300184ca014406b01a80a27fa8f3e73a40a307681de72b406b75a8f3e70c4053014800601a8bce0e48cf60288cea32193023e340a3014988a025813a01a80060148bce0e4817e05384fe321a0ce123a71e36e80160068026028816a8f28caa25d891606b8579053c17e01a8c6e0148472025814d05fc09601a805200184fe05f8bda139aa3e0f0417f05f8006014809601a8cea00184fe2f3839208483c2)) (q (ReplayFast.packedGroup 6 0x68a67e02c8e828a8837d02ccb02242823e32a891502ac04e002a822000800617a80aa9178e5a1d58ca22a7868e23440ab013800aa08a4f200083e612480060268396022850202389761a98802a4d9aa213794e5002c00201380d2117816e001809a13f8009026c0d21eb87ba2c7808e0cf8502117816e0dc408b32ba0f60718cce3724073333889d015e6ae30480c69a8816e4a1404f0018cf6000804e0158462410806a1d780c69a88b7e00184e6132801ea85a70601c90e610f83c9015c00201380c6001808a026a6ae9a88c0e01a8cf602a84d6015409b0018cf602280020e5800602c875e02680b6a8a409b02c804e000845a11a809a851a9163049e8d026c04e1ee87ae02c808a001a70604584da026891e25d8166046916502cc04e000845a11a808a03183960018ca23038c228028d3e381a22e3969ea23b183de02c807633e80da084898e3a0a07a97f40b311a845a3088ca23038d3e88b809a03b813d022c00201380c6001808a9ab8b7e9a88b6e007408b0018cf6000804e031846a05b845a022811218ba4f20ff408b013800200180521d781a21168396140809a32b897687aa725014c0c611a816e321845a0e58ca23038c22718a4f20098121013c00633d80520008006033808a02c84f20018052033800202280b2054804e9afaa1688b889502cc0b2165814a44840cf00180de13c8006037805200083960548ca23038d42802814e34f8e5a7a880e2041897623f80cd054c006136805200083961d7811602da705053c00603780520008ca23038d3e1338e5a7a8814e13f8491053cca23038d3e3afa00a0e5a84a064887e04140df01480020e58006053aa2a3969ea215e80de06b80ef25b8976208aa2a2c1839630380cf036898e37e849a28240872968371014c00633d80020018086033859603b9206182805202c84da04540ef0e5a1a601a8e023968ca23038d4217a83f60688a9e00d928d033c00603b84f2033810503bc57a033c0ee00083960548005021c00605584f20018002033808607640cf055800613f80ce1618491056c3963288c0e0f58d3234f40cf00181a213680020e58c021198c6e1eb87ba25d80a205680ce3288245056c7460a68e42045415715e8006000814e0218396054ccfa33aaa3ea8d87ca5d340872eda6a200d8cea021414f16180b1052c4e610e413f0529d41007c396068801e87a9291013c0b213f804d03bc00211a846631b897604140cf1d780020018bb6300839633a8245030c43aa85407301c9f39021c3963008c7a295821d01cddb21549ef101ac18e851406338f8a5603b405b017aa15014c3963288c0e3ad911a2e2401f7188c85000c00633d8002007800601a84fe0148fae22584f204f4053001800201a84fe007805213c805a04f81de981818a604910e7fa405b0018062007800201a84f28698dee13f80523288bf606d8a56350805a05180ce8c68192072925d016c4da13f81de016aa32054406b000801e1658002007800601a8fae070889501ac0020078062014800686980c2275a60637b8e129fb8086062814e01a80be01c408737b8ca22fd81b60648d4229589128c68346223841602140c300180520188dee0308b522f38bc648d85026e189e2a8da555030e7ee030809a01880020018052328896ea8d8d3605a81d5030c05200180029fb8ca22fd81b603080a27189b868e78d41030c00636580b1021d036140400300180c213c80c2100801e0188052001800202184ca1398cfa496815a05881567af855679d415700780520018062396820e3b18c0637e8156036416337b902232192e26f098f636e91eea7780264a3415b056a1a60838e124629e61021c00203084020078062014800613284e633e8172058817621691c6ac580864588e221e28b9a07c9b2505dc0a24088c864b898f636e8d326bf929d05cc006030801e13280020188976058811a4b8885a0df9191058c00603084e60008489035dade0049675000c0c20078052001847a2fd83d600084ca24180d6056c85a48781e207340d700180c20148bf60f58002241847a01881e286940030308006014847a2ed8062007857a1328bf62c1897631b885a000854a0378ebe84b8175030c062007800601480c20358bf634d84da1828d9a01640d700180c213f84da035848679b801e15640d700180c213f8f9e00180c21368052328801e01884fe03580a2016885a37b8c6e11fab668a8929a718415734794123b7938d035c06201480d634d896d035c006030801e0188052328a60625d84da016885a49b8deea8d8c6e48d929a8b940c30188052058815614080c234d8c063fa8099030c156140839a0148062058817e7e4815a035ab0e030a81a12140d7007806200180da01a8dfa8f7a819030c00613d805233e9f923288d4224380d60e6806237ba1a605c86960d1828a0308e82084417f0588099055c1620078006135860a055817e27141630018052058a60602c8d9612041730e6a1a631b81723a08382) (ReplayFast.packedGroup 6 0x1da9aa6341a211021c93a002405301e8032004800a3968afe38480520078a3a2b8abc6af4876a3f78d06021805a88494a9025c01264b4053384807a00c800a1ae8052024c996090808a39680123f7805a2b9a2d633d8e8e92c87ea78f407b27f8031018c9fe014cb1a02440331b6800a00c86d601480621739b62573406300280321b5805256e866a24a95ce740836e37b8e5a29389ee2bf8ae60bd91aa56a865ab028095014d5ca8c9a27e3968b1a8b5806201e805202b88e2588a08656894423cb9639014cb1a03c91ca014407b57695e2579807900cc6da1b5800a57295ba00ca2d62c6809a56f95b654f95aaa2f95ad026c0ae3818097396953e56f957a56b82de18d40338b58b1a8c986e289f803101ed5de50b957e205abc900cd5b650a95be56a957a03e8031018cb1a03c96564748d55014cd565934033067893618ca3923d08f4e3f582a23cc805297d853207b400b1b68032004996e01e800a740836e08d800a00c807a01889fe740836e00486ba025865a1b58dae657801264b99520b6951a834a2c1025c01264380965b04093004995aaf596c101ec00a00ca27e01889fa89f80121ae89fe657808a0048091018c0328b582e5013dcb2acd403357295d200c800a9df895e24a95ba018942a89f857e56f86d6013954e0ca9601013c8161f68a16026804e06f86fa418906630d903e546a30e212404f2b587da285804ea1ea4ca03f904a36b807a54d409b0dd819a54f40639df895e8b5892a50c962e89f8236228954258c897a2b586d657e8e4e0b7885500cd5b20029d020a1836e56e80b227ea77e2578032570809a03e87da56f95aa09780a900ce77e2578ae62938afe37d827e00c8dae57080fa28c87da546806256f40b38b595b502bc94a24d962d02aca322e3884d026c62256a408b004822652a40870049951002c6da1ae808a021800a6ad962289f971aaf59ac203a80d5002c0860358086022801259f809a598a27e5548706593a2d6a20963a595a4ce066906e3e0800a0c9409b004a27e5548706294aae224a964e0359552294a2d603a963a5958816066a94aa1f837641c826203984a246b95ed021c08a89f80861ae95b265596c2af5996603a9959025c2ce426408b022996a02294aa026808a1b586ba56c809600780aa3418cee64b99660b6a88202b8e4e65b40af8b08f5605e8ade65480fa6d7830a656409702580ab8b59965026c08a1b586ba58399a268d82da6aca2d66a680fa026a8826aa806a623409b00781320899106386a1c5025c226024c4c2654408f00495cd022c01257380870048ed6574407f274966101ee6663aba94901cc19e60c406b376913d018d076213405f28782260a4405ba19a085014cdde8cb404f2b5abe9007c9d229b400b568967e3429655001c0f603f94f5000c006000800a00784620138cf6165404f002858e000804e002801e118805649f80062cc84f207d8002013800a0078462015927e001aa16034a6aa016a6ae1398b3225b897622080521e8405b09f826e9ea811d014dc0e6ef843e701401f0018cf6007800a165801e01380060028002014805aa8a8e5aa158e063b19f0a08384f210a405b00080520f9800a007804e0018b320e58c860688dba3a0805a9178cea024405b4c08159014c002002801e01380062cc80d20c483fe304a146a8a8e3ea8a8a56ae684ca13caa3607881360b480520c0a935014e05e1539fb9007c00a163801e013800a0008b320149c0201a80c2000800a013805285d8c12700a6ba00780061328b328b48e3e10e8a565e0826a04d40531618009007c07a002c00633d8002002804e700806a0018052016a1762db8b7e034a6a2007aa29016d8ae0224053000800a0139c0201a80d29a8805200280060178cf631440530258002013800a70080d2001a1769aea6a201a8c120168c866de8e3e39f8e8283e81a5002c0020138006002805233d845a02280d2a8a8e5a018850201fa81d018e0f601c85a9014c00633d800a000804e03480629ff8052a8a8e5a01fcfde01f4053018800201380d29ff80526dea82101fc3122dd407302b8fbd018c04e0018052140a0f6000800a0348cfa018aa2a68580ae51a8139018c04e0008006014850283d80d2962a3a9014c22e025800a000804e0348006014aa2a39683c27c28071014c006000804e1178bce03483961ee87aeab1a67e0cf80522c0a7aa069868e018815e0f0807e476924226194260928ca62e28e6623e407f0f08976021889101ce146a158785018c7421e1a145014cca23038d3e1d08311002c00633d8002013800a116808a034846a05b8c860e58006014a45e3338062804807e051a81e4d5862e8dc80722958ff9018c002002846a0018052013845a022a45e3338c8637181a2034816e0e5850232ba1ea018408b1eb88ba1ee808e140400b013800aa08a4f237d80020f98492001809a06880d20e580aa8698e42182808a1409c929878976519892e8bba70e02c88023d882566a840b3))) (q (q (ReplayFast.packedGroup 6 0x158612849802e266410f2c380320dca7d601640ff8a8ab3a2e7405b016805204d82c628480fe5999921016c1362c380320dcac0e014aab60b1992201694ca61487220b38a12096a2fa043923d04dc0520b18a12651984a2fe999904cca122bb951e3ec412b39682869d88dee4638c629248bba65d410f0898f723dd8f5a3d28c95042d0b23d290ae3d690aa72c82ce089825a8dfab020c140ff297873237da58a09ba2d21fc9fca1618616300a6a231e93c6043405b00c96da0b3a0825e7805902feb0a8369519025c0325b7405b9829999014d6da00cc13e01480960ba8031014c13e01682660208b0e02580321d493fa3fba3de3ef89e637e8d2e1bb905a17086b635680be0af403300c8082004996d00cc0822c38ea6602805a00c8aea03f94de020805229182662c284ea004934a04c9a3d03fc01201680820148ea600c8b0e602812a4d2813668f40333a980822c3980a050805a00c8a5a09980822c2801204f809603f93824e1ab125e298962a4814a04197ca718857627d86066af40ff016803204f8096a498a5a09980822c280124b092ca643ab125e2810a2a480e204180fe65641433b480820049ab66648032020805a0048142a4999fe62380e28259aa9052c9f2ab440333b480820048032052a44a42b903230d81520539ac9054c082052801200ca44a42b8c3640c814e6258082004814a00ca44a42b903230d809601682e605393866a7938242a82a21a19abe4f28ce6033414f05e801265487f654688da81f8dae3328a822e786ba5084097014808202541433a980822c388c5042c08234940e3250819e3429f5e42a82a244d88ea29f80e1014c05202080124b0405302080120148142adb810a2899969042c1420148aea04fa83a1ae82da042814b02089fd051c0f247e88b21d7414301680522c3808204f980a04dcaea3719e5a87f87ca4f24053020814a04f8cf6014410b81da449014c2da2b4801265792c64b292be25e8a12042995605e894e508a44a95d813642a90ae08a822265680520a890320c288a2ad1a86e97d8e52395867205087e62fa8819042ca122b48012654889a42b8f5a30d99560518109052cb0e020980a02082da0168ad2004813e052995e4b2996e25e8a12393814e65689f64f2414f2508b1242aa9c6655414b04f80820048cf60b6995e654889a42b8f5a30d87f6655a516051e2c236ba57904fc0820b9413b29789b28a6413721d8d8a061856e52341331fe8aea2618c6284c8dc604180ee87fa2e5048d3e614540ef01287ca26f40839cc808102cc70a0a54083020917201640830208586016835e04d408304680ee016a77a0d782662c28a5e73481aa02081320488eeea7c915602181361e791224c092fa02c41371b687b902cd2ae02ca09e1078b9d04cc05a0d790f9048cb0a9ae834a9fd410737ca34903bc73e016a77a0d782722c98266b0583561ed858685d405b2c38012041837e2c28ad252a81323968a6a903992e64382da09780ee016902a65481222ba8a3e655876a74f41230048242657808a78540ef28a801203b812104cc01204194aa2c3980a03b813213a995e65586d68d64133041801252a8b0e60280ee28a992e0b6812395d9955041e7320414113666a65a660410704487367f281121b48106046a9aa0b182268d69999044c1120418b0a2b48b0e04893aa04693a209782da1b68cf61639fca1ee8b9e1b7829a0ce80da04c8aea5098dceae08e46398a74e0e481364c599de2e2a7de30f902a35f998a3028b5a0f341373b48de68238c3e5348d7e24a8cfe835a15e3ac41331b68cf62e78dae0b1a0e6499863266740db4eaaa02036862a8974123041812204c8592319a3f227e8dae0b182262d8892a33d8d8d04cc6da33d858e2e78dae3718a720b1839a0898b6224a8952361a15a5348cba4b39c61048c10628a89fa0b1822665182da95d9999047d3a666741131cf9fca09f873e041811a37da99a18582c61b682268d68112962a24e15b81862cc89da38f8a5665c4113044811b2c3a5b5044c27e1cf810637da99a18582c609086da089a35a6de858601599a2651984a5e9871a03d9c49041c10649294c1041e73204182c645a94ca3b494c61b69c6e530410704194a29cc8a12529916e45a94ca3b494c6530811252d86da1638cf62e78dae52ca44a42b811630d8d7e5469521045cd2a348986d044d4ca39389427d790aa44d80e251f41071cf9fca53040ff27d9c6103bc01208682261e640e33798726ad340df33ca74d036e6be9bb8d7d035c80a4d8405ba738059034cae207e40cf39e87c5031caa222940c3002919d02cce5e2a740af002a1b502ac58a123409b0028765024cace24c408737ca29d01fc7361eb407b00ca44a2269a9901cd31a8d1406347780124e24033284a619002c6da00c800a0b9405301c9959002c6da014a27e00280321ae8061014c03201e80528b7801265a407b014807a00c80120028e5a2bf8fde02194ea024805a01f8a3a2b8abc6) (ReplayFast.packedGroup 6 0x2bc0ae57340bb02aa74e034a5bd02bc03e57280c2397a2d602e80ae1b687ba0d9a68e00a95d256b953e50a814e043a882257955a5658dd102ec03e2b9ab1257240af1b6803e2b9a83a572407f2bf82422cf820a86f80c6092403f00f858e96d807e00f858616386da12c99ca1b684ce1e98122161a22e38080462baa3a613992ad01fc03e01ac58e572403f05080ba00c99ce1b680ae050807e02e803267487ba0d794be1eb833a0a69b7a00f80229a18cf600a8dae4ea99424bc80da097864a037a2ba0b18aea509816a30f8d7ea508c0a34a83ce66a806a65f40bb01f814202b86da00fa68633d87ae1ee802a0dc876e02e99ce032826e1b680462b489862ba94263738a463a68e6267796de823984e6b3a89666140bb1b687ba0dc807e02b87ae1db826e050803e0088cf61b7802a36b80ba6748dda61196d665081960b38c5e3938f723de8f823d68c363cc9146ac88eb266a8cfe361999624a895a05ea24a079997e08680e654687fe0af40bb09b8ed20118a262618aea3738a463a680ba05796e102ed70e69b8166055407f05080ae00f802a36b807e9628152ac48aea0b1804667393aa67498465b59996098a0822728f723dd99aa30d8fda5468a8665f80baa804143a9b80af1b6803e0088cf600aa732aada22e396857299182e29d38bd6887a16e02b804661196d666599aa0b3893618d40af57395aa54f95c656e957aa81a49900fe5b61b687ba9cc837200f818100ac6da05f8ae687980ae9a38b9e33d81421619946572818e0d9a3768fb82c60908029063d9da67581875b694c204397a5050c6da05f8ae63a58e5e87980ae9a38b9e33e8cf61ee87ae00883661db80569fe816a05082c665195ca67599da5b6a502530414386f804e050417f05f86da2e7858633da5b613384b21e99eb2675417f1b68b9e33d817e88ba5b505fc17e1b687ae2e78cf607f9b8696c81860928e5a9b0876e062c03267241871b68b9e33d81836728046572417f1b68b9e33daab6879a6c22ba8046672409b7bf895e03c8099021c39e17b868a021816905dca4e2b986da1eb876e91780ae8e988ca408802294641732ab8aa6971a2ed04ccdc2398a2ee30e813235f8d2a25940a333d8b9e36180a25348d8e61b8c6632e8a7105bd5d200c99d1019c7ae09d8586019868a19340ab2bf8cf6030a2d600880de2e78aae3978dd228e9baea2085fe0268d0630f80a905ae2ee369416772c8352a5f8196637926e1e8a2ed00fc4ce1e98e5aaad8b061b6803d04fc7ae13282d500fc9862ba8a465099ca63a688ca00f876a33aa7ee8878b8a02d9cc604f416304b86421c4415f6148bfa668415b03da1f9055d0aa9124103100862a04083c604b9c82432a6be9ae9c3d054c6ce01f9b3d053d53e50a95ce56d885256f414b311a96d050e63e2d1820682f413f3038c0a456848d01fc6ce01f413b2b68226486a1fa13e907102cc62a02c4137174a74d04ccdf2295a961017cc5e096805e3dd403b03d99de1908039017cf4a017412b04b945a3209cd5048d1221ee40df2d583ba037411f096a286450831d041d91e52fa6ce5b5409f2618a422ba8dc6796a13250983fa3a58b9e98ea8fe027a09e2a9a4da0818105034e2d633d80d220c411b1b68cf600889b2a89403f3968b061b689862ba8a461daa3a621e8759008c03e00881829fb410f902825a9f040bf17c9321025ce66acc84d62ca405b33e84ca37485b61a8404f209882e25a403b61499de0658a3682c402b01489ad006c04200a801a00e804d015c68e4814053a7b99d5013e8de0bc404701380460b18a122b48b0e0148056aad86d2000a8d20658cf6163978aa4c82e201682fe047894e926948e4ea85761cca532a80405b36b948a2ef8e662d8a5c224a907236394d272ca54e2e2a3120d4405701482ce01380460b18a121b68cf61638b9ea4c82e29d383922f58dd22da8056133913a1b7a98a60f81960c89cb242aa44a6634057284a8d24e88bfa04740530118032014aab60258ed25b8405300c82c628480523b496e2013857201186da33d858ea898dae0b8969647c96ca02fa74e91296c62f590aa362a21e0a896ce851819e33fa5f9014c046025404f0b1804e88b84ce1b7992201482ce0988ab2093404f046804701680461b4810e2979efe00caab60b18ad2013a35a66896ca4b4983a4b5872e0b3a98a6b3a256718998e27d9971013c05a01186d20438a5e7bf8b0e00c865638482c6004821a01380020be82fe33d978a16386c62ef8ffe4278ee201580ce319a46e0528d8e35f8a0624a896604c8116065926d033ccf629c84b64f280269f18121015ccf647d96965ae9c6203880ce5b3404f297873237d826e8aa861601582bd011c03201682c62848ad20438a5e1b6812a086804662aa35a04ea25636b89a664d96ca668983a41c82da013412b00c805a04382c6284802e04d813e1c3a98a04a93b904fd82e642a49a64d413700c91f204e93b900bca5e8608df6196826e8aa82be)) (q (ReplayFast.packedGroup 6 0xbd928206983fe2498ebe1a88096132848242f802a1f8924e1e39fdd009c01e00680264e44023080800d007c00e005801e01d94063b48aea232941d007c00e2e0898a2e18b5e2ba80020088e5a26d856a0518571006c00ea2080f1003c0f21f48b822e18b5e003801a007905e26d8e5a8d1a8561b7802e018803a00480324c7937e4de9202098867500ec0164798ede470402f9cc8571007c01a0008021006c00e00580f22c6895e2b991be8b5aae2294802600b801e0d99b2e00691c24df937a43f934d00bc0f225791b9009c0160048981008ce8a005c00200580624a2800d005c00e005800203ca9d64e6801247a40173b68016000920200c91c1005c01628a80021f28eda79693864dfa44a04291c1005c002005801b45e8012457400f000800e47840170059d0200687ca7968016009803603ba4860ad9bc2049804e478401b0059d021f29e5a29780f22c0a73e018801a0088012480931e00b939a8209cb24e490aa179807900bc0f237ba16e4e440230059d0201880f24708eda47a8dee85b91e1006c016740806249480321874017005836a1f29e5a4bc804646c401746c800f00492c9001d2c200491a9000c6da003858e33d801a49280020108b7a2928abd000c016003858e1b6801a0018c666de8cf635f8c220ed8cfe9f580229ee833e0288b9e371835e0b1aab2000924a9cc8dc236b86de3848772045803a52f8ee64538ff200b9242259a3ca039816e1b29942393813900ec6da003858e33d80060058c6635f801a00881169ee8b9e37182c6aac9b7a0a6a732020816e56a80e256f402f00186da0038cf62e7a7d6006858e008a7ba0cf80a2aac8132ae0401700386da006924a33d8b9e16381362de8006003858e33d86da2e78a72006924a04d8cba35f8c622d99b7a9f580229ee833e028892a0d7aab20a68dc236e80162b1802e52f991e65f81025e8402f020942a56a912e556401b00680061b6800e33d8b9e370a7d6163802200b803a0dc402f001800e163a58a37d86da33d8b9e371802e91ba8da4dda06e974401b00186da0038cf62e78dc21638022006803b2b98a4e026a381006c0061b6800e33d8b9e371858e04680229eea7d60dc8a5e1db801a01b803e49b92f2009804a01082c60118a1246d91a292691cd006c022033400f001800eaac818a572400f00ea68e1b6800602782c67408ae62938afe0148056572800e0068df695a87f238f8dae36e80661e98086005814a3008612094805a2b6805e530401b00395ca00e8052015a68e1b6800602782c62938ae61db8176161801a36b806a517a1425a0406b5308ada968805f0898159006cc868998e96953a6ee05c92b245a926a4ad80b248e400f00e8052015a68e1b6800602782422b9a3822939d02399a1e65818dba3708cea003803a2b99606001a1e636e8dae39995ca9a386da02782c6740813e1e98019016d45e28b9681006d6da28b94c1005c02205a400f37da58a1cc8e3e16184f2139801600685c600380a60bb8281014c006740aab688b84ce1e98175013c046501403b00186da00e809e0dc82c604887b20138732572804652f984665096d603d805d013c6de0b195ca011810500ec03a57280561b68006672804637192fa03f403f36e8e66052a09e718948a12d86b214385067a083b6270403b001ab6e060402b7f48e227fb401713287a61ab40071b6802a00fa68e2b9807e163858657280ae00e80160d981228dda3ee0b1824202f812e00182260149c51005c03e01f858e16180aa005a68e063994500ec0ae1b6802a00f807e16385865728ae69a3803a0d981228dda3ee19082c609080be089a9ee791403b02b803e01f858e16180aa00595ca9a399465b681860b6803a5eb401701f858e67580ae01a807e00f8ae658184ca33a8cfa332858e02a89ea0158e66161a68e00a86da02da8de00686a2acc86ae9fe8d9e9fa805a0b2a09e005a7aa86f8872013a0be17d96da9ec80baa138c820149de604a40bb35188d603d803a1ba9cdd02dc0ae00f807e1618ae69a386da1e981228fb816102bc07e00f858e9a394c101ac06a01f40ab01f8586163803e2b986da88b84ce8e984b238087a613992ae048407f00fa68e00a8dae1b687ba1eb83661b780ae01f80ba03180d603680b603480aa1db40b703280b5036c03e01fa68e53140d701f99d5031c07e00f8ae6ac499d502ec07e1b6803e2b9a83a67540b70b19266505407f02b86da1eb803e1ee83662b980c601fa83a1db803e01f80c23978e6233d802a02b80c61b687ae9a380b901fc02a00f80ae03186da1eb86de1ee83662b9a68e01f994653096da9798f7a3e08f3245199da6128dda3938eb206586bea13811101fcdae1b687ba0d996da1b687ba0d987ae1b780c665182da9a38e5a0088ae6232a3a602d807e33e8cca530a14204782c628ea1be50989aa8278d320359cc6303848e23540c71b687ba0d98ae69a3aab6962ab12676992253096da66682625a689ca03e99aea139981) (ReplayFast.packedGroup 4 0x7802a0018a4e0028ae60088dba3709efe009402b3b5808d008ca4e00280222e7a2623978029009c02a0098e9900bc24256c995e65599521fd808a2529e4d005c00a00b86da005402f1b586da00d803e00b804300c95b100fc03660c803e65a8ed265b8e5a0c5807200d992e1c595b200f996a3b4996e28981960d49cb242a801e34b995a95b995500fc0361b6804a657804200f804665b871e1ae95b22b4a132086910a20794aa1c0990d012c04200f80361b695b20b780361ae942265540471b68036007800f37b8006917a16e0038cfe65699560a39951010c02e00c80361b695b100fc0361b6992d00dc036002803a3b6816d00ecede00495ce001a45e33f801ea75800e56f95b60a395b900dc01e1dc801a00b80121b595ae0b78ede5738036004a9d656f809256e40373b695d100bc00a5b580061b696c23b68ede00796e25b7a45e003a9d633f96c65b2828e5b3400f0038e9d00ac00e8b64027003a2ed008c00a86c40070008005007c0026598012572401b3499579005d96200495c5003c0164c2801e00887ca003a7662db801628e8ae200680f286f89561bfa37626a800a2c087d201287ce01080360fe823a88882a682f802639687de96b8e9a))))) (q (q (ReplayFast.packedGroup 3 0x1fd995e8dd89aa086872a32794aa0d896c1008c00a56c800a00a96c20048026656819e0089962655893605e8af23279c7e3c9904a08680e607aab4615d87d65e489aa65784ee1fd402b004800a009995a0678022658995656ca2d689f995252a86fa03e9ee641b40270028022658802a002895e005a2d6a20802500ac00a00880ea658402789fa80600b40230028022643996a2898b0e004980a3fba32664b99562fe96c1008c00a65a8a260049956926801b01096c1004c002006400b004800a00895c5002c03a00240230078022002c0125748eda002402339680c1002d5c6) (ReplayFast.packedGroup 2 0x65ba50a72c90aa9129955003c00a00999620038021001c00a655800a0088016001802a71b995d00ac00a0099962284894e008801256c817a00c96c20de81969268fb26b9990d009c0220028a4e009995a257aae1009e2d6004819e002995656c817a65486fa418906e40c8f36ad187d6)) (ReplayFast.packedGroup 1 0x1e000800a0099962006800a009996200194aa28a8012096800e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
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
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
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
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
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
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3361:=zb 4 0 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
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
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  intro h8 h16 h26 h56 h64 h72 h78 h86 h87 h90 h92 h102 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33691 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 5 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z989,(R (zp true [47,55] [16] 1 0 (by decide)) u56 56),Z989,Z989⟩,⟨(R Z1778 u102 102),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z161,(zb 54 1 (by decide)),Z161,Z161⟩,⟨(R u86 Z1142 86),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2029,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87),Z2029,Z2029⟩,⟨Z2801,(zp false [3,33,39] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z429,(zp true [14,31] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1404,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u56 56) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1581,(zp true [14,28,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3325,(zp false [17,23,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 3 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1005,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1853,(R (R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨Z2662,(zp false [3,6,29] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z218,(zb 62 4 (by decide)),Z218,Z218⟩,⟨Z1160,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u8 Z2058 8),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2836 u87 87),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [19,26] [16] 1 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1433,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1433,Z1433⟩,⟨bk107.2.1.2.2.1.1,(zp true [28,31,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z764,(zp true [26,59] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1605,(zp true [14,38,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.1.2.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3432,(zp false [18,20,29] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1037 u92 92),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1881,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87),Z1881,Z1881⟩,⟨Z2679,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2889,(zp false [5,29,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1489,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1489,Z1489⟩,⟨bk45.1.2.1.2.1,(zp true [28,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u126 Z3201 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,41] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u64 Z1632 64),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,33] [40] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3467,(zp false [18,29,51] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u86 Z1123 86),(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1956,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u87 87) u102 102),Z1956,Z1956⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z2983 126),(zp false [6,20,24] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1540 u22 22) u26 26),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨(R u109 Z2328 109),(zp true [31,38,59] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u128 128),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z936,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z936,Z936⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3545,(zp false [20,29,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 4 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z993,(R (zp true [55,59] [16] 1 0 (by decide)) u56 56),Z993,Z993⟩,⟨(R Z1782 u102 102),(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z177,(zb 57 0 (by decide)),Z177,Z177⟩,⟨(R u86 Z1146 86),(zp true [11,41,47] [] 0 0 (by decide)),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2041,(R (R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2041,Z2041⟩,⟨(R Z2810 u56 56),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1410 u92 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3052,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1585,(zp true [14,31,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(zp true [35,59,62] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3351,(zp false [17,24,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,(zb 37 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z35⟩,⟨Z1009,(R (zp true [11,14,55] [] 0 0 (by decide)) u56 56),Z1009,Z1009⟩,⟨Z1862,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2666,(zp false [3,9,51] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 63 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1164,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R u8 Z2067 8),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2867,Z2867⟩⟩,⟨⟨Z512,(zp true [19,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1439 u26 26),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp true [28,35,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z774,(zp true [28,35] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1614,(zp true [14,41,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u56 56),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3439,(zp false [18,23,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 42 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z307 8),(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1245,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1245,Z1245⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2893,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1498,(zp true [14,19,59] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,55] [32] 0 1 (by decide)) u56 56),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u64 Z1640 64),(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,23] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3493,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u86 Z1127 86),(zp true [11,26,47] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1965,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1965,Z1965⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1361,Z1361⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2996 u90 90),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u126 Z1549 126),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.2.1.2.2.2.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z957,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u102 102),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,31,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3557,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z997,(zp true [59,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2648,(zp false [39,54] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z189 u72 72),(m.conC 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1151,(zp true [11,47,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2047,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),Z2047,Z2047⟩,⟨Z2816,(zp false [5,6,29] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z466,(zp true [14,59] [16] 1 0 (by decide)),Z466,Z466⟩,⟨Z1419,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk43.2.1.2.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1589,(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),Z1589,Z1589⟩,⟨(R Z2484 u128 128),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3375,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1021,(zp true [11,19,35] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1870,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1870,Z1870⟩,⟨Z2671,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2671,Z2671⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1168,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1168,Z1168⟩,⟨Z2092,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z2092,Z2092⟩,⟨Z2873,(zp false [5,20,29] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,55] [32] 0 1 (by decide)) u56 56),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1470,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1470,Z1470⟩,⟨Z2294,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z2294,Z2294⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z810,(zp true [28,47] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1621,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z1621,Z1621⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3455,(zp false [18,24,51] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z320,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨(R Z1275 u26 26),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2177,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2177,Z2177⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1513,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1513,Z1513⟩,⟨bk109.2.1.1.2.1,(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z883,(zp true [35,38] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1654,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1654,Z1654⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3500,(zp false [20,24,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,(zb 51 4 (by decide)),Z139,Z139⟩,⟨(R u86 Z1133 86),(zp true [11,28,59] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2017,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z2017,Z2017⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),(zp false [3,29,30] [] 0 0 (by decide)),(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1384,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1384,Z1384⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1573,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1573,Z1573⟩,⟨bk109.2.2.1.1.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [17,18,29] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z970,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z970,Z970⟩,⟨Z1744,(zp true [19,35,47] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3585,(zp false [23,29,30] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 34 5 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z1001,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1833,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1833,Z1833⟩,⟨(R Z2653 u56 56),(zp false [3,5,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(m.conC 7 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1155,(zp true [11,59,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2051,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),Z2051,Z2051⟩,⟨Z2827,(zp false [5,9,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R Z485 u26 26),(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1423,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk43.2.1.1.2.2.1,(zp true [26,47,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z753,(zp true [26,47] [32] 0 1 (by decide)),Z753,Z753⟩,⟨Z1599,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1599,Z1599⟩,⟨bk49.1.1.1.2.1,(R (zp true [38,41,55] [] 0 0 (by decide)) u56 56),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3395,(zp false [17,29,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1028,(R (zp true [11,19,55] [] 0 0 (by decide)) u56 56),Z1028,Z1028⟩,⟨Z1876,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),Z1876,Z1876⟩,⟨Z2675,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z251 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1206,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨(R Z2100 u72 72),(R (R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1475,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1475,Z1475⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(zp true [28,62] [16] 1 0 (by decide)),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1625,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3462,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u86 Z1076 86),(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R Z1939 u102 102),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1292,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1292,Z1292⟩,⟨Z2203,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90),Z2203,Z2203⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [6,17,29] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z609,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),Z609,Z609⟩,⟨Z1517,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u102 102),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3237,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(zp true [35,59] [16] 0 0 (by decide)),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [19,28,31] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3519,(zp false [20,29,30] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zb 53 2 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u86 Z1137 86),(zp true [11,35,47] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2022,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87),Z2022,Z2022⟩,⟨(R u86 Z2773 86),(zp false [3,29,53] [] 0 0 (by decide)),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1399,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1577,(zp true [14,26,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3320,(zp false [17,20,29] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1755,Z1755⟩,⟨bk49.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3599,(zp false [23,29,53] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z990,(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),Z990,Z990⟩,⟨(R Z1779 u102 102),(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z165,(m.conC 3 (by decide)),Z165,Z165⟩,⟨(R u86 Z1143 86),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2032,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2032,Z2032⟩,⟨Z2804,(zp false [3,33,51] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1407 u92 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,31,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1582,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [35,41,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3327,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1006,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1006,Z1006⟩,⟨Z1856,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨Z2663,(zp false [3,6,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1161,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1161,Z1161⟩,⟨Z2060,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),Z2060,Z2060⟩,⟨(R Z2837 u87 87),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [19,26] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1434 u26 26),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.2.1.1,(zp true [28,31,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3105,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z767,(zp true [26,62] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1608,(zp true [14,38,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [41,55,59] [] 0 0 (by decide)) u56 56),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3433,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1038,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1038,Z1038⟩,⟨Z1882,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨Z2680,(zp false [3,18,29] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z300,(zp true [11,41] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u86 Z1238 86),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2890 u128 128),(zp false [5,29,53] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z565,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z565,Z565⟩,⟨Z1490,(zp true [14,19,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u126 Z3202 126),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u64 Z1634 64),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.1,(zp false [5,53] [40] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3488,(zp false [18,29,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u86 Z1124 86),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1959,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u102 102),Z1959,Z1959⟩,⟨Z2731,(zp false [3,24,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1305 u90 90),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z2984 126),(zp false [6,20,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [25,31] [32] 0 0 (by decide)) u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨Z2329,(R (zp true [31,41,55] [] 0 0 (by decide)) u56 56),Z2329,Z2329⟩,⟨(R Z3260 u128 128),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z941,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z941,Z941⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3546,(zp false [20,29,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z994,(R (zp true [55,59] [32] 0 1 (by decide)) u56 56),Z994,Z994⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,47,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z181,(zb 57 1 (by decide)),Z181,Z181⟩,⟨(R u86 Z1147 86),(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2043,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),Z2043,Z2043⟩,⟨(R Z2811 u56 56),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z455,(zp true [14,47] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R Z1411 u92 92),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3063 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),Z724,Z724⟩,⟨Z1586,(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),Z1586,Z1586⟩,⟨Z2476,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u102 102),Z2476,Z2476⟩,⟨Z3357,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1016,(zp true [11,14,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1863,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨Z2667,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2667,Z2667⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [31] [16,32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1165,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1165,Z1165⟩,⟨Z2080,(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2080,Z2080⟩,⟨Z2869,(zp false [5,17,29] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1466,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z775,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z775,Z775⟩,⟨Z1617,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3451,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1042,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87),Z1042,Z1042⟩,⟨Z1887,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zp true [11,59] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2155,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2155,Z2155⟩,⟨bk49.2.2.2.1.1,(zp false [6,9,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1503,Z1503⟩,⟨bk109.1.2.2.2.1,(zp true [28,59,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1643 64),(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3495,(zp false [20,24,29] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u86 Z1128 86),(zp true [11,28,35] [] 0 0 (by decide)),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1967,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87),Z1967,Z1967⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u8 Z365 8),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1362,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u56 56) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(zp false [6,24,29] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90) u102 102),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨bk45.2.1.2.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3271 64),(zp false [17,18,23] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z958,(R (zp true [37,59] [16] 0 0 (by decide)) u102 102),Z958,Z958⟩,⟨Z1731,(zp true [19,31,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3572,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 3 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z998,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z998,Z998⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2650 u56 56),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),(m.conC 8 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1152,(zp true [11,47,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2048,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),Z2048,Z2048⟩,⟨Z2818,(zp false [5,6,39] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z472,(zp true [14,59] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1420,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3080,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1590,(zp true [14,35,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2485 u128 128),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3392,(zp false [17,29,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1022,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1022,Z1022⟩,⟨Z1873,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨Z2672,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2672,Z2672⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1172,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2876,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,59] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1471,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u102 102),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z813,(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),Z813,Z813⟩,⟨(R Z1622 u87 87),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3456,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,(m.conC 4 (by decide)),Z87,Z87⟩,⟨(R Z1064 u22 22),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk45.1.2.1.1.1,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2178,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z2178,Z2178⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z592,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z592,Z592⟩,⟨Z1514,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3211,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1659,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),Z1659,Z1659⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3501,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,(zb 51 5 (by decide)),Z141,Z141⟩,⟨(R u86 Z1134 86),(R (zp true [11,31,55] [] 0 0 (by decide)) u56 56),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2018,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87),Z2018,Z2018⟩,⟨(R u126 Z2762 126),(zp false [3,29,33] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1385,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.2.1.1.1.1,(zp true [26,28,35] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1574,(zp true [14,26,28] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp true [31,59,62] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [17,18,39] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z971,(zp true [38,41] [16] 1 0 (by decide)),Z971,Z971⟩,⟨Z1748,(R (zp true [19,35,55] [] 0 0 (by decide)) u56 56),Z1748,Z1748⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3589,(zp false [23,29,33] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 0 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1002,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z1002,Z1002⟩,⟨Z1837,(R (R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1837,Z1837⟩,⟨(R Z2654 u56 56),(zp false [3,5,33] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z194,(zb 62 0 (by decide)),Z194,Z194⟩,⟨Z1157,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R u8 Z2053 8),(R (R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2830,(zp false [5,9,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z500,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),Z500,Z500⟩,⟨Z1430,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78),Z1430,Z1430⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [9,23,29] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z755,(R (zp true [26,55] [16] 1 0 (by decide)) u56 56),Z755,Z755⟩,⟨Z1601,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1601,Z1601⟩,⟨bk49.1.1.1.2.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3399,(zp false [17,29,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1031,(zp true [11,19,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1877,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨Z2676,(zp false [3,17,29] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z258 8),(zp true [11,28] [32] 0 1 (by decide)),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1207 8),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2885,(zp false [5,29,30] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1477,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78),Z1477,Z1477⟩,⟨bk45.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z826 u78 78),(zp true [28,62] [32] 0 1 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1626,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1626,Z1626⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3463,(zp false [18,29,30] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u86 Z1077 86),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1947,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87),Z1947,Z1947⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1293,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1293,Z1293⟩,⟨Z2204,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),Z2204,Z2204⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1518,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1518,Z1518⟩,⟨bk109.1.2.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3250,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u86 Z921 86),(zp true [35,59] [32] 0 0 (by decide)),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.1.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3521,(zp false [20,29,33] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 53 3 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u86 Z1138 86),(zp true [11,35,59] [] 0 0 (by decide)),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2025,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2025,Z2025⟩,⟨(R u126 (R u86 Z2775 86) 126),(zp false [3,29,54] [] 0 0 (by decide)),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z406,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),Z406,Z406⟩,⟨Z1400,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk107.1.2.2.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [25,55] [16] 0 0 (by decide)) u26 26) u56 56) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1578,(zp true [14,28,35] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3321,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z985 u87 87),(zp true [41,59] [16] 1 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1756,Z1756⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3601,(zp false [23,29,54] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 31 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z991,(zp true [47,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R Z1780 u102 102),(zp true [19,41,59] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z175,(zb 54 5 (by decide)),Z175,Z175⟩,⟨(R u86 Z1144 86),(zp true [11,38,41] [] 0 0 (by decide)),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2035,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),Z2035,Z2035⟩,⟨Z2807,(zp false [3,39,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1408 u92 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),(zp true [26,35,38] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1583,(zp true [14,28,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [35,41,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3328,(zp false [17,24,29] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1007,(zp true [11,14,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1858,(R (R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u56 56) u87 87) u90 90),Z1858,Z1858⟩,⟨Z2664,(zp false [3,9,30] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 63 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1162,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R u8 Z2062 8),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2838 u87 87),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [19,28] [16] 1 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1435 u26 26),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z772,(zp true [28,31] [16] 1 0 (by decide)),Z772,Z772⟩,⟨Z1610,(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),Z1610,Z1610⟩,⟨bk49.1.2.1.1.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3434,(zp false [18,23,29] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨Z2681,(zp false [3,18,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z304 8),(zp true [11,41] [32] 0 1 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u86 Z1240 86),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2891 u128 128),(zp false [5,29,54] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z579,(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),Z579,Z579⟩,⟨Z1493,(zp true [14,19,41] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 Z2312 45),(zp true [28,47,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3203 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1636,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(zp false [18,29,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u86 Z1125 86),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1961,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1961,Z1961⟩,⟨Z2734,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z359 8),(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1306,(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u26 26) u56 56) u78 78) u90 90),Z1306,Z1306⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2986,(zp false [6,23,29] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z618,(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),Z618,Z618⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨bk45.2.2.1.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z954,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z954,Z954⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3547,(zp false [20,30,51] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z995,(R (zp true [55,62] [16] 1 0 (by decide)) u56 56),Z995,Z995⟩,⟨bk43.1.1.2.2.2.1,(zp true [19,47,62] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2626,(zp false [29,53] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z187,(zb 57 2 (by decide)),Z187,Z187⟩,⟨Z1149,(zp true [11,41,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2044,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z2044,Z2044⟩,⟨(R Z2812 u56 56),(zp false [5,6,9] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z459,(zp true [14,47] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1412,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3065 64),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1587,(zp true [14,31,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2479,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z2479,Z2479⟩,⟨Z3361,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3361,Z3361⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1018,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1018,Z1018⟩,⟨Z1866,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z1866,Z1866⟩,⟨Z2669,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [59] [16,32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1166,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1166,Z1166⟩,⟨Z2081,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),Z2081,Z2081⟩,⟨Z2870,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2870,Z2870⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1467,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z776,(zp true [28,41] [16] 1 0 (by decide)),Z776,Z776⟩,⟨(R Z1619 u87 87),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u56 56),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3452,(zp false [18,24,29] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1057,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨Z1888,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zp true [11,59] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1254,Z1254⟩,⟨Z2175,(R (R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90) u102 102),Z2175,Z2175⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z589,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87),Z589,Z589⟩,⟨Z1506,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk109.2.1.1.1.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1646 u16 16),(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.1.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3496,(zp false [20,24,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u86 Z1131 86),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1969,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1969,Z1969⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z366 8),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1365,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u56 56) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,24,30] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨bk45.2.1.2.1.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R u64 Z3274 64),(zp false [17,18,24] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z959,(R (zp true [37,59] [32] 0 0 (by decide)) u102 102),Z959,Z959⟩,⟨Z1742,(zp true [19,31,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3575,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 4 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z999,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z999,Z999⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u87 87) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2651 u56 56),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z191,(m.conC 0 (by decide)),Z191,Z191⟩,⟨Z1153,(R (zp true [11,55,59] [] 0 0 (by decide)) u56 56),Z1153,Z1153⟩,⟨Z2049,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z2049,Z2049⟩,⟨Z2819,(zp false [5,6,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z477,(zp true [14,62] [16] 1 0 (by decide)),Z477,Z477⟩,⟨Z1421,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1421,Z1421⟩,⟨bk43.2.1.2.2.1.2,(zp true [26,41,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3092,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z750,(zp true [26,41] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1591,(zp true [14,35,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2486 u128 128),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3393,(zp false [17,29,33] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 3 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1025,(zp true [11,19,38] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1874,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1874,Z1874⟩,⟨Z2673,(zp false [3,17,18] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z247,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),Z247,Z247⟩,⟨Z1173,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2878,(zp false [5,23,29] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u87 87) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1472,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78),Z1472,Z1472⟩,⟨bk45.1.2.2.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z822,(zp true [28,59] [16] 1 0 (by decide)),Z822,Z822⟩,⟨(R Z1623 u87 87),(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.1.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3458,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,(zb 47 0 (by decide)),Z88,Z88⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u87 87) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1278 u26 26),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z2201,Z2201⟩,⟨Z2942,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z596,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z596,Z596⟩,⟨Z1515,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1515,Z1515⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3213 64),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1665,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1665,Z1665⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3506,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zb 53 0 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u86 Z1135 86),(zp true [11,31,59] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2020,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2020,Z2020⟩,⟨(R u126 (R u86 Z2769 86) 126),(zp false [3,29,39] [] 0 0 (by decide)),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1397,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,28,38] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,29,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1575,(zp true [14,26,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3317,(zp false [17,18,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z982,(zp true [38,59] [16] 1 0 (by decide)),Z982,Z982⟩,⟨Z1749,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1749,Z1749⟩,⟨bk49.2.1.1.1.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3591,(zp false [23,29,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 1 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1003,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1849,(R (R (R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u87 87) u90 90) u102 102),Z1849,Z1849⟩,⟨Z2659,(zp false [3,5,39] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 6 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1158,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1158,Z1158⟩,⟨Z2054,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z2054,Z2054⟩,⟨Z2834,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1431,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.2,(zp true [28,31,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3102 u92 92),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z756,(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),Z756,Z756⟩,⟨Z1602,(zp true [14,38,41] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.1.1.2.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3403,(zp false [17,29,54] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1034,(zp true [11,19,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1879,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨Z2677,(zp false [3,17,51] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z262 8),(zp true [11,31] [32] 0 1 (by decide)),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1209 8),(R (R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u87 87) u90 90),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2887 u128 128),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1487,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78),Z1487,Z1487⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp true [31,35] [32] 0 1 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u64 Z1629 64),(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3464,(zp false [18,29,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1949,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1949,Z1949⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1301 u90 90),(R (R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2206,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z2206,Z2206⟩,⟨(R u126 Z2973 126),(zp false [6,18,29] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1519,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1519,Z1519⟩,⟨bk109.1.2.1.1.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3252,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u86 Z922 86),(zp true [35,59] [32] 0 1 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [19,28,55] [] 0 0 (by decide)) u56 56),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3525,(zp false [20,29,39] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 53 5 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1139 86),(zp true [11,35,62] [] 0 0 (by decide)),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2026,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z2026,Z2026⟩,⟨(R u126 (R u86 Z2778 86) 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1401,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1401,Z1401⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z677,(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u56 56) u90 90),Z677,Z677⟩,⟨Z1579,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [35,38,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3322,(zp false [17,23,29] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z986,(zp true [41,59] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1771,(zp true [19,38,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3602,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 2 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z992,(zp true [47,62] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1781,(zp true [19,41,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z176,(m.conC 9 (by decide)),Z176,Z176⟩,⟨(R u86 Z1145 86),(zp true [11,38,62] [] 0 0 (by decide)),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2038,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),Z2038,Z2038⟩,⟨(R Z2809 u56 56),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1409 u92 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,(zp true [26,35,41] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3047,(zp false [6,39,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [25,62] [16] 0 0 (by decide)) u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1584,(zp true [14,28,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2435,(zp true [35,47,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3339,(zp false [17,24,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1008,(zp true [11,14,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1859,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2665,(zp false [3,9,39] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 63 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1163,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨(R u8 Z2064 8),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2839 u87 87),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [19,31] [32] 0 1 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1437 u26 26),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.2.1.2.2.2.2,(zp true [28,35,41] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z773,(zp true [28,31] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1611,(zp true [14,41,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u49 Z2505 49),(zp true [41,59,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,(zp false [18,23,39] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 42 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1040 u92 92),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1885,Z1885⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z306 8),(zp true [11,47] [32] 0 1 (by decide)),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u86 Z1242 86),(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2892 u128 128),(zp false [5,33,39] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),Z1495,Z1495⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u56 56),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,55] [16] 1 0 (by decide)) u56 56),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u64 Z1638 64),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(zp false [6,20] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3491,(zp false [20,23,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u86 Z1126 86),(zp true [11,26,28] [] 0 0 (by decide)),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1962,Z1962⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1360,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z2989 126),(zp false [6,23,30] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u86 Z1547 86),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨bk45.2.2.1.1.1,(zp true [31,41,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z956,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z956,Z956⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3553,(zp false [23,24,29] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z996,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z996,Z996⟩,⟨Z1807,(R (zp true [19,55,59] [] 0 0 (by decide)) u56 56),Z1807,Z1807⟩,⟨Z2628,(zp false [29,54] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),(zb 57 3 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1150,(zp true [11,41,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2046,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z2046,Z2046⟩,⟨Z2815,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2815,Z2815⟩⟩,⟨⟨Z463,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),Z463,Z463⟩,⟨Z1418,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78),Z1418,Z1418⟩,⟨bk43.2.1.2.1.1,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3067,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),(zp true [26,31] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(zp true [14,35,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2482 u128 128),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3372,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1019,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1019,Z1019⟩,⟨Z1869,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1869,Z1869⟩,⟨Z2670,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1167,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2083,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),Z2083,Z2083⟩,⟨Z2872,(zp false [5,18,29] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [19,55] [16] 1 0 (by decide)) u56 56),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1468,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78),Z1468,Z1468⟩,⟨bk107.2.2.1.1.1,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z809,(zp true [28,41] [32] 0 1 (by decide)),Z809,Z809⟩,⟨(R Z1620 u87 87),(R (zp true [14,55,59] [] 0 0 (by decide)) u56 56),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5] [40] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3454,(zp false [18,24,30] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1062,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1062,Z1062⟩,⟨Z1889,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87),Z1889,Z1889⟩,⟨bk49.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z310 8),(zp true [11,62] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1270,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u87 87),Z1270,Z1270⟩,⟨Z2176,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2176,Z2176⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨bk109.1.2.2.1.2,(zp true [31,35,41] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u126 Z3209 126),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1653,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1653,Z1653⟩,⟨bk49.1.2.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3498,(zp false [20,24,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u86 Z1132 86),(zp true [11,28,38] [] 0 0 (by decide)),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1996,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨(R (R Z2759 u22 22) u62 62),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z369 8),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1572,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1572,Z1572⟩,⟨bk45.2.1.2.1.1,(R (zp true [31,55,59] [] 0 0 (by decide)) u56 56),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z960,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z960,Z960⟩,⟨Z1743,(zp true [19,35,41] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨Z2575,(zp false [20,30] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3582,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 5 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z1000,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u87 87) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2652,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R Z192 u72 72),(m.conC 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1154,(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),Z1154,Z1154⟩,⟨Z2050,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),Z2050,Z2050⟩,⟨Z2821,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z480 u26 26),(zp true [14,62] [32] 0 1 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1422,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3099 u128 128),(zp false [9,18,29] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z752,(zp true [26,41] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1592,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u102 102),Z1592,Z1592⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3394,(zp false [17,29,39] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1027,(zp true [11,19,41] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1875,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨Z2674,(zp false [3,17,23] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z249 8),(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1201,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78),Z1201,Z1201⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2879,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u87 87) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1473,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1473,Z1473⟩,⟨bk45.2.1.1.1.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(zp true [28,59] [32] 0 1 (by decide)),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1624 u87 87),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3460,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1067 u22 22),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk109.1.2.1.1.1,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.2.1.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (zp true [13,25] [32] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1279 u26 26),(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),Z2202,Z2202⟩,⟨Z2946,(zp false [6,17,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z602,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z602,Z602⟩,⟨Z1516,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87),Z1516,Z1516⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3517,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 53 1 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u86 Z1136 86),(zp true [11,35,41] [] 0 0 (by decide)),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2021,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨(R u126 Z2771 126),(zp false [3,29,51] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1398,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [25,47] [32] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1576,(zp true [14,26,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u102 102),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3318,(zp false [17,20,24] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z983 u87 87),(zp true [41,47] [32] 0 1 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u102 102),Z1754,Z1754⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3598,(zp false [23,29,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 2 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1004,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78),Z1004,Z1004⟩,⟨Z1850,(R (R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1850,Z1850⟩,⟨Z2661,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2661,Z2661⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1159,(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1159,Z1159⟩,⟨(R u8 Z2056 8),(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2835 u87 87),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [19,25] [32] 0 0 (by decide)) u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u56 56),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z758,(zp true [26,59] [16] 1 0 (by decide)),Z758,Z758⟩,⟨Z1604,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),Z1604,Z1604⟩,⟨bk49.1.1.2.1.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3417,(zp false [18,20,24] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 41 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1036 u92 92),(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1880,Z1880⟩,⟨Z2678,(zp false [3,18,23] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R Z272 u22 22),(zp true [11,35] [32] 0 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u8 Z1218 8),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2888 u128 128),(zp false [5,29,39] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1488,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk45.1.2.1.2.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1630,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,29] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3465,(zp false [18,29,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u86 Z1122 86),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1955,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk43.1.2.2.2.2.1,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u56 56) u90 90),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u126 Z2978 126),(zp false [6,18,30] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [25,31] [16] 0 0 (by decide)) u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1522,Z1522⟩,⟨bk109.2.1.2.1.1,(zp true [31,38,41] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3255,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z933 u90 90),(zp true [35,62] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1678,(zp true [19,28,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3540,(zp false [20,29,51] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 54 0 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1140 86),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u102 102),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2028,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87),Z2028,Z2028⟩,⟨Z2787,(zp false [3,30,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1403,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z688,(R (R (R (zp true [25,55] [32] 0 0 (by decide)) u26 26) u56 56) u90 90),Z688,Z688⟩,⟨Z1580,(zp true [14,28,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3324,(zp false [17,23,39] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z988 u87 87),(zp true [41,62] [32] 0 1 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3604,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3604,Z3604⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
