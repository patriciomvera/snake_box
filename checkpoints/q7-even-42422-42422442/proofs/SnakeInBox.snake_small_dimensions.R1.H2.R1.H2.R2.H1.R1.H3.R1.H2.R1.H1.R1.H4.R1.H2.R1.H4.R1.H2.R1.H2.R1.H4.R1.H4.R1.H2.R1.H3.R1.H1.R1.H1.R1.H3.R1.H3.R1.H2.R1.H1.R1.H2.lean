import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s41233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 134156257230956) (lf 57349)) (node (lf 15637749925) (lf 92369580261406) (lf 15637749925) (lf 15637749925)) (node (lf 8634004080183119200394) (lf 1062965522885083192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 801722102901522452) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111943) (lf 878307490117713936) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174620817) (lf 116561923440716) (lf 16174620817) (lf 16174620817)) (node (lf 1744981) (lf 828750301493657608) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 1062950677867495480) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 123158390030432) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780456) (lf 7527172396562072010796) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1007699) (lf 6936642381429482881036) (lf 1007699) (lf 1007699)) (node (lf 13872496543862660726840) (lf 1098968476817162276) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86441664369572064459407374) (lf 8265042144118633463824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194305118368) (lf 1004407179904008204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 801728704132038670) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 9002857882564526833714) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 109962437656616) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 14161576004) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1098959680724140052) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 1491107) (lf 11476770955) (lf 11476770955)) (node (lf 4094058533) (lf 139652204838996) (lf 4094058533) (lf 4094058533)) (node (lf 9003002017000365523092) (lf 8707610875103090622472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 127554087092304) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 1135023667417153620) (lf 10805715085) (lf 10805715085)) (node (lf 12013887643) (lf 1117015865104990304) (lf 12013887643) (lf 12013887643)) (node (lf 2056395) (lf 6936714439023520940044) (lf 2056395) (lf 2056395)) (node (lf 8523833451) (lf 8560136018197622521894) (lf 8523833451) (lf 8523833451))) (node (node (lf 123158188531870) (lf 10603446296) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 1044951121959649300) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 93468018163726) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 12348686392) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 131952938975276) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 6051162634893771505672) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 1071946882005975076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 15033172003) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015777091763) (lf 9150341752166807830558) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 8781478916191355863048) (lf 1728711) (lf 1728711)) (node (lf 139104933028083) (lf 8781397866791225835556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558232961156) (lf 92368640737296) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472877) (lf 8855446067257749012544) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 97865930522636) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 130853024677926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412490009117514285188) (lf 927828389891653656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1728672) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 9530114062) (lf 16577847527) (lf 16577847527)) (node (lf 3309863) (lf 9003074060844199149628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 4228210703) (lf 113262583201856) (lf 4228210703) (lf 4228210703)) (node (lf 53331750395977) (lf 7231763262812585050120) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 93469226434602) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5301739535) (lf 17046986878) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 9372062969021915398174) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 127552476479496) (lf 8120967257) (lf 8120967257)) (node (lf 8523800679) (lf 8707691955289546227748) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 7379409277394614468624) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551833759) (lf 9298113889528636407886) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095064) (lf 1044912086343876620) (lf 123709958095064) (lf 123709958095064)) (node (lf 14093884496544902398014) (lf 1062942977796210730) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833174537) (lf 1116998268757737496) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 1062965521677123622) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 1062937482922655764) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178821) (lf 129755526299716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 109961766567966) (lf 12416524425) (lf 12416524425)) (node (lf 51132727140365) (lf 950367286131720252) (lf 51132727140365) (lf 51132727140365)) (node (lf 8855486620552901755048) (lf 7231952420594004721684) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131952939434128) (lf 138552156323916) (lf 131952939434128) (lf 131952939434128)) (node (lf 102762974726248130400632852) (lf 1071944681372106760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 882808891795603516) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 1144021520621748288) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261800) (lf 8855446056262632734764) (lf 136352328261800) (lf 136352328261800)) (node (lf 1007643) (lf 765699906978791436) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 127554355527716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014031999119) (lf 7600977371862391160848) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 1071979316256817164) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1071944681774759950) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 129754318340146) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 123156577386536) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472097464460) (lf 1728592) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 129752305074196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 13423108168) (lf 13624270987) (lf 13624270987)) (node (lf 7852154917) (lf 139653010145376) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 7231889363602151653384) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 1062977066146562152) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 1117024662070427760) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065187482) (lf 8265042170506912530496) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8707745999584586399782) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 12885426200) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 14966489108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 101164599672846) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 12886392896) (lf 15906218149) (lf 15906218149)) (node (lf 1071978770998018190) (lf 6936606350433440595976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091597) (lf 801732003874881574) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787525) (lf 16107044899) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015777091751) (lf 1144014371514466334) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 8707709954294892953608) (lf 2023647) (lf 2023647)) (node (lf 139104933028053) (lf 765702101975515172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080579607) (lf 109960827043856) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 8265060189303468556360) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 101164465455116) (lf 1040479) (lf 1040479)) (node (lf 139104664527069) (lf 8707691958588081111082) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10847144904496058220550) (lf 1008898681950502936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 1004403882979688484) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9003074035555431710734) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 882809985938522174) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449403407) (lf 136352327729216) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395921) (lf 8781289765007005958152) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 11409817642) (lf 8523751535) (lf 8523751535))) (node (node (lf 113809185431691) (lf 107214598815774) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825541145) (lf 1144014372185554984) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 130851011411976) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 846766895268331556) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595979) (lf 819747500822167568) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702584) (lf 950340894362599432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958062240) (lf 8707908114877520871436) (lf 123709958062240) (lf 123709958062240)) (node (lf 1148555360443678942) (lf 8781695107665167712298) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728185999397) (lf 1117002666804314136) (lf 57728185999397) (lf 57728185999397)) (node (lf 972888033719779464) (lf 1062965521945559082) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 6272631656766815633428) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 1071984262045827152) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 123155906297886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 1062965523153518652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294115631238) (lf 1597464) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12282388627) (lf 131955220676686) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 6936714436824497684488) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 1098981673909780540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250834952) (lf 1135017070347386952) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12685041835) (lf 1008911881861857344) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 882793497290637324) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933528) (lf 134151425392676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843072142) (lf 8265069165716397735952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 1004392886386851854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 8781388847497343172622) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 9002857885863061717048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 1099008065611399276) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 765702107344224292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 13690830915) (lf 1155085) (lf 1155085)) (node (lf 7852236857) (lf 138555109113976) (lf 7852236857) (lf 7852236857)) (node (lf 581655) (lf 8781415865796572561416) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 1071986464424575084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1144050657881211000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9150503900445091135552) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 91268860657676) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1098969576328790054) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 14227767320) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 122607895838776) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 855761999895183374) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1044938474622943292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 14228570196) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 8559919828922833928200) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590573) (lf 1062940782262845478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 16643981347) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322675) (lf 8855337962174994251806) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 104462731952136) (lf 2023575) (lf 2023575)) (node (lf 1135043461982863588) (lf 6789203550022498926628) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282224791) (lf 123154966773776) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 8855446071655795523656) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 8707709956493916209164) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703836) (lf 8707709972986590625834) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035927981128999074) (lf 1116987273641295896) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877828) (lf 122606553006116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 747685509006147604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 12751339582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953428137) (lf 113263120072776) (lf 12953428137) (lf 12953428137)) (node (lf 62127843385361) (lf 6936642379230459625480) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090831) (lf 1044932980823097394) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 954870333990141982) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023593) (lf 7527172394363048755240) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 6272532573176966791180) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 103365099356196) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269907) (lf 9371702673355143708688) (lf 1269907) (lf 1269907)) (node (lf 12953575613) (lf 14161084424) (lf 12953575613) (lf 12953575613)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 129753781469226) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766245) (lf 1144026463994478616) (lf 11342766245) (lf 11342766245)) (node (lf 1044953874296242312) (lf 950367285460631602) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803301) (lf 738671708118220820) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457353) (lf 15838576720) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 139648580960286) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 14161510460) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 104463537258516) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 11275624488) (lf 2885787659) (lf 2885787659)) (node (lf 4094107699) (lf 123159530176596) (lf 4094107699) (lf 4094107699)) (node (lf 9003002018649834406084) (lf 8781388844198808289288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138960) (lf 1044942876427747396) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520417992841) (lf 1117004870861127756) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845873323) (lf 1135017069474971720) (lf 16845873323) (lf 16845873323)) (node (lf 1826971) (lf 1071944681640542220) (lf 1826971) (lf 1826971)) (node (lf 1121531562716496056) (lf 828753596270444582) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123708011454623) (lf 9150539902853831098384) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 950349691261059092) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 765690007347609614) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 1044936275599687736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 112161729380396) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 15973736558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 855774099891798052) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 14227767331) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4093943829) (lf 7379454321087469649950) (lf 4093943829) (lf 4093943829)) (node (lf 1827033) (lf 6936804508817045258248) (lf 1827033) (lf 1827033)) (node (lf 8389599349) (lf 16375873652) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704425477) (lf 954842291477086224) (lf 5704425477) (lf 5704425477)) (node (lf 8389107757) (lf 8855365002464456196160) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 8560054939110678544396) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 127554489745446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3020234789) (lf 16912449560) (lf 3020234789) (lf 3020234789)) (node (lf 13490512007) (lf 14966587472) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 107761669537806) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 8707908141265799938108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 16912924796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 720654014831771656) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167084) (lf 801734202898137130) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651925142) (lf 9298113863140357341214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1044909887320621064) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982748884) (lf 9002812838871671652388) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428896601853558792) (lf 139647641436176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117023) (lf 9150539935839179931724) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 104463000387596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 882798990822244394) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 123157516910616) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 14161313828) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 846764700808478740) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473729) (lf 1098986069003206724) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 10939924496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174817453) (lf 136352864600136) (lf 16174817453) (lf 16174817453)) (node (lf 1745107) (lf 81372987424776) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 855785095008075832) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 1144021518340046878) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136902151184567) (lf 9150593959243499175976) (lf 136902151184567) (lf 136902151184567)) (node (lf 778333) (lf 8781289767206029213708) (lf 778333) (lf 778333)) (node (lf 13872496543863466164312) (lf 8707745998485074772004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 8855301925681393827856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559225) (lf 950350790235832332) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 666610815545278478) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9002839868166017318962) (lf 3350935) (lf 3350935))) (node (node (lf 15637749927) (lf 1135023662652096536) (lf 15637749927) (lf 15637749927)) (node (lf 15772262603) (lf 950362887816708152) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 6936741465019331723284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457357) (lf 130857453863016) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 134156391448686) (lf 90117)) (node (lf 101716168319113) (lf 94568603549726) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1098994319904112696) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 9002812830075578630164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110510650499205) (lf 900827137522073616) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174817425) (lf 123158993305676) (lf 16174817425) (lf 16174817425)) (node (lf 64327135043605) (lf 846764700003172360) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374734) (lf 1071957877122252856) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9346855575561) (lf 138551552819324) (lf 9346855575561) (lf 9346855575561)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 679963) (lf 81373255860236) (lf 679963) (lf 679963)) (node (lf 13872496542763149099064) (lf 11006509092) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357615247) (lf 8855337954478412857360) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 950367282910494732) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 846764700405825550) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 103366038880306) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 112161460944936) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 14966882372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 9932767252) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 1597622) (lf 13624254603) (lf 13624254603)) (node (lf 4094058517) (lf 131956428636256) (lf 4094058517) (lf 4094058517)) (node (lf 778329) (lf 8781397851398063046664) (lf 778329) (lf 778329)) (node (lf 16175177961) (lf 129753110380624) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 1144030866671910996) (lf 10805715081) (lf 10805715081)) (node (lf 16845791403) (lf 1144037462869262432) (lf 16845791403) (lf 16845791403)) (node (lf 1663131) (lf 738667310071709708) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 8781496947082539794470) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079184) (lf 11274616856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 1062965520469164052) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 801718804366639118) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 127555697705016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 136350985551916) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770998051014) (lf 6124949611188743929864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 130307900154029) (lf 1098968479770247204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787531) (lf 15033720928) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 9297915704756752678942) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 101164197019656) (lf 2023635) (lf 2023635)) (node (lf 136905641320661) (lf 91270471270436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 94567664025616) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 9298167925027583557696) (lf 138551351550124) (lf 138551351550124)) (node (lf 1135030266232471756) (lf 6936804511016068513804) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088509751603462204) (lf 134151559610406) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1026913085091496068) (lf 100066832744472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 1826976) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8707908115977032499214) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 129754989428796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 7449600043) (lf 116561118134336) (lf 7449600043) (lf 7449600043)) (node (lf 62127843418185) (lf 639585919246123016) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1044928582776586282) (lf 1957999) (lf 1957999))) (node (node (lf 5301854223) (lf 17047249022) (lf 5301854223) (lf 5301854223)) (node (lf 4362543145) (lf 864791195288076328) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 8781713103371979554824) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 8781478931584518651940) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832560971784) (lf 8855148803294062952464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1144019871287656606) (lf 8855446074954330406990) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764448) (lf 1062926485121794060) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544365527102) (lf 1071950177185169450) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999399) (lf 918844280247222296) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 1004406082405629994) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 1071944682177413140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195205) (lf 130855037943876) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 112160789856286) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162573) (lf 116011093852220) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 828743700665794580) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900799099506311300) (lf 1135014318145765392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281644176) (lf 139651667968076) (lf 131954281644176) (lf 131954281644176)) (node (lf 102762974708232082422267924) (lf 1098966279136378888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 103364831084604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 918844288233209928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12819341491) (lf 900825490804768832) (lf 12819341491) (lf 12819341491)) (node (lf 1827037) (lf 828750301762093068) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 8781713118765142343716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191075032088930599054) (lf 8265060158517142978576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 10738581518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 134152364916786) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 131952670539816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 1062977069569114216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 130851816718356) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 7852154901) (lf 136355548954736) (lf 7852154901) (lf 7852154901)) (node (lf 679959) (lf 765686708812726280) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 1071984265401319528) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 1135039060579942512) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065121946) (lf 8855337980866691924032) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6510321749) (lf 8560036924712169029644) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 107763280150566) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 13422362648) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 116009483894820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 846754800640425998) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 104466221613116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 13423263816) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 7010393326728413020168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 828753601639153702) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 16107462768) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107859607) (lf 7600923336363444011038) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 8781496930589865377800) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 8560054952304818077732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 8855355999663247949896) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 7231970430594467725324) (lf 778271) (lf 778271)) (node (lf 139104664527037) (lf 101166478721066) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005875314855) (lf 1116985074618007576) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 950362886474530852) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 129751902421006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 107764890763326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 7449600015) (lf 138551351017536) (lf 7449600015) (lf 7449600015)) (node (lf 62127843418129) (lf 78074452492296) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 828760198708920370) (lf 7584211023) (lf 7584211023))) (node (node (lf 87420906365063) (lf 878307491057238046) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639529) (lf 7379562412976084877352) (lf 8120639529) (lf 8120639529)) (node (lf 15101272277) (lf 134149546344456) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 8560136017098110894116) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 7084306408210998558736) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028284) (lf 950360685572194312) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 8781695091172493295628) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 127554758180906) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112224777) (lf 954875276826345496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 1062972119015325738) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 6567779561946705330196) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375433) (lf 1099005860212703312) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 131951999451166) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1062972120223285308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 8560136008302017871892) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294115631236) (lf 139651063988248) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16308953267) (lf 136353267253326) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 12617777212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041819) (lf 1116998272918945856) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 87970326118412) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 93469628776486) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 8855364976076177129488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 122605076611086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8560036925811680657422) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 103366441533496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 12215222316) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 15839420524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 801730904363253796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 13691805772) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825508373) (lf 139654620758136) (lf 3825508373) (lf 3825508373)) (node (lf 974871) (lf 93467615510536) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 1099008062188847212) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1144052856904466556) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 9298077853035035983936) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 6789167508031340363788) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 11140726822) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 15033171992) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 116011094507580) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 104463134605326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 1062952873400860732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 15033876576) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 8707493781512778776584) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307497500845) (lf 1071947981517602854) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046280383705464964) (lf 16644333688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642742935) (lf 9150485867354883948574) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 882780299124572168) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982863572) (lf 6936777502612443775012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159239) (lf 131951059927056) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 9298276015816687157320) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 9002857861673805905932) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703804) (lf 103365502009386) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035920284480454790) (lf 105565330604056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135164195684672269221896) (lf 1044957720103157796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454227529) (lf 765699907515662356) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375425) (lf 127556100358206) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611218065) (lf 116561655005256) (lf 11611218065) (lf 11611218065)) (node (lf 62128917192721) (lf 666607517010395144) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 1098976176351641650) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955783) (lf 1080971123556745246) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023577) (lf 7822320299542938452008) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 7010402336126691033100) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 855774094523088932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 7379562399781945344016) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 14966390792) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 130853293113386) (lf 3162371) (lf 3162371))) (node (node (lf 101716168335525) (lf 954876376337989656) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 1062965522482430002) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 8560027921910960783380) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539273) (lf 15972810832) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 15771984011) (lf 94569274638376) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629957) (lf 14966816828) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 882786896194338836) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 13087604776) (lf 2885804043) (lf 2885804043)) (node (lf 3825623077) (lf 131955623329876) (lf 3825623077) (lf 3825623077)) (node (lf 8117540287063797563540) (lf 90169080578056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921232) (lf 1062957274937262148) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9731956873) (lf 1135019269370642508) (lf 9731956873) (lf 9731956873)) (node (lf 12819259563) (lf 1135019268498227276) (lf 12819259563) (lf 12819259563)) (node (lf 1728715) (lf 10738565132) (lf 1728715) (lf 1728715)) (node (lf 1121530463204868280) (lf 8707691956389057855526) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123708011454609) (lf 9298113855443775946768) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342661) (lf 950360686377500692) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 8560054940210190172174) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 1062950674377605176) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 15906218155) (lf 113261241024556) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644899552838074382) (lf 16376291444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 90170691551268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797121270329483274) (lf 14228414548) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7852236837) (lf 7822176178857304195102) (lf 7852236837) (lf 7852236837)) (node (lf 1777863) (lf 7010591485112017682440) (lf 1777863) (lf 1777863)) (node (lf 8121131093) (lf 6936723459416915230756) (lf 8121131093) (lf 8121131093))) (node (node (lf 10000416900) (lf 1008885487810838544) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 9298086860234290741312) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 8707628891700623392780) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347516) (lf 8781713119864653971494) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 17046683672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 129756533358700) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1044913185855504398) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 8781695117560772362300) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 17047142526) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192783) (lf 6124958618387998687240) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 828755800662409258) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 9371954882630858309662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 1062924286098538504) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 97867541135396) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 6198817656675055681552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 8855446073854818779212) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 882782498147827724) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139544861982818492) (lf 8560172049193664806954) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31338833174565) (lf 136351656640536) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 14966620196) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 855771900063236116) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 13153992772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 13087408144) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16174653585) (lf 138551887888456) (lf 16174653585) (lf 16174653585)) (node (lf 1728707) (lf 738678308946083848) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 882806692772347960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764490) (lf 1144021519011135528) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136901614297257) (lf 9371954888128416448552) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 1044925280483409956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399830) (lf 9298023783451228373008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171361) (lf 950357387305697292) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990887) (lf 8707529813608332689422) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 101167015591986) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160359) (lf 1117015860944044056) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 950367285863284792) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 93468420816916) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359055) (lf 134155988795496) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 12215107614) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 14161477688) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 97866467393556) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261111941) (lf 918841536031588368) (lf 110512261111941) (lf 110512261111941)) (node (lf 105564660367504) (lf 131955086458956) (lf 105564660367504) (lf 105564660367504)) (node (lf 102762974726248130400632900) (lf 87970057682952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341966) (lf 1098979474886524984) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898509) (lf 139651064447102) (lf 44531361898509) (lf 44531361898509)) (node (lf 136351858475176) (lf 8265060173910305767468) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007691) (lf 738678309214519308) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 8707908128071660404772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521357582479) (lf 9150485859658302554128) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 116007872626700) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 87970460336142) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1098976173398556722) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 113260972589096) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 129756532932688) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846250155) (lf 127553281785876) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (node (lf 7852236851) (lf 136354475212896) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 91268592222216) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 130852622024784) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 720655664502898824) (lf 1135030264486920288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855787295240175770) (lf 7527172407557188288576) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056347) (lf 8560027917512914272268) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 103365233573926) (lf 16980599027) (lf 16980599027))) (node (node (lf 1008911880453079184) (lf 11543085080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 1098994317488193556) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7010591488410552565774) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 129754720993336) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 138550008840236) (lf 12684992677) (lf 12684992677)) (node (lf 999912930287337614) (lf 6272523563778688778248) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091621) (lf 11007164452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835723) (lf 15033172035) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957911) (lf 7379472335485979164702) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 846751502105542664) (lf 1728663) (lf 1728663)) (node (lf 139104664576213) (lf 6789167521225479897124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14228299908) (lf 12214992912) (lf 14228299908) (lf 14228299908)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 828739302619283468) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 97867943788586) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026915284114751620) (lf 864783491727163416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1004393987374891044) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8781695092272004923406) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 130854501072956) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 7449436175) (lf 123158187999296) (lf 7449436175) (lf 7449436175)) (node (lf 44535388905489) (lf 8559928836122088685576) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574827) (lf 1062942981286101034) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370651179753903570950) (lf 878296495940796446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4362543129) (lf 1008906383364194344) (lf 4362543129) (lf 4362543129)) (node (lf 8120901705) (lf 129751499767816) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 9002839860469435924516) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 9150296708473952649232) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 1071933684510752780) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884494345342271550) (lf 11409162282) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727112241161) (lf 954873077803057176) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 116009885892650) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 1098966279941685268) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227973) (lf 134153572876356) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 113260301500446) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 122608163618876) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 8560117993903508357140) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454313395251101828) (lf 1144021517400522768) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131954281611408) (lf 116562057658446) (lf 131954281611408) (lf 131954281611408)) (node (lf 134704738771141) (lf 10738532360) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946257) (lf 1044938478381236284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851340) (lf 927851487487967304) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819341483) (lf 918839889314283584) (lf 12819341483) (lf 12819341483)) (node (lf 1810643) (lf 846764700271607820) (lf 1810643) (lf 1810643)) (node (lf 136905641107641) (lf 129753378816036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 14161117196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 8560136028093227171896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 136350717116456) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 15570985064) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930661) (lf 134150351650836) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624500363) (lf 13690830883) (lf 13624500363) (lf 13624500363)) (node (lf 4094107685) (lf 138554572243056) (lf 4094107685) (lf 4094107685)) (node (lf 778263) (lf 8560054936911655288840) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 1099005863165591656) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1144046259834699888) (lf 12013707411) (lf 12013707411)) (node (lf 1126003272882405530) (lf 9298059838636526469184) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321741) (lf 8707610877302113878028) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 1044926379995037734) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 13690830872) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 122606553661476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8781496933888400261134) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 8707746011679214305340) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349229) (lf 13691699276) (lf 15906349229) (lf 15906349229)) (node (lf 44535523156041) (lf 7231754255613330292744) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 846768000148668454) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 16107044931) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 103363220307976) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 8707628904894762926116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 113259361976336) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 8265069196502723313736) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 846753701128798220) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 846770193803214890) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005875298439) (lf 954857684640038936) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 1004406082002976804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1044939574134571070) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 1360121175145234446) (lf 139650862661696) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 62128917192777) (lf 720657313366704136) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 846774597218435122) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431687) (lf 900827138461597726) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 9150449844055423057960) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 720654015100207116) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 8707709969688055742500) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 7822176171160722800656) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 950362884595482632) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 8781713122063677227050) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57728185999369) (lf 1008918473160097816) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 14161362986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 6789140490831622602772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408201) (lf 15570108496) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 136350046027806) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871749) (lf 1071979319478042684) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 9002857866071852417044) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 138552290541646) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 8560027915313891016712) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 12751994942) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88520417992845) (lf 927853686511222860) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845873331) (lf 1135012671428460608) (lf 16845873331) (lf 16845873331)) (node (lf 1827019) (lf 1044923083876270092) (lf 1827019) (lf 1827019)) (node (lf 1121531563521802424) (lf 8707664934791293583398) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 106113677910161) (lf 9150512881256066826256) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115943859833552900) (lf 1062972117136277518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 8707610878401625505806) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 104465953177656) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 105564659515436) (lf 11611234469) (lf 11611234469)) (node (lf 100948774286038799349235726) (lf 15839518828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 828752502127525924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887652990688889487364) (lf 13825761358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852204069) (lf 139654889193596) (lf 7852204069) (lf 7852204069)) (node (lf 103367511432038938879508502) (lf 8707664918298619166728) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566579) (lf 15839002732) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704425491) (lf 9663873040) (lf 5704425491) (lf 5704425491)) (node (lf 8389140541) (lf 7822347334334842257472) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 6936741460621285212172) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 16107044888) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 122608164274236) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 882783597659455502) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 1071960072789819452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 16107618416) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 8781280757807751200776) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 1098969579281874982) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7010591510958326464662) (lf 9150512888952648220702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8707745983091911983112) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498644) (lf 801730898994544676) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 819742003734659206) (lf 136349106503696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 8265069198701746569292) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 103363488743436) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 855777393057972266) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322021408760414342) (lf 109963377180696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 1062965521542905892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 801728704534691860) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 130854635290686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174653609) (lf 123158724870216) (lf 16174653609) (lf 16174653609)) (node (lf 101553901283135817486237712) (lf 8559955857719852957704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 11946688562) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 711647915559436422) (lf 1134996726899245086) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 66524279021593) (lf 8265042157312772997160) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 8559928838321111941132) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 104464611000356) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 7600923328666862616592) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 950340894631034892) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 134151828045866) (lf 3227907) (lf 3227907))) (node (node (lf 12416524455) (lf 1008922871206674456) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 14161428530) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 9002749779680795328532) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375437) (lf 16375513168) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 12215189544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 14161526846) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 107762072190996) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 3825623061) (lf 136353669906516) (lf 3825623061) (lf 3825623061)) (node (lf 9003002018649834406036) (lf 6272640657369000624136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1098986071956291652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715087) (lf 1144026468625399884) (lf 10805715087) (lf 10805715087)) (node (lf 12819194011) (lf 1135020368009855054) (lf 12819194011) (lf 12819194011)) (node (lf 2056403) (lf 6272631652368769122316) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8781478932684030279718) (lf 2056315) (lf 2056315))) (node (node (lf 105563922088080) (lf 8855446040869469945872) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 950362885400789012) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 8707628892800135020558) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 1071957873766563896) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 116559775957036) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 16376389748) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 1044925284241702948) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 14227767363) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236821) (lf 8264898036627138740254) (lf 7852236821) (lf 7852236821)) (node (lf 2023641) (lf 8560117987306438590472) (lf 2023641) (lf 2023641)) (node (lf 8389566565) (lf 747687703466000420) (lf 8389566565) (lf 8389566565))) (node (node (lf 116558232961156) (lf 1116971880478343184) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980123837) (lf 9150539929242110165056) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 8781415867995595816972) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675216444) (lf 9003074048749571244070) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 774711505958748292) (lf 756691601501437976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893165191) (lf 129757338665068) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 1062927584633421838) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 127555966140476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 2886000655) (lf 109964048269376) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412305) (lf 6272532570977943535624) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368015970476) (lf 846770199171924010) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080514063) (lf 16912449603) (lf 2080514063) (lf 2080514063)) (node (lf 9076653869361651826838) (lf 9150666011339979096094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 9127460872) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 6936804524210208047140) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988180) (lf 819742003263946768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325175) (lf 9298167931624653324364) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 8707745985290935238668) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 107763548586026) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 139650191573016) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 1004403883113906214) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 882793497827508244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522881) (lf 8707908145663846449220) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014209028) (lf 878288798419763216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12953395345) (lf 139651399532616) (lf 12953395345) (lf 12953395345)) (node (lf 1990867) (lf 747685508200841224) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 101165807829048) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764486) (lf 107215270101056) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136902151184553) (lf 9372026945722454507560) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 720657313635139596) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 1062939679261327396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399822) (lf 7527172381168909221904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559201) (lf 950360685840629772) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 738678309348737038) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 846774591849726002) (lf 3547567) (lf 3547567))) (node (node (lf 12416524453) (lf 1144046255204073496) (lf 12416524453) (lf 12416524453)) (node (lf 15772278987) (lf 1044951124375568440) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 6789203541226405904404) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440975) (lf 9003083094431732973676) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 14966784056) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 6936804515414115024916) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110512261177481) (lf 1008913528579162128) (lf 110512261177481) (lf 110512261177481)) (node (lf 131954281644200) (lf 136353133035596) (lf 131954281644200) (lf 131954281644200)) (node (lf 102762089264516544363790356) (lf 1062937482117349384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983758) (lf 12349341752) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898505) (lf 918841539252813888) (lf 44531361898505) (lf 44531361898505)) (node (lf 1116998273120780456) (lf 8265096202707324796972) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 614427) (lf 747685508469276684) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 8781695104366632828964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 105014166282383) (lf 9298059812248247402512) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 122604942393356) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1062937482520002574) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 11946033202) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 116559507521576) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062962225558880396) (lf 134154579509328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15772246187) (lf 8781713109969049321492) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 138553498501216) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 6936741458422261956616) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 1310800) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1144037463741677664) (lf 1204243) (lf 1204243)) (node (lf 1126004373065187498) (lf 7600959383852160712768) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9224371956932425629850) (lf 8707601870102859120652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 104464745218086) (lf 16980599019) (lf 16980599019))) (node (node (lf 123158188531856) (lf 1490968) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670172896167502018) (lf 14161182740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 8781478919489890746382) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 130854232637496) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 139649520484396) (lf 11611185293) (lf 11611185293)) (node (lf 1071978770998050958) (lf 6789032397843495747592) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057823949) (lf 765703206855852070) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802102669491) (lf 1008906382693105694) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827015) (lf 8560136001704948105224) (lf 1827015) (lf 1827015)) (node (lf 139104933028069) (lf 6936741473815424745508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 7600977402648716738632) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 8707691942095406694412) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 6936804527508742930474) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 954855485616750616) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 950352990869733412) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8781713106670514438158) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 134153036005436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 7449600039) (lf 131954281152576) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192781) (lf 8707502788712033533960) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1098971778305130538) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365067) (lf 100066498166814) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120705081) (lf 1116992774421282856) (lf 8120705081) (lf 8120705081)) (node (lf 5973286937) (lf 9003083039456151584776) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 101166076067876) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595987) (lf 9297870661063897497616) (lf 2080595987) (lf 2080595987)) (node (lf 35738356260921) (lf 9298240000213807661152) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709958095008) (lf 9395896332) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457101795695841518534718) (lf 8707908131370195288106) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833158153) (lf 1008916274136809496) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044953874296258756) (lf 122606955659306) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 10738630676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 1062977062656868432) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 116558836432926) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 1044951124644003900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 9002839851673342902292) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812293645844612) (lf 1335320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475229286544) (lf 123159127523406) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 134704738771093) (lf 6272631650169745866760) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 1062952876890751036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851336) (lf 1117002671837872200) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819341467) (lf 927847088569040960) (lf 12819341467) (lf 12819341467)) (node (lf 1810635) (lf 855771899526365196) (lf 1810635) (lf 1810635)) (node (lf 136904835801273) (lf 130852890460196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104910) (lf 9298077826646756917264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 14966423564) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 8707601871202370748430) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 8707709980683172020280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 138549740404776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 15571083368) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 747687708834709540) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107669) (lf 139654083887216) (lf 4094107669) (lf 4094107669)) (node (lf 974919) (lf 8707628889501600137224) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 15570567272) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1135043458626453624) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 8265060184905422045248) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389402717) (lf 8781397853597086302220) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 1071947978161913894) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 13825064984) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 122607493185586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 103363622961166) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 107764756545596) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 13825917006) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412365) (lf 630578719991365640) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 91270203179046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 16107724912) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642841239) (lf 9298023791147809767454) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 855758701360300040) (lf 1630359) (lf 1630359)) (node (lf 9298276040563618513108) (lf 93469494558756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546503) (lf 116557896908816) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 8855365006862502707272) (lf 12953575607) (lf 12953575607)) (node (lf 1827023) (lf 8560136003903971360780) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 8560136020396645777450) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 819747502366670982) (lf 1008900880973791256) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874249) (lf 116009483239460) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 738678309751390228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 1071961172301447230) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360147564766511118) (lf 112163608428616) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 53331750363153) (lf 6789068426640514777096) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735787) (lf 97867272945714) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124972175) (lf 918841536971112478) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953443865) (lf 9298023796645367906344) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885013) (lf 6124958620587021942796) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 9002857874867945439268) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 8264898028930557345808) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 1062965519663857672) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 8781713105571002810380) (lf 1892581) (lf 1892581)) (node (lf 1148553160883421374) (lf 9003074050948594499626) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10920724715757726105608) (lf 1117004865827602456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044953874296258696) (lf 14966669354) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108608430249) (lf 6936714443421567451156) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424585) (lf 1099008059235991632) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1098994320172548156) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 103364025614356) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 1089971177395601554) (lf 139651802185806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171728) (lf 107762877595716) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956877) (lf 1080976073842098252) (lf 9731956877) (lf 9731956877)) (node (lf 12684976283) (lf 918844287360794696) (lf 12684976283) (lf 12684976283)) (node (lf 2056415) (lf 1062937482385784844) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 6936804525309719674918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123705863954577) (lf 9298086833846011674640) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747322053) (lf 122606285127700) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 91268994875406) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 107764488110136) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 12684992683) (lf 109962706092076) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465358) (lf 15973638254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 846766900637040676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797105876965343236) (lf 13826023502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852204053) (lf 819747501761691678) (lf 7852204053) (lf 7852204053)) (node (lf 1777875) (lf 97865662087176) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 15973220462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704458261) (lf 864770297587499024) (lf 5704458261) (lf 5704458261)) (node (lf 68723839311917) (lf 8265069192104676802624) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 765688907835981836) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366077) (lf 8781695105466144456742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 16643981336) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 14161281104) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 8707745986390446866446) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 12617121852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 16644489336) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 76974940848136) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167116) (lf 11141382182) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 16644595832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 9298086841542593069086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 107761266884616) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 8560090981101837107236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117047) (lf 8855365009061525962828) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 855760900383555596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 104465013653546) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1035927981061849222) (lf 112162400469016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 1071979317867429924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 828750302298963988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 1062957271447371844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 107212047581200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953428113) (lf 131954818023496) (lf 12953428113) (lf 12953428113)) (node (lf 696403) (lf 9002677715489687502856) (lf 696403) (lf 696403)) (node (lf 140203907735759) (lf 846777895753318456) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600770206283894702214) (lf 1135014319085289502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115288719529) (lf 9371864816135868874792) (lf 106115288719529) (lf 106115288719529)) (node (lf 1117015867454554312) (lf 8707502790911056789516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528306077753) (lf 8560172045895129923620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696870935) (lf 8265006115321614434320) (lf 34636696870935) (lf 34636696870935)) (node (lf 12953575585) (lf 116009215295500) (lf 12953575585) (lf 12953575585)) (node (lf 1876131) (lf 720657313769357326) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 6936804531906789441586) (lf 3293443) (lf 3293443))) (node (node (lf 11342766217) (lf 1117009263874179096) (lf 11342766217) (lf 11342766217)) (node (lf 13893214411) (lf 14966734898) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 90169885884436) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391821) (lf 129757942218856) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1062965523690389572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 1062930883168305172) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403029131) (lf 13087637548) (lf 10403029131) (lf 10403029131)) (node (lf 7852204083) (lf 138552693194836) (lf 7852204083) (lf 7852204083)) (node (lf 9002984002601856041108) (lf 6936723444023752441864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 13154648132) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 1117009268907638868) (lf 9731940489) (lf 9731940489)) (node (lf 16845889707) (lf 1008922876978135124) (lf 16845889707) (lf 16845889707)) (node (lf 1728667) (lf 6789140486433576091660) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 101166210285606) (lf 8523849851) (lf 8523849851))) (node (node (lf 123156108132496) (lf 9298275985030361579536) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111478853765) (lf 950367283447365652) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 8781415869095107444750) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 1098979471933440056) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 720652915320127496) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 1062939682751217700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852040213) (lf 8855193846986918133790) (lf 7852040213) (lf 7852040213)) (node (lf 1777815) (lf 8707691939896383438856) (lf 1777815) (lf 1777815)) (node (lf 8389566549) (lf 8707610890496253411364) (lf 8389566549) (lf 8389566549))) (node (node (lf 14228299922) (lf 86871082516496) (lf 14228299922) (lf 14228299922)) (node (lf 16980091053) (lf 9298113881832055013440) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 93467883945996) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 129753513033766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1026915284316102818) (lf 900806791724777496) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503777927) (lf 134155385176180) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1071934784022380558) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 8781713131959281877052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 7449436199) (lf 112163071557696) (lf 7449436199) (lf 7449436199)) (node (lf 62127843434513) (lf 7010402333927667777544) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298226494919463764140) (lf 882798996190953514) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 9372026940224896368670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8781695088973470040072) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 828752496758816804) (lf 8523800691) (lf 8523800691))) (node (node (lf 84628054252196339615170568) (lf 7084261372214724771856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114325151) (lf 8265096221399022469198) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 107761535320076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 1044928579018293290) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 900825483422728216) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 1044957720237375526) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 1044923084413141012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 8781713136357328388164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 107214598701072) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174817449) (lf 113263388508236) (lf 16174817449) (lf 16174817449)) (node (lf 1728659) (lf 765699906710355976) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374758) (lf 1044936279357980728) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394254614662) (lf 112163273752652) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105565532897448) (lf 900819992575541292) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 6789068428839538032652) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 1071946878650286116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777367054) (lf 7822320286348798918672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953526433) (lf 950363984375562252) (lf 12953526433) (lf 12953526433)) (node (lf 1892515) (lf 747685508603494414) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 8560136024794692288562) (lf 3178761) (lf 3178761))) (node (node (lf 11342749833) (lf 1135043453861691416) (lf 11342749833) (lf 11342749833)) (node (lf 13893197963) (lf 1044957721445335096) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 6936777493816350752788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 130857722298476) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p41233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2094411516f8c2e1a7484e5027a04e0572049c3b909a502460488009012545b629d8754a23717c488d50af8b72167c857516b8a9603740bf51698952156a8b3c6e50aa21b0436387230ed2459633786730b1544962a49124a2c7154c1aa8151031944962ad881b10d61ea44349124a277152489d45658a9a15928b0c16d01ce062a3d0c2e50f4144a626e84772251457e80b836922bb208c404c8250fb51e8623b84dd029204dc0ae879f0f4221ac43187a9101205ec27f8488a2a314ac8a8515b89ea17f438c512ba25620228acc81b22af21ac43451558e52454e2a086490ead454609b9130a29f05bc2a990190652052c0a88296a29b206c80b514b86b6054480c514989fe1cf28a3c4e30ab5159627785370ac945163b0914390d221ac8a0c7d306d144fe3348762a27b0d2c2a5913b8a5e44048968861094e218c40e855aa23f153488f5139876a0fba89bc8010e7944d64318860a267203c41288670e791fb640488630fd9202e429880aa26311dc26b8489225f179480b512d8a921c7c880876110c244ae431886ca25312240ae91279012218c3d0512582f612cc3b051238e5e1b94890c55106a61daa88fc4f3222144762dc876890032004430511b8dca15442f3858b0e5a19bc3b4511988f21b2c4e0858aa22f1b04363858aa22b20943d851138dd21c52888c53b0ac9443e2688714a21b1bf4885c823104a215a884c369220f1ea4882c86b0fa5440e2a886e50ed5440638f873c8cc3153433050ff89de1c520ddc037037543f629e8397093543ee17984e902c143e605090608f7b01dc3de885b0efd43de2e485c709a543d6311867ea1e71cbc86bc6f10ed542b60d885c9215940f60d8903d059a134c2e490d6a07b06c40e883010dce40f2878c5850af2016c0e950ef8082035a876c8570f4b20943d250eb8b5a125c36c50e98b3e181a873c5a10c0d42762cf865a84af045c06740d984ae427206ac0d500160362872c4f509a5438e351859f0b7e07e430350e18b5a1b4286fc61704b143762df81f910752b4e25d84bd15a5436e29b849ca1b31ba427a86030e2d435e03381d2a1ab029c10e50d38092050a868c383081a0e5284ec04101ae42741a150cf8a4e404420b80d6a19b002407a50cb836a1aac14b47e790321f9a864d08f0f69431e20c84210a4d43161db83eea1871d2c1a150c1825a42fe020813aa17b107429350bb86e60a3285cc3b9004542de04c80bca16b1a2432b50b389da134a858c049092e050a857c69d0c1142b603381d4a07b1724269471b809240f2389c713097a1c6a417c84b105d42ae30b8658a15305cc0b880228f1721743c550a78a821d52852c5810cfd1dce3b98006a147018410e857903ad42862d586588313062407a509f909620da84ec74f0e8e40421d7c385083e0eba84dc3830b36120c1ca500d835e403284cc41b082a149a3d3c1610efb1df43d3475b8a4210a23a9c7530a221d6a84bc385075d42562dc8608a12716e43035091835e010c12881bc8f8f1f1c42d87e0907701840e947798ef220ea847c85b0f79423604c840d20be0852845c1af009616c40e150898cae421e30c861b0a4d07362c58023039a162c01186f302a60b72842c1af0b5e1aac0e2800d052d420e35586d0a0e707c40d79081038215bc2b89072a103002400581d30af2087283fc61d043941f683a8788a0f70e1402585b1075541e61c2804b0b620eb283bc4ef093d41d642d87c6a0e7074c009821c885b12fc16e4427885a143c213507187f610a2837c0bd20db20e43c7c8190f1d41ae3c6906990961f92833c1af009616c40e05065906e1ede42587b6a0c7029c830c6230439417e31c87c710b620d2330c53709d6158a32ec65d0ae2198282ec79520b721ac3d440fd8b521d4207dc0fb002603f282cc6ab0da9267e160830286cf3edc1b38fd09333266435f899e9c2741647fd4df39c2637cc15e8eea9c270aec15f8e12a0b340043459002a0af02b429350558d56168436750538c2e1a1a828c6dd0e02413e1b6904d90a2214c3eb4ad38a9a1da429084428c1f183c55c8ad30bae2b423f8c8450fe12b762a684f10ac5183e3078ac10baa2afa307c5d90bb62b72306c60f0ade1832825c54d08f213ac26950498a9a13cc2b250358a9a40d2818c54f2061411e0508239019d41161ef83d909a52e06311868096ff2dfc5c084d28c4b189410e5043865a410639987310b1540fe810819307e305b401143eb87e212ec1f5503d870a125c2d683ae895b037425649c18c42187c29344ad81c22702255c4ad095612a42958559090e179640e85e390c620222b5c5e50ad6178a400c863103910461fa84108ef71dec400503b89e21534817850f0ac140e625984ad0ec140de2a783b5206b0fdc22250338a9a40c61da8448a05f0ed42a68444a05b1cbc3b6502b8a9a14e42b050298e521d62342c3f708451a0e34285790d05409e3d4886b0f3d40963b090238f62209443943278c4e149a192c3270a4a0c92810c14b02d6064a80fc5a10c09407631f864f0b15406e32086510b1540660b7818c89f31a3c3468fb8894711dc25184f90911405e2a284d70a56156a4edc9db05ca2c4a80ac54508e6138c2af501389c6155a808c09f0146149a807c5850ae2403602381c4a01704b414b5009835206ea803c04101a140162cb859d1e15) (q (ReplayFast.packedGroup 6 0x1fa23c2c8190f091dce42d87728f27216c3c9456d905215b225ac81509691dd640b84b4800f1dd400341c98b6e06ae0d581c88aaf15142ab417b8a9605ea2acc5450ab14a5e355812f058a0a5a8bdc4ed0a7a45ea3b2c5490ec9480629f9200a23b154488e509b8336475201ac035213543560d990d4a1b30bec86c483b836220ea87cc1b321f141662d79058a52b17145c0462583661892816c551205907160d781c4838706bc0e143a7870a0e9a1d6c38507591ac623e86b0826311fc09841bf835e06fa0e0c1af038106f60d781bc83ab06c40ea41d78362075a2b1c54d0ac5074e0d881d283a306c40e841cf8362073a250c4790941126e23c849a893f11e424f4401871210021d4c38507510eae1c283aa888b153c22245698a9a15a210ec1b30439111e2a784468887153c22144498a9e1122225c54f08951dc62a887708ed315443b4476d8aa21db214bc1b5052d402e0da900a8323154c0c8418b8aa6062a80cc553203106362a9818c831f154c0c7476b8aa21daa3b7c5510edd4a4e278909ea3e30d6c8f852918e46440a8f0c35723c143760d890dca0e708d4839528f89e240aa810c55320414a3601f80888327154c0c9528b876e134a944c467250f18c47f8528582f2141c21a5283802a0502809c4e30a8a05848c89012a5030fdc214527f8f4e209a93ec4f524f717f43885279a3961bf293bc039011149d6297871f0dba495a900c4790d9a480288ec6ef223949ce36686c522c949c639190d6a46b04dc91a526f8c764722936c54f076a134a935c2b7057e3b728b0c55322c149a6035838b07d1499e1ad815105b1465e1f980b10851427e2a691968fcb427c3f2522b88ee1afc24447efa4561fba932c7df10cd498e07380eb004548ce27482f500e6176c919526187d60fa42d085bd0c0d156e2a2855aa4af138492b525f85ae1cf292ec16121da1c0292dc3f724b314e4211525790c21cf292ac84f0df1494e2a5814902f549462368698a33f06bc8cf524fa20a0db2926c7d306d5492e39387250b1549262eb86dd0e01491e42987eea483191492052458a761582921c53b0acd48ce9198160a48318ec2c5523f8a76471a91ec701109a21a6435854910d21d82888c54d222148ee8858700a27f152489f5125a24a12a42539024a47311fc26945678a9a065c2b3479780e21e5a8c0c553076a460286bc55306c2435a3f5c7fb0fd548de0648022890f11dc2434499893245ec1ce865aa46b1aec89451db8a96476a919c4b30e0148c630b91c88f2f483408787ef10a61e5a917c7fb0f2948b634d88512457214c420522982661276277849ca44b489438852278dca1c52912c69d06161d4a3bbc00710321dda8a3c54b228d41860d99060a44705240ae522180da0582407c1ed19351f7e412880e8f3b1f7c3ce521f8a7648762798560a437337c64c81df194515862a685608ff721ac3fd52198076022290bc039019d485629d91d4a0ff152436e921482c706cc83f415982c612a40ac52158cd21a643b29213a2ae20f283bc71120ee446a908c15d241f1e8c3eb449d88f212728bdc47922f543f623c90fca41b176c2728071076611641ea50f38aa60d6c879520b904e48263ee836e90872114421510f897e443a903c5410c921d42902c6e70bce1c42901c5410ea148061ce8498a0c71bc48319182a3ff0d241b6449d8d9212728fec5410ead1f3e3ef87cea213152c88451fb8dba1c7c1a4914490c31bf416bc2d710c145de2a580dd22ee0daa8fcd1350fa9418e397835d02de418c8f850258a9240928f2c4e923c947de17686fca3eb474c37e51458a9245128f9c3570aa243ca8f8c55302a205bc0c951ef8baa0f528f6c3f70a4d47762a891dca3d71b142c551e98dfa0af40ae51e789c2405c35d910ca3731514297871f237147960ae90ed0df9478e1a7854d21e50b5e431884e85ab0b5426882d6a34f469c37c5025a04a05ea8f0c6f1237f15448df51df8a22144c19451dd86ba43ca8edc17b23b3441c1b651d7a20a0daa8a5c553229547562a68566a3a7178c42751d185ce473e35d86fca25b1b7489651cd909e1bf28e5d1571099204e43588130969472637586ef0b15471e2a684f10ac147161508e348fbb1f7c3ee51c390e21ffe42287fea383192421451bf8e461daa8dec06f02c146ee29d918aa3731d848ac855aa0c7418c19551b78aa60d7c80c51b589ca46ce2ea8700a36315241a6913ea35f0adc0ad455789be11b42ab51ad81de40da8d5c47d0a4d46a62df8608a34f12bc1ea518b867a462a8d2c06f02b5468e25f8822a34318ec3938750a33f16940df48238aa6208a8cec4df08de15628b4c4c909a2208e1a89018893b14fc24e47a98fa61f6c43588250f52208c8b4817aa33719a434c50db88f2436a8a3d1470292209c0bd87b38fbe1eca8ccce771d220ad471b51978a72158a8cac5250ea9464e15d8edaa323207c3d1c8530f45463e37386e30b154426884817aa31b218c430873ea3171ca43aa51898fa61f6c43588250f52208c0bd84ff0ab544168828868a30f15441ac818d0a4a1daa8c2c72d0e56162a83bc47d0e561ac2404c47920ed1ec63d8880906d5460e2a8872f06be1dc28c0c0ef088945fe23c853d093945f623c849ca2f70e5c24c517987ee10928bbc7db222a05f28bac59f0cb145ce23c8498a2e3) (ReplayFast.packedGroup 6 0x16e48c2533589a2064a396c76b0ede489c38c872d0e5616e42d0858a939f28d49ea84bd09ea4f144d28a3d147e290c9f28a47266a273c23992eaa66b1b740a49334a7cb0d4c8df53e38c4e08729f0c627015a08729ead3d5147d4f7e36e9334a7ab28d49e293d5139a28f42959017103a178c9e5ca3d134a28cc9e5813709114f2e51e86b30d764f2a9eec04303894f6e36e86fc8bf717bc2fd858aa7ab27349ea9249147d4f662d386d4a49328f480b881f102a0b8451982f705f2286c523924914854f5e30b858aa7ab478451953c5947a4f14522456d8ada1f9c1c853d38e5e0ca29e4c06d27920bd442b93d18f4a05829e7d15723114f368358390a797444c52153c985ea175c381538b81be4e2c21b53c78c061c629e2c9cd147e405c40e85e324562692583c6311471273e4a18195140527364e789cd09c62c1a4e7c4dd09ae273a9e1c7e90f754f0633d86790b154efe2d483aaa5db1da43b58663068a4efc21c4413890a4bb420953bf90061ecc0be47758eea215a9dec4b510dd4e3e9c78178a777168480f93b98af61b429dbc5ad074d4ed630083eea0330d1480c53b3a2e2156a354c6a90da14ec604e80cea75f13341f753ad876a110a9d5c2b31de149be322926ea75301141d453a78a4610a29d2c0450b5a0eb29d1c3b3253d4b9629584d708c20e3497253a1875a16a4214539f8dee3a029cec0e108694e6e3728718a7331c8c9cbc6e50ed14e5614986b0a72717e42c551a7a48e20548d346d987661b62750c5b1212d393e7508e4f03be38ea9c8c7ff10414e3e2588434a71b113c94f538b8a0e05e29c4d1570ff61c7c333875f095e10e29c3c6170cb54e162788568a7070e2c3599172a70314e4824537f86c20632851c39721454df68fa8488a6f701141d55379a4ca1ce2998d33110e14dde21991c30ebd4dd63d1931ca6e70274069537189a206329b7c3b301be4dbc98e415b82b612229b7d24707a948ae299813724554db6290842aa6d7072c37985caa6d31ba438c5367807e022a9b2c6f106c21dc29b1c6030bf20eaa9b0c7290ea14d7e1af9358a6bb022c9adc01502754d66397876aa6af1dac3b483450cc605fc21b93558ffe1eba049c05f01254d4e09b9128a6a3492c29352eb89c604dc975534f8e3e1d7a9a6c2ed02ba4d2e25986fca69300fc01c8426a68f14842149345884601141d653438082033a893d12702b14d061fc858aa67b1fec8ab933ca67f40741fc8422a67b10cc99dc5050ebd4ce62848548a66f02141cf83e8a66b0bb435d813723c94cce1fe867108854cc63ff8436a65f4c0c7ed532d8e3e4cae36e875ea6530c8c293532781ba0d340bf90230a914c9600c813aa64700e421253218af61b3a3f6c3d70fda121298fc0a720c14c763d687fd0a8d4c6e25883d2a63300e4069801301154c5e3158696a62b1b742a453138cda1d9221fc9c1087e1002988c3b508894c3e902924b0ea94c362068696a61716b484b530987f61092983c6dd23714c161d98434a60700fc1d451a78d6e17548d3485b87f2149a0a9c15310b54c0643992ffa22a05fa97ed03525f712ec2b052f98dba479a97bc16f03254bd638f87388bcb179424252f38e8e149a978c08709ea180c89c52ef89ea44e2976c7f910194bae29586bb25854ba606d8436a5cf10e48e18762a5cb121c2f1881d0ab14b8e21986930ef71dec42351ef876647ba970c14b00454b7e36e92dd8e3e152296dc16f03154b663188696a5af138c2af52d5871a377294ed29d07d94b4e2d683aaa5a3474c24252cf87ee110a966c3b308711b6633584388da71b642b986d2a39b137435b8533091244a42f184b323994b2e2798568a5930fd421a52c78a0e10d2962c59520114b0e2ac85e509114b060a58130a57f17140eb52bda3e2068295dc7230ed91dde3bb856ca573494c88a8873256f19a43b252b58de21daa959c60107d5056e893815aa5534aa437c52b18a6e13ac2b052af8c621a4a951c81525464a9c1c586b309414ab602585b103894aae885855ea55312bc1e852a78baa1c0a952c81b0abd4a8e92388150baa0f442578700a5431c8c3b45273a4e61da294fc3f508654a762668716a5334a648b9529b899a1c6294cc04907554a1607783f7088949ae8938486a4af13cc815519d8c060faa8c4c71f236144c62d183a6a2330ecc0718546a1a317f4851c3b507cd423601d803f093542060a9903f80ba134a435c3a322e5218e335869690bb0ed41f4485b829a008a3fac40f08661fec3fa48538d8644622a3c5472509126623c849890a3165c846484b8a5e495a3cbc4590f2d15162a291888f5315143d448458aa640fa419c52b22611e862a587a090530af493548258a8a46720ddc59d037520660d990a2902f165c8684761836642020bec54b02f9157e2a2855e842b06b410a439187060e421c9c38307250e561c18394891711dc24544358a8e10d2244c4770911121623b84848abb15142ae45498a921d820c0c54b030105e62a5817882ff152c0bf47638a921d8a3afc5490ebd1d9e2a487668877151c21d44398a8e10e2219c547086510de2a384368eeb20943ba479b904a1e6a003c84b000d1e0e42587828fc721743f147f9908a1fe23ccc8450f3112d642984b48f8b214c3e2481590a621423fbc8630fed1f3643587cc8fa31f4441947e98fa2))) (q (ReplayFast.packedGroup 6 0x48c63be830481fb0cf48df84bd0e461db494893d90eae03f491854bf897a1c8c29f94bf01fb14fc36680fd22e552fea64801d297d53561548e2ca9a7346ca68ceb5045639a2a67c29b1c89532629f872323921b34a648750a99b13842eb923b0ab5531e0ff81bca98300640a154bf897a5304a6391c9002e52faa65d01128fa033a701d4cb1c063b6415b8dea9c070ad41598e02a9973de46fe82bf1da1532625e948722e616a4a63c01f00424722a62c5ab037d530e0208142a983003c00891c8a97f04ec0118385093552f6270855aa97714fc32286cd0ea152e621b94b789f61562a5ac76d0ede1bbc8c254b38c0244e2a58c52d0ab152be29684670ab152b607980f1004552ae02294a9813a0342a53c04709415296023804b0935528e2be85830d014aae2b88680a4e71d5c9398754a367138423692ab236552864218696a93f13b489c549d864a0ca40b9821ca93714bc2ac5499836a06cc192415d89d20572a4bc5050865525635594938b4e1b42a48c4eb0a6e521e8b9948722f9523e80d8756a91b05bc0cf548ba2fa45cca44c12d290f012409d54858a22144c19551cb8dfa472c3af5483899e053c222948187fe008aa3fc449088e133c2918192a1fb13b487e547d8082011424d547b8baa3fe2931d47124c549ce391926f24e5498e93183f1a8e206440c7814f07e150a60219428a8f3027407c547789c6156a890c72f224151ce2ef946f8fa21eeaa32c521084551261a8816f065144a60b7818e90230ef407684448efb51bca329129078651cca2486bb0a5604dc24485e3109e20443be934ca8eb160436a52b3810e4acaa39c2f714a147a62ad881f102a1e8c8f4547182d6052c0c6546f85fa0bdc52b546d8d7e20caa35d3c3072151a686a832aa58305ac960546786a2063aa32d12905ee294aa31c51323be0caca30c29700320872a2fc54128bb19543ab545b8bbe01dca2cc7851061515e1fa8436a8ab0a5c194544f801a432a8f2c6b323c9511e3258756a2530b8417b82fd288e295c0cc944f140a152c52889a714b6136c35d8137288a1b74894815f0a62292c9478a4ca89f0b8417b82fd288e0dec1ba8a570332513c52c86b914a2269ca229439826e50e2a29c729065151463338764a89f14ec9ec544d82e20a5a9ecd1bf0e461bac3aa93d90ead512e3578296a5c3053c9705447a88e512617b89a6a88f0bdc528813f026e379aa22c1491409510e36e8a5aa30f4dc42b184bd097e461a9b8c5130a220d649b883590ed5510609f8de6a87f1adc8fa543d8a7247528fad1f5090950ee2c0865a882714c41c68412a87314cc89454378da63ae2899d133091150d63db878ca86718dc39f5431897e158aa17c12902a950b62bd86d4a50700249415415808e204e2d781c487871384a0a415f88ee0f0c40388110bc6204c3be884f02be0f1c37f50278292409c929542b8e4a1d5a251c049212d0f168e58700878711dc251848b078a057c3cf877d102621641e143c5878a0f34409884d0dfd505e27e855aa2b345642ac541589b613a44fa540f8b7a16ec2694b6593ee138c5b244f78b4213da8c9d40f282a464c7c15415854a0aa4778540f9e22503c7e35413a82e504c1529414a85316ac12a81c4a82f3a44a0b8e72a84f1aec298937c890f0e342435265a4ca4402a12c6b924f31c7c93c8548a8471bf4a10d10b0ab1507e27488150f461c04259815c8d5b1ab4805541d8d56402aa0dc3290c4a0c92a0cc00b0439505e1508e42a82b0aec71954139cda0aa471b42438486058aa08c4ff09fa4092a07c2a11f15503610c858a93f31aec35c89f8a81711cc2ae54098a8a0da2a03d3e907cd4d1e91f853b0c924d1c8a954058c921a12a01c5db19c1500617c86e922b54ffe0368158828b15043248422827f0514006813ea7fb13d486853fb8d6e1bf29fcc4f50bfa0f9a9fbc283033d4ae636e834d25714fd614986d6a7e7002c04553f189e6444e17c9112a7df010c06750a180da043a4e7c0a70045206604080228fdb029c40c44f78b3e1d4a255c61d2141056e51a84f70956066c0cc8943140626945208a3d029213743f6853b247e28dc0378729067a462c8a986b3147204dc298815a8fdb280c0a48943148a1fb45218a3323c6273c52347ed948a14cc26e84f3205628e451982f90dd2456c38a8719146e1acc2e6806f071a11943f653c58a1e1582255c4f7146a4f144d28a41147a28fc51991e1148e12ac52186dd05da479a255ca33134a28f451f82f90dd2456c51b852b0e520cf48a9827f14720a0c50d8137071a11844a1806d05d212ac809522185ea48829f6c0a1043949de02d9276a7d71a8c38953e9807e425a9f3c3890a4d47de35c91f687870f0c37f53df80e2043a9e5c8270f3a043a8b5c34d22d54a1e2958558939b19dc22144f7946a13dc0cc8a03134a28f40a489cd243e290c51991e127be291a4e6ca3509ee269451e81991406066c4a18a4514662734521924923c6291a924c149139f1c7c36e9326939b291429984f305f21ba438a87190d6617344e789cd146d273e26e847100de1fb41c6902b147127365228689251e197451c846b250d13de51f89a5146a4f144e78a3323c2273451e8a370a5611b42ac9249103a178c9f384f727954f9e4e686e9147a4f2c25f834f05b20a4409b813f1c454f962e68698a7ab) (q (ReplayFast.packedGroup 6 0x4a9a8bbc34722ed561e30e9586969f2d1c5a7551988b65462961c52b258554b615b952c96cb0f0c5b2533789da4cda9c9c5ad27252ffe0fb8bfeaa8b0dfcaa254e78b72539aa17c059285d53d605094f4a98f00f4a6355b789e6489a9bfc15126fd48ae26e922a837706a40dd48178066205aac1c4eb2b05461e0cc9186a40313b490054818892111c1de9480ab6b155c236882110861a6aad9c6ef0dd646148b2876ca16711e4859443388aa0ecc21955b18a4e10fe054843e90c31b7443091008feb0fd43fa55af82de154c39485410a4d56b6037810eaa370fd4a8d55ab8d761ae449051338d7e44caad4c86d226a1ce2ad3c4eb0a6e45caad2c3890b060e1c2be95a4a4b30e141c49258a4370e141c3857d0aea13c41f383e9010e181a209c87b117e22cc45580b308253d467a8921b03ca07ac76055a58cfe110aad1ce031c1e0a6c6fa55a18cfe112aacfc1ff038156762928756ab3719ac336892c9ea3337c79b81dd1e0d348e6918f50ab331524acbc4b302f556560db8d21045e34ea18ec31d0a4d24563948756921b245422784611219245648a84551215564e1c28389028956461c4838713994fe61c2838727f1563e1009578ab1b13bc24d558b826e22faac4c15105b9561e11d865a92472474489838d12450576179815c8fdf1fbc34d43ff81d20ffc2225585aa2e195c30c8768a6f314cc9bc8488a5b311ac96c55838a6e126a9c9c49707591d0e2f693928e5b13cc372872c8e771cec27e8742ab0318cc34b557f8a9a154c0cf53138f6621d4989514789fa14248a3557d9036455ca8e4c0d8f6621d43b143af808a16a41d74b2f92ee2cbc2328b2897cf2f9c1108c0ca4ef2fbc1108c1a97af153c2a98009001603fa5c4cb89045a2f5a56bc0dd01c22b5a5dacbb5177a08bc5d64c13836a06cc19642438142090a5f5c6b10b152f8e5f58be3044a304a5f5c221045e2faa5ffc11f24ed2f7e2bc821c97bb0db4882876497a715141b64bc9801e035a5e2cbc9178a2f4c0ed8bde978b078c0f48bc497932f745ff81df1791537e02194deaaf715c40e055798b4a55de02181c0aaeb482c80b557380b60492ab8cbef04462e3aab7c2c906c555b62df81d0aad7004c10e55698b7e0b240e85567846230d2ab2c5a5040e00f40e0556380ee55863c287b8aabf15e432d428f8d460a3aa80c3f50e3e5402aaec05b03a949760a4925caab717140e8555980c2073aaabc6110c71555602d81d2aaa7016c0e7555180b62ba62df81d2956f2ba41a68ab6aa9f53f43b1554da86a02d2aa5c1d3002e162a892c71f224955260fb805b2a8f17140e955458a9a154c09181a2aa87014c0d5533d8dba4cf2aa0c10101f554fe2a785510d0554f62da85deaa771a24a8b55398c86162a943c4d7250d54de2028af0aa6b1f443e155338a9e1544a98c6890d0554be2e2883aaa5b0abc1598eeeaa5713d4047552980660e4483580b6aa4f00ac804552580ce018422255238c3a08ec86a50658b3254848328638a8e716d42ca94732a4300c4804551f8fd21e1a6fed51f1bfa0ae4768551f85460a846f6551d8cda1d8aa8dc3b308aa10d2a54c039022652a25a7cb4f169611545ab4b4788ce2d1aa8cc45108ae2d225a3c45b08da2d1a5a7c44f08c22d3aa8bc6170cad54566f38e4505663a1a70fce1f1dfa0acc7cd551389de14fc3649172aa2319d41dd8442aa1f14f41fb86470746108a9a8c54126a154361d886630895542e1f185a3007e0eb294ec4f52539104e26c8412aa13167c2d38710aa0f137c22a8558aa0b137ca4d550389be157a99ec4df07661154336855f267a206aa80c45b0cce53f43af84a7095e1564a7fd391086553f643888730ffe45c421984a50ab153ee2fc8716875700fc2d183e3075553e630e85ab0482196aa7bc5d70baa2bd2a7ac23f0086035aa6ec8cf0baa22aa9ecc2412989472e36e91ca81fb46fc3759291067a4f643a994dd01fa15d439187570a7e1b52a79c69f0cb54f669ec94dd01fa15042c18575067a1c8c3b6869f0cb652fe11d9484a7b3537407e8583067a4a44a5f93d8a9431384a50855ea9e3210c41054a1a9422082a77c53f0a82425aa75c3c10c0953760d9833d036a0c92866c5a90b5a1d4a763ca770bae288269aca2b0baa288237fd0cd01a103f619e91bf0dde1bac36d87232522478469a8ec71dda03f480d82710eae1d4c35994dd143a14ec2948a5514ae294c52682eb08ce1bfaa6ed29123c22874a4e85d714ad52768f08a549ddb1504327875681fb3bb419e948501f93bb669a8723237e0cf42b88eec9d8f1c8c8df833d0ae21bac3b691e10d3e09e47635463a8c63b3c69f822d1ea5518ea308227044234a2a30d4dd1de1348e6918ee904463532691c2270442348a7a8cf4d1a6e08b47644eed8dd64784a30949c9d9b346c1168e449d8f518c3ab4d35867a46fc391876d29d64722690cecd1d8e34d41128d209d8f08ac7634ecd9aa23bb41118f509a7734ec113822d1d9934ee69d82211a4d53b61158fb2a9d7185c31194850ead53a608b8444a983002ca6054e78d3a43a2a72c183014a03d2a71c01d0022035aa70d1df0ead537e2d581c0a587135c96154218f3a209a37fc4e128421bfaa5fd4bf237d53766aa82231ea5536e2d781bea9b313dc30354d79a1208846824ec784623b1aa64c0430379) (ReplayFast.packedGroup 6 0x1414a7fc3b308aa53fab77c52f28471384a1156ed8fae205437d56eb8d321dec21c51db868e476ab74c6bb068e1e82b16d62d0df55b9e1a395fcadcb482442c51cd826e4732b71c149287157f619a86b905ce0da43eb8815269657f427f9108a69712a49a556c1ad824422870c49b21c245f2a8dc0e32a355b861a3817cadbf14d439f8505081d5b063eb84a92d815b768ee8a588e07175427288150e0612bc8da56db88a22a52b69c4632da55b663188aa2a593113c96456d78cee5b2ab67c2eb2d895a66b4c96ceadab0e34b6756d38a620e342ea92a8ada30cd4af456cf89b614c424248698bb621a2b66c6f3251558d611f9634ad971bc41ae876ead9316a41d352a989ca4aa2b63c3b52b9550ce29a833728654aa6242880d0bc61fc442792a8ad8b175c37d504fa09e1bf2313c627080110462298410ad87410429356c1902a4d2ab5fc6630edd5af635b9646858b0b1426956bb8fae0dba86dc4eb21b55ae6257929e90bb13c442e526985e641460a49050a1730e1c85c411188ca04423bac34706d912d61e384b488ef11acafd43b188ee13a493486fd07621dd2b5bc79502195ad61a695e2ad3b492cb4e56b38dba57b2a03c3b509e2501c8ec53838b52167c1f3526989d21bf442788570bc61e94242926902c11e2e3c587808e072054923870327060f42b58c7d706d92b4e33b8ad30ac15abe1c586b32b4d43b6274806f0baa058487686faa26704dc89956ad8b3e1812b00c64b2c015aae35b873cad531f54284918cad4f0d3496f56a58696413ab51c6cd0ca21d62af1d05b22ae578ab50c5d508c61a62b4fc723288d57d622880e32be95a763ab87550d8a406ab4dc08707dd5a663ff880ca77315bc9dc56979f220ae47724dfd9bfa3b747bb82a71c0d5a562ba85870da1599e2b79666ad2715d42be8604ab4315f41c3858307125682b48c5770afe181a9bec4db26f95a3e04e968d80ae03d24e3cbdb17520a9c5fb4939938e01c449c568ba2ae1d92750c04b1d415a260488c8cad0f43341d354d9a23a5362b42c5710af2181ab41c04703855a062d39586a4bb01b492e567f808e58dab3ec5d71cfd59ee37986ed203559e62bb85850cb54c9e0a49326acef073c0e8806521ed59d627590db25a6560ab39c1d300ca0b62b38c3731d2959be1dc90b2a87715cca1d566d8baa3fb2b35c5b1201958b6b168856acd316a430d8656accf15e432b56658e6e3fdab31c4bd097e0b62b30c5710b021b42b2fc0df08695976b1f9492acb7015c04456478e3e591a95ac3572569594eb298e80acb315c4b2bc5810d9d59562d782472aed594e6f08157190d5946124865cac9f0bb417589c8ac9b08e4b1a564b8b5a011484b530bac7e58aa168d30b07d50b3e16882cf09a55926378876eac8f56a496f5645849e1972b21c4b90a4d582e355960aac83169c2d484a0ac7f15cc2c08656ac7b0fd4227866d29fa1d92b1dc3b907dd52ce27694b2ac73113ca5856378b560712b1ac0a101a5152636e834d0a9158ce10b832aac630d34a12562f8b5e070aa12c6dd284958b63d29222ac57169c36756298f5a589e3d19220ac4b1c8c3ab56238a9e0ed4859542785da509ab10c3771f29587e1a9902cac3b03846e0510d8d721b74886561b8da6383a216c4bd08591db628883530eda521413c90f8ac330d4c1c04f6f9ede3d9ab0bc0dd021958567db8f6504523fc297ac6b70c6e4bd2b09c6770e461da49378756ac2313842ad881f102a1e8c9a6560f876a0ffab06c38d1fb51796230838d0bca1562b05c5af0da1415e2a8872f20ae0caa91ac2ed246958260dc8e44a8eb15c4a3a498388c2260a24cc4ed093115268a38548ac0f14b4a3b5605a446580e8c89476ac031acc3ac55ff8a1205f2afec33506d244243ea8509226a0cd435c873ca49f0d2492792deabf719acafa877b0d2d48d6a1384b3246957e636e866917bb0d245ee55f788d619acafa877b25b157d63359456abe747e41b555f18012002c07a51d989e244e2828c0dd068e47640bf4869869621a42549050a45b48b438055eb82921b741a595eb2bcb416c8ab95e4abdf0ccc1b755ed869644242849144abd70bcc3e995eb06d148d62989234abd70bcc274884d0f3e1bf415e815c90d31b741a5836d23b61f4c2848868903313c41da83e707de00fc40c55e98d72579e318873aabcb0d2caf1d3150a12494aaf0d05b22ae05f42849314abbf13a41798700a4bb13a492e55dd8d721aec59f4f6f9e921bdc7b755db870e11ec2694ec78c6a1a5a69acec70bb634d2474c4db11d15766874859f2abd575e6ba82a91a8157562b885790c15574ea6281bf0b5e1d42ae8ccd11fa607ac77a55cf8dba47d2ae6cfa91c22120c7cb55cb87de0fa42d19096ab93015c01c808ca39f136c8e7499188d6119c2288990ab8f22ec45f8022ab8b228c45080228c5f1a242ea8ec680fb515c3bd869880f701ec000807c871f118c317838f081d1bee37d84a70e05570e36e86672b831d94968d1c328ad23a6968870291cf239c474802291eb23d447b8022a3eb1394298838d0d7647d2adfc18f0322144ca1855bd8de21bac14b543f8a6a0e34a1f542789d204dca1355bb8976158aadcc563097612fc22285230315121e2988486aa9706c4aa5506584624192a1cc6bf287148862749220887f143c21f52a789be)))) (q (q (ReplayFast.packedGroup 6 0x494e8b8911528ee13fc92957a38c661cfabd0c4e32c095e7e2d68422af3b0d34a8e579b802e00741c3979981ea1112963c7fb20b6037c0bf817d09624b1abcbc14902fd5e5627196f284df037413756b9889e5ae2bc9c2ed13a55e468ae855ea77b13849de56f7a28e052427086dd2bc65bdabc7cf97079a3e8ab1ac0432c695e361a3817eaf1705248f452a385e64a8abc4c2e70ee95e1e1fd80aea7cf11ec9f357858c9a10a293ad27510e55e0e239855eaf030cd439d497992f225cc2398b2a9817170c34046938baa1a4a5f2cc0b04422f92bbfcecf1e1a08ac694497988de11b44bc577d8a5e4402bbdc47d0da95de632a87589003200439f57778a561212bbac6331f8549d68b8855ea3d30bb436e84e10a5e1ae48f49274aee718041f3577181b65dbe1fb8446aa1f11e42a783f72a22543a8f6c54f23d95db62a783f72a221a14323863d23555c2e13c821c932f038c4cb51e5a1fa45ec09991e4a54713842ea96a508da207cb8592a2aed73edc39b8ff0aec71064221538baec64e2abb4c7e310594e2e22e938aaecb037cbb2576785ea533298bc3f72ebe10a43319316aecb4e2cbb1c4b108715d8606e95acaebf0fdc9d6575d87ee19ec8d554b78f5e416c3ff881b296e10d2badc54f2a2246aab61c7690ed6198c1a2975702fa13fc2838559272210da9c7c45d0a5a156440d905b0ff64e3aa87d50f2d8546ae2c5904123555d6627f8558a71f0fd406f938eaeaf1ebc82d87ff103652e2baac3f713995d463ab87550c8a1b52b9bc505086547062a091c0967311b459c4f2d99b23bec0ee8f2c964f116c593571f8776134ab1ec52d2c7958b6b8f881aa83f199c53052eb8e46454a4f8c63f04391526007801f02750f1e80880d6876327c4a1e83c725d6299c4f889a9114e2294a0f83b114ca58b453686dd0a92298c99f8a5d05da46ca99fc541010e45ec1cb86c507d617bc99f85faa5d70a04a0f45498a92405a4f8c3c72c5a29b452f89a913e24baab45d17d094213b483d562d878e5c9aad9d5b30ed5581e29581370d765842b00c3f710212ce622a8b38abcb16a484b541f878e1bd41848e8727270bb417589c4a5d72994b0385499036455c2a4501f844a39724f8d2150761140e02381428a034474b56901f0ea112d60249392878f0b9cb9b960113e20ec41e389b513761b741a591b5109a1404b4543c789ca0f1c55785d5096a2aa43308aa12e7e1aecb1644b58baa139423696a525d6207c550941f0a7e04cc95143c7829213942a586dd0696579425a884d0f3e140c28483c70e015cde37a82e72e6d5c5635d87a0ad4b11b42af560185ce5802b01c4bb08894ef6426971510ad0f1e87d9315078e4ef2b00d751076248544f89601155257ac4d956018e5213941a396032e061b74ba583690662479c19996a51362269437e853f2c01580e1a384e5137605245e95027a04e488c27f9602aea748d455057518dea5cda928c5d524a15d3e1d9950310361fec9c653b3a7661f6a91ec6dd2479409602381bc8a0319a44da44b585e60524272854b0dba57941a59025109a1e7c92985010e0243ec25a87acae9b323472281dd1cad5d2e27087d30fb65c568ab91712e295d261a38e94ae8f53c434c49f1876248544f85737a3ba0c0c7434e798d66436a4f8c9f1136627c4b9b8e792e8b57ac5544e7989d20bcc1a381490dea0db43e987d720b61e8c0bf922302c2294c071813700d60d745478a991cf20ed4276830904160fbaba1c6c52729476e1998a3e93e35cdc8ed9741068e27c4af0c2e706d927c63e989f12bc2036c0719037135d27c627087d30fb6455c8b8855b09fa14b498a89f0ae8347744d355e1abc226eab9fc1371541476e17981492e7e51dc27f91daae7f0bcc41387dd0ee95cf68669096ae770a041845739a3ba292ab9bc9ab2bd65cd652591dd14f95cce3919206ae634774183572f8a221daab96c6670d063adab95c81121515ca61a6817cabd344d4af443d3876611341e95727a3ba2922b92c5a90b4e45ca1d8c3b12df226a21d8d6f907625c945a1943d2e4d05e640187b302f15c9e1d896f92e4a2d0c5998661246a2cfab8fc7fb2be950fe2d4865887630ec4b7c8a4887635c94b93943d2df25c7c17696f92e4a5c9c36e866114be13a40a4854b0a6a298c35b943f07622972b93d6f914c95c96b7c8a6b2df2292427496f31036455cb7c85492e3d5c8e22780e328ad5c8652486dd2e3f4774536571d8af21962b8cd71910ad5c6e43788150df15c668b89700ae2f19ac137570786725c1a899c5332265581629796048d2b210c34a53fb89b64fea4cdc6b72da5263e54f8a7b071a2a224c3c99b130e0e344c75715a82e4c529d0d3a108495c4e1b18e94aaf7010c050823f2af60872b88d05d021d5b06b608368ae1f41b431c570d8aea008ab85c133283d5bae33596eaae13477452657078c661cea1d8c4f1076146368c687d4ae0b018407a5699871a5a649d147b1a8fa03420bdc7b102f52b4e56986770a1e144422184cd0ed14e8e22693a2ae0713841a586dd029257948a396f790365bdc812570189c25bcab7fd08b084d5be6b7c96e7137257ac55a56fd8f520daaaddc5392b764b3ab7dc20321210e8e1d195a6adf35b9cb6e504da09a0da2b7bc4ff0ab55bd636985210a221aa41d185a708455bce297855aade3) (q (ReplayFast.packedGroup 6 0x19c49d64591805216441e6848307266216bb485e0a19300acaa190c9201160f60fe983cb1070914a63588180760824c3fc11b2cb540f681e9676b0fb16641189520a8cf0664a3353318cda0384998875eb0f7199c22f871f25b220f4c3cc7fb22ae4a7c257875ea2171b74885587785f21ba416c5875a2e251dab7bc34d2ded61ce233855cb0e30d347ca8fab055a0abc77a96831c3161be1a78380b0db067c1c0586ba4de1a7c950513f8e3e44faaa7c66d07ea553ac34c35f25214c1e2709306b0cf4ecc1b55865869214bcbefc4e30ab6209c3ee97deb0c712bc21d586181c6068c6c5585f869657f2c2ed7bf0fa5616e25e935e90b7216c2c5585985e657e2c2bc06703a5505e372935ea2371b94bf8472ba2361cac9cb5339a676206a3d4c7d3282e1ea48ab84a72671615633497beb0a71d5438987150b76492ac28d7b71c89613e36e82f322895e7e7e18ef1044a3d4abc8c2e509c65e441b453478c9214ec3ab8753268e1484bcf584d8a76612e32598498e520cfc3ab524d86965efc92646478c8e162ac23c537211a59d2c22c59f0e2515b61c1856c92ff1b943b7496d92da376474882b71ced25b64b68dd7056237924b6c2af057a3a1249cc93912da01cc036897e927324e44f25843880a0f2c1c858418c1a168494b86ab0c0e503c27686d4b07f087c32d44758d1a10c423a50ad897e0b2c856503d859640f2c1ec245037d60ee04c98398c260852c1bc64d084d42b685681d500ca134a874c6a321d10a3e126828e9a77004c005808c9a43004c00580889a3b348469d823304523472c1ac68d2aad52aea5594a907d160ce74983711d2960c62928192a37b139c8de582f86b203f2afdc6312bf560b60b5818aad6f037cbb296b6a24f449c243582b826e449c91558298d461832c13d82705660a9c7bd58279c220a6c70258259bce0a9c73a5823b04660946fb82a31db5609615c82a11c09608e7788e17054e3e0ac10cccd079a3eba382c5a10e0a1b42c0fc015003203e2ae1c4512b8560762069064b037599c87458198a5614b454056ef8d725bbac0bc46901665feca10d4210219547e1af816f26b240b4268931f032501ee2c983cd00f6547c1c8510b89c217542ab910b0df15c360d7970d0385605601e98138b4a070aa5dc47f08f2050a979c74f25e547ae29f94bb23d61d42c08c051004e040c03b580f8b1e16dc1e786910bbd603622e97dcab63002c07c5335ab624cd27c8c4a909620f527c0c07108ca33727bcc19727093b667c88ed91f020ab47bc4f91b01a3bbc14d8f90b01b0a641508ee497732edc5dc8526b01713842af533b8ff6455c99d580985ca50e273cc1331cf1601e33b9398ad73455c3fd866d2d721d7ac02c61d0c320caac01c443088e0ef407a58018dae563436849d185d20bac4e84ded9bda0aac77257ff8e4645b2bfec36505ce276abfdc52d08d21572bfcc53f0e461d42bfbce2d1f520acc788412b825604eabfac47908fa1b5abf9c349256d56b623895acab7311bcad6538b86ca0ec299dc439086e12bc99d4bdd81de56e40cb850f0a261114267818a8ecf19b45ee417988ba5d9440d938b02f105f60bf817d096212cc28385090876470c3b357cd88ba5f34bab881b2eb15fc63978768afdf009c2c7840d2fdb0f341c857eb848258dabf4c10112f22ca42388b40afcf381c70782bb1bd95f9629f86c923155f8e3319698afc30cd41a597df85ca0da2b99c61d21a959ce16a857b0dda59ca81cc34b2071459e8b39732a073455c82d9038aeb305fc0be84a92eb15d963fd905b2ec95d5e3d797570ffe129421c41798aba157c27d8178afbb14bc2ae57db88ba4d56963881b26a921ae36584ef10d548c69188302ab73065cadc443f8a4610fabecc33d22a95dde26b9776a72b1bb49ca5669882a59a2243c4d9090d572608995c882bf139c0af54cb88f2532a9e4c4e92791469e26c91a6a69b13a49a654838296520a8a7d499229d21460d68850a87f50fc21257d787f218a2beac6c922f55f3e27797ceafa71aac36b57d1903657fe1a695feaf9f1b2488957c781f6370294dc4bb25355f061a586672f7d5ef61a590170cda5f02baec5512eb9597e2e290f4a82311cca0594110abd57fe82d95ff2f794d5606f845d2f8e157c27f84fb094a05f49aa965e82f312a40bc55ff81ba57fa9c5c4ff0ab905e606f8179086d45de28491768ee3037c22e97c70aba0d1440d877120b61fec331938aa82312a42539410af9b1174963503982fa05fc2849038af9711bca8157718cc65dc2be4c2e306dd5f1e22e855d258e206abe2c5eb2f870edc1f354b781c65b0a961c137258520960378cdc8a8f117406f84df104a0ecc40d94b70ff6151abe0c81b2f7f416c8ab87630eca1424acb541786961f4c3ed854522ae45c4a0b9038ab6b1764ada57a386725e8abded15720b60d3481c916aaf771b9c38c4c15903615725c4cb8918295176394945c92db25b40378af2af73169c36b57b786fe3b9abdac73905621cfabd9c6332f631c7c39f51afa35e0582bd5c34d2f555ebe23f847d052d5eb619b836aa44f1b9491387110bfe0bfabc6c0e32f195eae38f951d25fe21cc25497a9a2e25bca97fd51d10e6038c97f57a78e3e1d8a59cd39108692cae1dd8444964f2c9c59c8b2a964f11b459357a5869a19a48a3876310e6) (ReplayFast.packedGroup 6 0x393610483088b3739342cd821f1d32531c643cc87045631fa74cc59b043e16ac6468e7b807a567a72ec03f277d166e2cd8e4d9cd2088c7224ddd899a1c424f7c407021225f2147c37904160a3a4f5c9eb1c6208b472e49eb844e088c71b459b843e4d8c75089ef0dea27ac1138ddd32223a242d58e99008e50540e08e9103b207c4100859b1c9a39ecc8b4e9993d6089c6ee9911043e3764c918e989bbb27ac4f793631d42087c2c68ddd0b5660f4759988d0e253ace2d5874b0cbe3a762c086d69bbb08ac37a8ea1004e01ac10f8e9b1bba16bcc1e988d29b6594c754991903b207c42c98e510b6e014c2f0945900f137761158de11d423a6cc838eb28b1b087c2c649eba6c63a8410f89eb0b1b5054806858d0b564e7a4f5ce9d1cb637749b18ea11cbe27bc37a8027043e374c0ab94d1321627ac73354d19d42397c73298850b2e6234a6d81d903e259aa74ecddd043e07f41bc82849bbb087cc88992326c63a8472f8ddd1cce166cc8885ab13de1bd410f8e9d008e07040ec81f10402391c7318e7b8b6e0f34a9a4dddb222087cb3049efa6c6087ca6889ef1bba39ec7339661a82a648c74ecdd31d336474c8a4e7b93de4d8ca688ea11cbe16ac73d8e5b03fa5a0cc838dd29cf7087ca6889ef3242398c37b991a9bbb3a8472f99211cc616ac806983d2cc2374c72d8e670906055c37b89f693df087ca6899210b564d8c75082273052647c7448e9d1d324034c1e8ddd1cf6055c37b89eeb24707f4a6256618b565982c8fc21f29a216ac9b1900d323d54d6aa195350bc1647ec8f8de6b2431a8c10095d893df27bc059893cb23f089c2d599071d2260f4742991d82ae640a4f5c483129e02cc4f558859cca374c7338e5b1cbe055c206848313d54e7e10f988d004e011c9cf81bd03b207c4b35822b1d523a6cc8c8e510b6e014c2f0882d10621f8c3c28391016601dab35ce651cc6397c72397ef079a16dcc425363a6c659aca6898298b5e087cb308e69044e3a4ab35c5af043e13bc36481c5037e623400694a503fa1444289966b0e321ba4842832cacd70d0c1b88719065e1ba486556618e96598432f5363843e60a4b35991126c6646e4aa80b3150d4d8e277967f093e419c0259363322707f4389566bb052644cb358954b2333aa41e68e9aacd7087c277966b0a7e087ca6885ab0cba60f49f5566bad1659ac8b95829a73e60a4c89c1091d4d4e7e10f9913273d645e73182271d19645672d82271ced4e7e023900d0b4a16ac0de81fd273d644e023821f0456399c80685a5037a398c0fe9912b053087cc1494d0b2271bdc72d539f9d664e7c7545911b22239941138e8eb22308cc1158e5cb05360a40fe8201321f3ae475786f71d0d60a637a9067093e13b4c148e9f1d5e3a9c1e6840712f9643635c8956b21716ac3a594db0cba197c0ec86890b02598436b86f50bfe12047318593079a0e4cbb4856ab213160432f59078906253c0598a80b20b087c06a5903926a02cc4d64f919f2246f2c80d067093d63fe0cb914ab1fb0d2cbdf58fba04646c2c7cc4f1278a4eb29e3c4f50dd20bec9e358f78b3a0e4c9e1d3c3037563a62768090890f63a424354a78096529ac7ad2e109a562861a598a0b1e70ecc22c8438a5cf19b497358f18cda4ce699c9286b0c71414c3150778dca41dac77d74b06d949e626d86b70dba49e2c76c53f08f2127436495130ea2012484c93beb1d706841d858e9900e1fec9d158e78dca4d62c72c19b0cc14d2e0b78526a6530c84994415d85e64d2c0ae58e389d640aac70c0390116637e00980d0b1bb14e421258db8c0662eac6cc53b03324752c6bc4f3033215a2b5cc71f2d71635629f8526b1a719b475b58d18a821954c2458cf81c24ceac66c0dd2e51632e192832b02e2432ac64d4210ab918861a4963c8803188420058c78a5e482ca3b56b18f465ac23cdc79b0fb5631625496f2b187168c38858c18ade16e436b8710aa9f14b4227954eb17f148c289839b01921092c5ec3f7206e0ed4212811307d162ee27a83eeb17316bcb418325290a1aac8459800b16f16bcb4158b5836a06c416a58b394620d34500914b14395fb62c997ecb16305bc397835f06553cbe26384bb099e1304a07820d07ba1822796c20b0c113af67b1825d1e5d06de0db8ebd03ca3cb20dbc1b703d63cb2c55d8ab1b7562be6748ff9079a3f8ac56c6dd0ec962ae63183cd1b6932ae7ac83cd195562a679982691b816176334985d0ee9629e2cf8656b14b3f147a998a384be3c92896c5330d6e44b2c50c71f066e475c98a589faf5e149a9bec6bb05da4df2c4ec5d70d314d3635c934c881f0d149ac43d1881e1a2c1e856eb81c25baa5acc6bf16b16266ad59898b13702a407c506ba0d602f2b8ec3cd2a5157762b7971c9333266435d894e967b57745a286bf1679626648f86bf125d302e26989c11815497636e91cea1cb175c17a925c9f7f182430386e921c913e67df84f91f621a2c7d94fbf9f6a3eec3488fbeb12f048408b818ab12b13bc29f9852b1273e4c77881db1e491cae350872ab12305b40c557e781aa15048085665acca3feab4bcfc70dee3ef2a6cc72329b120a6bf388292d2d3b4615d8ed0b11f0a9476c4f779eee0a7c15a8ed29eef3b741548f76b11b08048cf588b869e402ac44d5230ea5621e1a980fcac67008c85496328ce3))) (q (ReplayFast.packedGroup 6 0x208c1a8833d031e0e04194876f06554ce622d86672671578e0778a3aaae70d148945537a29628caa87c8710ffe4e8aa79c72931d9483e39486c90ea902a60548a32a37b0db490791bca92f5ac40b040a9815251068ee8a468a031c8c2805081a102423404453e38766115c333949726553e4603785d508e246d442a88570fe21e947c84e7980de391a054c0a91349342e29d909a8f3f408cc6640a9948a02a43cf8d0b06924ac451e97151405342e522921f1485320652194d114811e7e5228a351902056c68597cf069a290c36e95e3109a1e7c17684e9244639e437e4c818cc23204a2040a9815230766848a3481530d948a581970516452c0cb83490a761534394835b23e205bc60e852701524f8c1958f5706620d241b2836b050a1f4c8ab94d114860bccc568f9504be07d479354d189e652e637485ff05f61c628a6c6831d4938be2918422960763f48a6477b8766113433596a10ef64a7a57fc0db23e12b169c28e2f146a4b2c58192152df22b148a58afea94f475c3b154058dba1d9a717ca3706ca38ba8d1d1a30ad14fa60cb92ca9c8f0b9472353d585ca04dc91151c589e6471c2fe915b0a6e1c4c26691c4a34b139c8d2537586c259229b7c0df08b20ecc0a4937523794d7625e8768a61f1adcb4c5273a94a204a917c4e700de4dba8e2c3e7317616b49f451278042004409d9674a1df1ba42694327864e0cba867c5412809429e2888628a00f1b9c2f387189d5b1c94853943a9cff39ac8e28e769ce300ec9ae4e67813a401a72fc33d30dd39662408c809cab00b4bf64155802e00840aa95da887301bc1d980e108b2043c917843892ff1b944bf93d50ed5392e164955a9c9300ec0a04e47826e449a717d385238e14dc0ad4dd18a7a543a6bfd5130d9214fc866930e8edf4a5cc4445c783a2556c2e3876e9a331684367857b0c153446a6294db0ea5343eb14916a9a1706645014d098332452a683d4db294e06f2645c4e300da1174070810f0f2a1e643fd88212971321e2059064990b14fc3919272990304dc51e4c7d8b3e1a7432c4c598c2e53ca61fd80301f520ae02290ce8eff168c9bd456b8d221bdc1e781ed0ad500966888e45004a163474f439382ae00a403c4025872608ac688821f1a1200943bf8e4503fa62348488d148eff34447228025072608ac10f81ad1a2a39fc02188131d5a1dfc3b9829f1ce11dfe10f804310263ab473f82b71bbd06b610f988c804b34241c9822b1a22087c01283c1079a0f24415877f035a07f484881bd007a30fa0d6cd0518f60de40d6966a905720ac6828c7b035a010406793b11a7635f412e8c7c9057011cc418c3f035a4c94067477f804a0f346848d110efe373cc418c6c8eff34447228025079a3424315877f1056620c15b8c809057620c64541ad823e3212012c0251a120e4c877838b0c5606b48488426835b08ac10f909118b2343c1b88285035a341c2db825d19da046c61f802d03ca20aa0d6cc591a1e06b467682651a321714ab981d2835b17341c5955902360b2461f83eb1a2606b46854c5984b6098c1308d071a3254bc67641ad83da54da069c11f01a900961c9822b1a22087c0698025005a31f40d68d0518f6047c9d8825d1af906b663e822b03fe097462c40d381a616dc1c9822b043e06b40fe81f11c96341c02188131caa0adc14f8dd11c921dce096813a835b34441c9822b01a635fc2db8c7d00a2026c0ec8597035a341471781f5190e1dccc218e3a8ee70e0c3f087e90ee61e1c093807902ae42fc6e74d7f9c8a16dc10f81f11a0e391c6bf40d39cce39640ec8597072608ac10f90ef03e2397c6838d7f0bc2010c04e8117105a034c3f194d0a1df34447224e6783b2165c1c9822b1a22087c12e8e67105a20c43f187850722100c63e805100ee040487781f101aa3412877c0d51a0d399e0ec8597043e17847228e5f83fa07c47258d070dee010c4098e5498fb397c63e81f118f5397e0fb81ff1c5d39660ec83930456344412e882b18b207fc7224c59843e31ec61f8c591c8f010c12b482b9c8e54d44154e478b2e177c31a97ed2a6a1f82684c39304523a4a2c6c21f25590e4e6888e31043e0e4c9568e5e872718ac6888e31310a39640ec81fd0402398c2c781f11c8e16dc63f83cd0716396c10f877f1cce43bc37b80470b1a1784684882d0fc60e4a72ccd111c62087c72c988d1cc539666888e31043e4094c428c7f1a2238c410f90671cbe374ca648d092fde1f8484781bd001a536c0df8e670ae643bc1558e59052e0b0c72381ab80a616dc0f281aaa1df374c15b8e5a872700b41e683932fda12042018143003243bac83c03d037962166888e313053087ca63566b84120a12b30c0590111567e04595438026033aa68c403072146a60fc91a89d53082c385830884af027412b4d11844a39a2643ce35044a396a3bfc21f29b650542d7881327ba0764012804b007a3444643988d03e207f4a6899191d52594c72885b700a601e43bf9535a11e550aa68c22b1ba6397c7318e5b1c8e0f34bf7815700a64e7e3f4878700f134460ec821f19fa345c6888c3f311a07c40fe85971a2a341c68583cd0b6e014c0ab878180f21e043c387e30fa20e4431a85dea6c764446868d090452345a84ece311c7e08a471b501f89063a7a759ceb3045e407a759ce6504423a3a74cc6a32139) (q (ReplayFast.packedGroup 6 0x199c3ae834910fe157447f881b23e2036c99d487f8aaa14a427e852f27ce246a3b8c195229623fa2a3c87711ae151c3b8887f116e245c22d888929462474b6588fe90ff235c43b854710fe222ca5196cb14a9222e45b844f0ee221fc444892c90ff22dc227852d0ee258b42ae487d889e22223b8c0210022005c00e88e70b0615f447988b711de1dc44758681089e5b2c47c887f0cce23c4943881b0ff621f23b8c5830afa23cc45b844f224619f4c6e88f88a8f21dc46b88b727f224342a387711116446c33688f8911722dc46b887727f224342a3911b27f2223426f888b2c72206c3fd951a9117222448e4771911623b426f974f11121dc2476d3f922362236444891291174fe44454547a7f2243445b86630a8e222e477974f11d9151e9fc85471216137c48688b70b0615f43b8875d0d0d1dc648e86e50e5e52da2a3d3f9121a22dc33193f92e9e22aa1e8c4df27461fecc95417790ee235c45b887b11160f443b880e102ee198c45b845d0a8e1b949ac83452f9a23bc47b9457272260322a3c663116e11740bc88ef11ee23e438f888c82ef11740bb88f7223622244994177925605dc88d88f882ef14bc22e911b123a36149aa89052802244c26f854702ee4e3a6c2c45d12120d1c9aa492b88ba222438f845d11de19b4446c52d07ea53f4c3c875f1036129c2ac477187a2005c00e80f710f622dc1c2845d27f2225c06f8db51b0a0e14a8985550346448c444892287a322dc43d845d070a0e1c3b88735111a037c47788f311e264b41e8928711f223b4410866709ea0f9c42193e4911b005c00e80f7116e540443d4771802e007407b88b710f611742c185750cae2234372872f01c236f449588f3122e14b43b8492b88ba24ac9aa8179068a5afa495c8ef0c6223da446c5750b06195c00b801d01ee22dc22e888d12564a246e080df11e5540622e8dc0a71b1554772c8813249222e46b941711c6235c4458877070a544cc0c887b116e11742ae881b2b2a633a445c8d710ee222cca68902925724cc772892a91cb180c044488d922e3b9448e488b916e21eca0b994d11fe241422e852f0aba5ae440d488981c619b41a6975702f922060d3914a90ff14b4a80487da71a12bc310487791ae5ca447283853296222ca89894f10ee21f445b80e310fe220489197d9111a2224c78487f91ca21dc43e88b7070a652c4459513129e21fcbde888c90ff23948ee887eb297005c472801d10ee03dc43e8555116e038cbd5888d3296362a43bc8e5071211ecad7888b10ee138cb79881d0bc648acc69894eb297448c0d1572991ae239400b9729003a652cc92594fb1da6492b94c8e50aaa22dc00e801701ee067c44b918381be362a701c0e32e51239647285552306649c45b8e0311c6157440d866d069a5efa8c1d183112d634e1c28011004204ecae2c53d2b1923963979183116e0e142c1801d0afa005c8ee939703ae1a0407f98370d3e109c09088e501c6362a472c01d0b06087447280251b0d460e45b85830afa460ca0b86872296634c48251838b0615f4ae2994f0dca1a048c1594fab8a22dc2c1857d0cfa238c70188cf31bb199c7f955c5832a229ca0b8385306e0e2423d95af116e5714213862b0aaa649c46f8e03113e238cbee871f066e2002ae2c0110042007400b811523e25712728c385071263726c3ce651ca2097408b8d86b27b1a04c9e546782de519aca6c01d002e652e07c91f0b293066ca1e59479036602aca2d28f2d2622aca6e84571fd9650e0718dccb283032c32c593f870a0e24b0ec53d0849553e276853f070a0044010813b09352496229961c9237249448d954f126564f63358d889113117422d8888a4ab1adc92a43d188b64a1c40f9247103a1fdc29584df07660fd41c683d12e9d64ee7868d7104463dc2c9cc38525623f6c1c688beb26f065ca1e4bef844a2fbac1bc0cb306d4e7622683f507664e72c9ac1970cc164ceac194152b4d64c62aa81a0a4ab1cf489a9254aee70e141c384f12ee564be1c280110712007429c902b251e13ac9d084230c9a033ac18c36121ae0544c1845e589ae1792772c8b70b0615f434486670cfa3fca701c45508b622ac9fc88ce9bdb3b94701829f055237b2c96d4a3273164ae40d9638ab2b19b445b4d1dab2a3472768ced932563b447bb592b9db20ac47bb48f5856639aa478c3850022008400e801711e2544c47a5927918e14bcc935929920e066c44259278a56647ac92c0110042007400b95c4b2431fc41e9591f870a0044010801d002e571ca8988deb2330d8494859158a764f9ac0ac6e930294f9e39493e6b223137419a9132abb70d2498a55a389de1ba4aed4155a3ba4d7c0aa53e78aa605bc9f34ee59c06568c14e82a71dc960562a684f32bb5427617c8e5e840f081cc0a4eb39d6642720c7c195031d63b637498ecb2170e1400880210276560ac76c55302a2576ac66c51d0a2e134a699cd1f1a6608946a3559d8a265672a70c72929c14d4e1769352b15b0914a6d58898a7e45ca917c149245d621619e833b0cb961be2d08fbeafdb13cc38857cf8b5e5f4ab7cc2351cf5080e101962ead6300cc05e55b1ac5e1c423f5c0092b6110d61d9838d07ea0f4c3f584349aff35fc1c29512aceb5bcc25392dc9aff13bc6bf566ba83608742c08296ac5303bc341476f8a8247b20c7c16f0e52) (ReplayFast.packedGroup 6 0x470cc794d8580724ec260ac73127292d66a6d990093271674a3581ba92671664804492d925650d4c3e492b8062102c08280b8924f0a9c1558f109247330c0ee8ee6923715c474e4917a9aa37da489c44f132524460d9800b003a029c1f848f59f0a388414e8f9e91e71ae45ac48bf9d46103474b48b78b32549a449cd671fe208c47814889854e23d23c9c7930f1121f675b8d8b08623a9a43bceb71d4e1a3475a455d869244fa209c0e32dc10dd61a692fe82ef3fb47f8868b1fe503fe2c185750ab903de2098177070a237c43b88c701ee1acc35b95a7117d03de07b88b702ee224c07f8877118e038c45988ab089a0ecc4488149263a202cb6a9127117d03de43e8877118e03fc459841311be224c0ba81770dea22dc2c1801d0aea005c1ba88cf0cae486c31880f710f6037c6e54877912205dc27088b701fe22cc20988df2c72207c40a844f0a6a224c1c2801100420e1c00e8017029221dc44488ab12224acc44d82f5202601ac1f483eb09da23ca488c8b309c258e440d87fb2bea233a444c44f111121de2aa889302ea22dc00e8017122103fe4498175116e007400b887701fe244607b887b033e460a07fc41311be21dc463817711265c0440f87a3102a22440a484e1116e0e140088021003a005c07f845b08aa233c45592b311360bd4b028161026601ac87e83eb11e7571c2e686b70df503fe4498175116e007400b80ff01c63702444c8df2e02206c3fd905b1122052488c487790fa05dc43b88cf0dea651445b487d914e104c449817711be23bcc2f88e28827224c45b888911e6104c48888a7310e231c43e88e29223564c459441391e614ec20988e7a136229a209c73511126134054923f2b261ca429d88f3116e229c459833d2316239c3ab990b0d6618ac209490d8a76242e0ce91d491e722dc44488f3247e564c45988ab089a64e2479c01d112605d400b80ff06ca05dc45b98eb06ca05d4c304889919e23ccc43889302ea22240bb85830762005c00e80f7116e15f443d80df327923ce44485830afa19f44498175116e007400b80ff2b3623ca472c4bd2541222647788cf116e05dc44988e5111224342c1857d0cfa242c33388e29217244449381750dea242c37a969328f6244a488c6dd06965144439911501c605f2486c8e5114d242e90d819c9213477452a4889911223bc4714889912622dc44488ce91cb160c2be98870cfa233c47188b70cce224c0ba801d002e650c08e80f69113116c444489391ca224c463490781c236ba472c897003a005cc92914b11ca47c2481c4bf0ad123e680188f91fc523ee268935e91cb065c07c47fd8ffa21bc9f14893912e224c47d819511c92406b4a813b094123ee1a8801d002e44a407c916902ee1bd447d8901031e56ac45b85830afa4d7c14186872b36400a480c5870aea063c36748fb904612fc48283850022008409d9695093d2396ca688a29127225c45388ef11c623ec4828177116e2404276889310365c0446f4893870a0e1c8ab938d1126452c47291f09127224c481490191f624140bb890111fa2442482c53f27cd240645b933d02ed23f61a4930691f723bc0bb86f5116e00442c18587004200742be8575002e23ec36788e311be23f4ae347658cda0d243b248fd8d6e1a1c336900291f7229c1c4847b2b5e23bc47188b302ee1b7431088b691f3120c71548f1834e44a2477d1dd1145239608c83e8912719b4996487f869244b243bc539213664ba1bac4f1070a00441c38017270a5dcc1f4819b011105de0bb8375112d157692c99411ca10dd646b887709e615342ae837510fe2424372815490ff0dd446b912311c50dd62ae887702ee235c45b8583003a15f400b875d10fe14e444988e511de03dc47883750cfa19b40718dbe91e314dc29d85870aea1b5c9f8437591ae21fc44988f106ea21dc29b853b0a26144447d837711f123ee0088021027a161c2ba833b038a1b5c14b8dec91f3160c00e970b06550dd62c3802105f20dd41bd88f7852e477a478c01d11de005c0bb80f70eba22dc33688b711e223ce0718d8891e3160c2be868691df21dc46b889311db066c96548eb83364e12472c4f3070a00441c380172596066c47583e711ca0fa2475c8e73252116448548e788a6113444148938aba229a43fc8d7243a21da2aec87f11ae21dc45188b711261a242ae88e291270e14008801723ba224c496925727f2534448e891311f6023c22680732562248c669487f91ae21dc43f921f11bd21fe43b88d7114622dc38f834b302a051c97f455d91ae160c2be86e50d025fc20bbc1770aba239c43f836511022402473c8d7111b13ccca7487f8aba235c43b887f09e663b447e487f803a005c07c94668abb235c9f4887f02ee157243fc19710ef05dc463455da29624022a3c539032e41220bbc8d7116e0e14008802110ee05dc2a3855d089e21fc44693f9282e239cc7684ef0276224c491958b1c35239ea0b8904911b1574a0b88b7125a113c335974f122613d4c76890490ff235c43b81770a8e157445b844f0a5a19b43b886212c7a0d1443f80db11174cec60a487fa3e244a40ca88fc8ee3113c29684a7095e15649c8929e8abb157445b845b121a4fe448b455d8aba505c48e455d916e157448b93f9121621fc3b8890690ff540c40d87fb22ae19b41a497372a39157645b8771120e))))) (q (q (q (ReplayFast.packedGroup 6 0x5de62708558adab0fdca8852738a7e4ab49399888ace314fc25054a1a4e645caa27c6e9221e0b72a25d8272daa37daa10c019001a033a9e5c03b02754c862f39116a3335fdc888d111056a0adc6fb51119c220afc77350a583720ba47734e7f8b5e4f7273ec56f264139de1be8eb491cb23948884ab980de2ae2737c3510701378e23993cb2029378623994212029377e6f08de30d16377a736d02322d52bee0b7832a92d362a47f9495b92d20d3c1b8895b04e22bf47368afb289e25b2736cafd311650742b9968315792bf67378e771cda2bf415682b11c6662dc7394e7785360a7c14c829d1d2238dcc5b8dd89cdf39dc7358e7f05460a946eb98b71d092bf67358e6d055e375257dc96d2c5e2afa572c57b21492b0eaff8669107a1a5a560c32528960caa55fcabf1cee38dc1598dd8957f2afc71a82b91bad2afe15682af1b9d2af68cc8abd05760ac471a4abd9d0a0ab47214ab78e521504bbc49719c7639f414d8e6e92d3256c19d838092b7256c965895b04e259c4330923123e662ca4add67106f209dc13c827112d20b845728ab705f2256c57e8afb328a25c255dc4ed2d99256e1a68abf12b626f45608abd0cd2581c23994a122b2650455d862b15861acc29f902895cb4774891830492d309dc13c8271229629544b48ae5328b11cc75359438a7a13bc8b952e781c24b9aad9c72f2b654abe23392aeb2831b742709423239713f48e553fb832e447a92fc5330e3e0bcc36e86b724be4feac9ec36b0fa61f6c8ab91712ce9475e1a491d725bd64c66a08edb04463d128e9c29b053e3c428e7c21d27c205cc293448b8d76473c8e9848a925b08c4496592d9a6608ac1188ec4a66b130c99a527b89ea1b9493d592b85fa1d0c389539386be4e4aaabc68b2aad64a62cb80330721649605380f8b20316540f59008b1ef26cc23389b4b1e3014c0ee8076aabf15bcaaf58dd89a604745e058cf8d821ac2c61c541085151e608b9478b11f13bc1d64beb83660c6c5f54e65804a345c73282231c7d618629e91ecb0bf13bc269585d8a7a4a02c23c5a5040218220c4c05f0311610e2d282010c0d2d962a0842493f713d41f448bf917e344a129c5ab04a640321e1cb650786135c26e89faab2b5654306535b80124d6ab6acee7053a3b6a64fd6d5193d072e0e582dca64b002c99257ed89de5fb43658710b02b096c72b472d86ae1cb2899c4dd2265604e09b8a62b01b0bb409b86bb1c1d5d0e17c974322255fb62d185a122e51cb617c872caf9b168c21157bd801a0232bd4d5f30e7d5e6e0d08e92aee709a4792575d866a3eaaba7c6e509e656dcba1c5a10e315cde3698fc6adab5b547905729826e26ca870c4eb21c153ee36594faae17011cc094f2384ba09947915649aa5e5922b70c5ab0b4e20a2a1fd43f0cb95b560f58ebaa68b0fdc9a29280ab2f565c96e56bf85620abc41956b9ae1e02fab52c50d0a3a1d5ab4acba31862120c60f5693836611f423d861d0b56162a613c2c32ab507ce0f98e4a984b309439b8c26ad1f061c08c819cac87055c5b8563da0fa02e2b16d0753071581608c965a840b0814c0955f788f211fc28155ab85820caaad2c03f2bc956862ca81df0b6e177aacdc3c101214f5e2dc93d6ab2b168c1f455918a1a12dc2b0558f8242069a9ebc47d08f6167c9eb55698d3e554630b8680a9fb07dcaa84be98e9653f25eac47908fe39225e3cbe917aa08a45e34be9845e08845f4556188f211fca61552d973a055c5b6551b896e590a23ac10708e9540e29e842888eb101423a5501a0f662dc8b9537989ba4de289dc335227553f62d397f4a9bf15bc2b8867e969711bc2398b4aa9ab005c00e80f4a96f097c7a154a3afa2405a5a4cb4908d6119c4c04b4992fa11cc5a4547b88ca5832a35c50f0885519e3698828a46748cc6af8fdb08163f824f7c3cb13dd10f62a784c1087a149aa2ec51b088548ce9198ff1080e35c2919c405081a359a7bbc0a701e93b6640a87a3246538562328cd29beb0db48828762905320a46fa952d1bde0ad470a4b3f965a0e3459f4ed19da23ddc76c5451921a068a768d88f1da1437e33f90f521bd37d6414952d055a0ac46fa544786ee04740c3819c80f3558403c53e78a7214eca8b53e58dd21b941b1431d863e0c72402c027021201da23ad2f5079641a44028474a7a704b409e53a38792264a400c55f0a5e20029cac24d05154e4e0b793d2932f03744cb5391869661729c7c3a7276e630a9c6d7a910e5456629784e122b24cb29aac6b72da9336e1e68cda8f530d2c3d450ad89a242b203dc02d00f5264e01b8992a67b05d4c98531d806e63da97fc4eb308d459eac99166a5eb165cc2152b381be5f32893c541224d179629685e4872b16741ca44ab848212aa94fc6e52fd931f630b8c7c8e0b044cb47467187fa19c20fdc1fb2ad11a9e3538704a0270e248094e978e623a5a92cd5a101ed486ead280f6887f146c21f4203807a080a8fbc2472b1d095612a94de8c4f02b4313486b8a7a21aa8e1d59101ed460e41d857921a945a633c975c839b62d40e6513f8a6a4bd2894c0e12bed01f6228807ca24f0cf4a2e511989d247da813c4e3204d11de0708476a0af05cc82b48518c262142809d79b01ed3e1626f96a49d3b138c9114e978dda5d0a710c2e7272536d629d9446872b00dc1ca4d898ebe) (q (ReplayFast.packedGroup 6 0x47ba3d3c7a70fe5342675a824f1a352b0e31a8a448f675f44bfd4545a79e217a0c7c18f0a8a342452845459362063c2a28a81141e05243d98ac3247e0a0c539894f08ca621cc268aa1147a02cc8b5905d2c2d2b0e0c787b30a76283c54d8ac3129e508c8e38a729587063c68587b39362283c0a48a9f15860a0c4a79761154245ac3d988752d4e2a749c4940114a13bb636e8eed2d4d2b0e2a28a8115364fdc4a7846b141e2a7c3188ac315425d860c791e314a1508e2a28a8108d626c40a4818f2ec21e54528905b23c645ac55053f7953e15145408a9b0c62063c0cd827704fa19749c28a27031e066c54d8545150229cc23185d9259618347f35389929e26c42a28a8114e601bc232827f01223372571c3b70d0d200600498de8e7f1b94a849584831f1cfc4d88a990a8a2a044008ae3031e253cbfd88270f3a29441a891f102a20be437480db05ba4374adc871909ea29ca571c8010e7e621c550833d13622a642718545141e2b8c40d8a5122ae0d3c17c93f7069a2a6c8a391b09003294439f8729067a20041a8816f0656621c5508a9d0dba15145408a990a5a26c48a591f1032a029c09f894f05da11a4a1186b327121d4c325863b04394e262a28a810a5a11a4c438aa10dba0bb4a1186b3067a2a6cbb38a270efa20a4a7c875290031cfcc4393888e7f26c454c88010e7e29441a884e30a8a47c40a88ae3330e0be4374987732fe0b7239fca5113622a64271854515c6207489a8801153e2a04296834f23ba2a8438f98d505f24fdc198833b0e7e18dc51e538995424e2454c480194a22a642a28a811362138c54d94af103a44d454f863108ce14b409f998722460be4550871f0e722004bda82bd1c15661e40f8815153e661c54e58d5941e2a648ee98d51541460e1a88729067a05bc19591f102a20be4374827923054ffe17493feb33314842918328b32f143c2908754b32b1c4c37186d6b307433c86698a8a86350c44114eed90de205488c4545b30650f4cc1854524ae2a722a2c545067a660c29c87290eae18fcc688eed0a9a294437a833d0e521d541a786d508fa0a4c8e783248a8b660c29c8545243a2a72cc9c3530e5e1dacbb8c4bd2055151652899830336253c201854523c626c4550977124922a7acc8c85f331f455cb53598d8b721c62cc5c79f256d660e201854515312c7e8ee8b1eb0cb0ddc7d5577195320664507537fb3064dfaaf0c5110a4210928c1d18305b951a636e9766956f5d2caf0435786ae639a323c63d0c8d27c619f8ab68a8b2a0452889b113e2298c2a28a9d28d20bcc271985906922a6cba593bd260e0da49ed8a9f06621acc2a08649205115164f88a631362151454f9771066a6194a0b8aa0aee326c42a28a9f141e5dc4a34454593e215548ee85453313452c8f892ef823a069a2a2caa11362298c2718a0f02920d2c2a28a6305ca0da419998d1147927c64d884e325de2a744f88a9f2de6207c40a9987a8d256b636e9118a8d3477455049f1a5de2a741a789b109c615048f087292fb20cf45508a9b28d205bc8a591f1032a0cac4a780a705da405440f881527b61acc8148ab713e151a697791e115424e26c6a8a0ea5df0d3c4d885550dd20be4a34998702a2452c8f89267032a0b744a784e3153e448c55096f31042210c413879d1036036ccbf8a9b08e656b49c4919b021e29cc54685cd25dd661e2aa9123154251a454f89b1141e5dc627196f31036416c1a697ab2f7e5e5cbb88a8ca8d30d3c2a08729067a449cca08eed0c7e661c0b7946923e1661e1a782f91cbe0cf48918aa1141e067c13e9870b30b48842599766b307149486b52ef80d64bbacc0c66d08b64ceacbfc2f904fe615641d90dd0ade4fd438953f7a7ee0e0291bc0c3246d4ece26292f6a66b0d34c2a51b789fa4eca47dc8fb236d493639791aea34706648d152238c663ad28d7c16f0aa60d7c9af933520591af6334924c8d6b05241a5871f2fc21ad435e82e50fa61f543eb91452212416cc7e91350f46129c370816702d25e5cbd891af2446184402880290eed65f6254911522d565ee1a487629a9f65ec6a78eeb046634926a7c22f0462353acbdcd691e0a08b47dc59798c4e0c72b45c35524c55406a5295012c5e5a2ac4dc53923d94f0e03184c10a4e10f4c4d534ba7860e52357c553052e5ebc357934ab2ef1aacc11597581de47c2cb9c2e505c6268ac09d813135165c66668ef103d63ef2cb7cd551f8608ac7a9596da22e1d4acb5d0cb28952b8ec0c855a93872b8c17289c293a70ba44e9592d90220fdccb249cb9c420b9417189ca9a6764b47a48d3304463b828e9ce2113b53dee8e98f7b1db60ad47c559699d720afc6f351d3a3a63b9c1548fa8a4fb19143249513231e012493e93beb2cf58dc4098752b2cb002400980d6a8b7014c2db945ab2c712ec25e85cab2c31ca4196594b8712652acafc513065965761c38389088603dacadc57b0bce1b52cacc6230d0d655ecaa84429bbb12ec6ee5955a63e4f842225953a8320702ca8c7250b15653e170944ab29b1c2c30547258a7e1c943628754b2970e1c22280f6b28b4c9400c800b0a7e521cb3884ed277d650619e8914b1ab2a74b7b89b09793006c5e458a98a42544492558898032003406b4e43856e390ac13c56f0ae21a1abfbc47931a91ac63a587470d624902740c0251d01) (ReplayFast.packedGroup 6 0x68dc4835a3d9f8a36bcd1dc2651ea52bd612a997092df2604039896e93cf01bc57a493b927601c44f35a399282268c512936f144168de07d8daf346b0374071894c920f283449f80fb120d68ce5058a09071a283ad18ca13142a17545045a2fb026385ad16c2651b5d68ae557866b152d68a6545838d14f9689e1118d54b44b55247925a2392b202cc5455a21947e2a0c4a880d501663552d0fca690d6e298ad0ec65d160e3f0ad0dc5352ec1686652f8a6b14ce298c52e8631071a685e7e196c91f5d685629a97b0b41f07e4792589383363a4ab6cc66912b12d9e33489ba960f2c1c5208a850c6e2ab2583cb07015218d45444b078c662c1a582cf931de2624c0f3954919992b0e5828b6715862d72584caa72db22a0a582da0f161218c458259bb8ae6160432c52558dba1c7c92a4b45968a0ec4567587988a261e298dc06f09ce491c3d1931a9d1f04847494e379d1e66ec71b5a13843e0a2ad08cd431dba08c47c7559f8072567ad07c6330c6e2d6ace3d725338d683638f9132b41713cc0a898ff23dd6826958813eb21315ccc845865b0ca3a4ab95c3f72e5647b2989c34d2626380a8cbcd55232e385a4ffc6bf13f227fad03c65b0c364eb2cedc6371ae1465ea1094c2829b522ca43814d30ed2bae23c99da92e7199c8cb496b95d625ac039897295d701bc0368aeaa1db3e4425990ecb3cb4104cf25a05832a452a90cd35b2431680e1bf8e92a6374c6c8d259cb88f2672ad00c129290d1bb6376829324cd67fe7d784051f6d5706336845301c25702cfed2b1031d072e37981cab3f7054cb114adb868e0d2456d59f9a0fa60e2cfbd067084d67d60d18e86b3e703dccf8c0ef3295532e06a853d299567a600599e8b33f667c47d531593aa0e344eb479f8f3e4c52cf7d4df26894f8e22b85d527c567b67ed93a91acd122626d86b709114416bf99105337167ae0cb88faaddb5bb41b759e987f64e82b72c64708451bf6b7286fcb3af675c3d759e7afe60d248a153e38cce1a6441e87fb22ae4f8acf2d40d065527f6c7f8a54921324244fe59e38baa3e8acf0c3491ab139c673892fea193077486456eb88be5baaa40d95d290141c6061907093970d944e5595b8ade656aaabc58f2aad11d60168474b3bf04549d857438dd25d0a496c09712592d668128b58925708c449550ad898a42b2c07c1e5301d662e397998ab20300acc805929881a64a26c2c1131b09471692b91c4b2470924c9152f5805a4bd2531c18f14c510fe28a843e8cdf19cc337867701ee162aceed3990cde19ccc0380f7222d62563649894b0831c2cc2040d9aac20362495c097125505562a881549d5b3ab43a941b780d606da9bec13726f948be22c922eb3b740443d859d982e60fec8d559d78ffe4c12a02c2f32809633e956993295ab03740708ad4aa1f19b4a87876491171174336888aa60b0fd4982586ba38661aa94cc6cd2051468636491a0a2cb1b9494c86c322c95abeb5795e6a2cb459488d57f9a0820c9c2c5527da152216a8f5d5130d920e148d0c4ef240a14fc8d0849d24fa1ca48f54e9d85ca3a72bf6d513070a1274364853f09de1b9494893990e465fe4bf687110eaa185c88e830b319e15242c5529989de1b2c2f887108c5318a4beb850f253245f2ad1c0f70a9e568aceac14905ca4422982c44d26095bf633b911aa89b0c94a26832aa9e70d1cb7e53df893a642ca79508188f24202810d81f20411e6e9ef879b06dd674e1a48cd0a3df05bc2a991eeb3a30d24c9e59cf8d661c42ce6c677272d47be37491eeb39743dc42dc47910d614f4820885aae3f47b43999041231e5c7a908c6e905f643fa3b8d14506d212cc25392108c4319b43b88620a11311e4b929088a9e7152424cc49d0d9214fc23c855302de1ca4a7987550ea20cfc843927d0931672602583eaabf71144afd57678c625d9aa79c55302de53cace3d0870cb1671625f818ab38762fc2b1443589b2113421a57858a725e128cac513232967061a39866b37f0c3418882d8b37b0cfc14259bb84623432cdcc34906d547fe17791feb0c70d2433698630ec966de83c8426a3df47bc8f85863b0c61d8acdac4d7202e209c3ee834906da5afcc3351798a8245e29a0d539084e10a41cc9340a68b14e49a2585789a643dcc2b59b38faa0dbacd8c71f3221122693284889c330d2470c59af84be39a2cd6c66906921c7ca5359ab8cd20d24a5355398ca654e2c6fd8df257566a612d8d30b34f01bc22c8cdcac37120439a86bf2c35669629c9280a4170b9490559a3a0420a5acd0c8fb034e667e08e999aab131bc41b095889d23376474484831d2166761af902cb3374d7c1af84d125ed662e1af816f065d661e01c8d3b01a165fe0d38e86ad87038c22a96c2b1bf19dc07b5137a26e5bcac6ad5090a761b1c3a857b58af65ed28c2d185272d62fe289818ab09f505cbe8c19d25955ed62c08680af5303bcbb75771879e516a976c3f501c64bb42589356aecf119c34b57618c625ea2b0bc735309a02a2a3fc67701de51faa11c06f08b2043a968c66d08a64b42085c2ef00da0dbc3cd810aa5a34b4499653f7869a662a8d7c7290a760d7c8df9771235d465e2289456886f19ac22f80e10d2e10dc086862b232d4f3e8ab855ca7130d24c2747f388e21ff492387f2a3df4f0c269505db17e42a23f9c4e900de))) (q (ReplayFast.packedGroup 6 0x48c08d811f0ad247546d78d55097612fc2878acb088a4b6c49d49078f8e07ec14089071d1e3552a39c43115211f1e0fd87c70246046c08f8661270a15a49658fb723aa355425f9a170a764b6c5058a8731264e2cd0c47c783f61f1c7bc91c7270a14ec08e81211f6e68746d7903b1aaa24ec2058fc30476599c7a9956920fb09947e2493b94fe038c50547c783f61f1cd0e87350a761ca43aa80a90eae169cac38f5312763bc41118d550242475249dd55f199a648c83d9415308e3e4c70b8fbd02ae60844d547c7999a07ec10f893b1aaa048408b80c70472093c3308fb71b5e0ea47a98fc31f5e026c97a87c7307124ee0fd8273199a241e5658a6f135a01cc51147cba8e6101c7e195a51f5d18564a4838d129d0b4e83e80b483f718540fd9a2105a61f2c49d8906ad631b7437e4907a38e144c288850f270a0a140cc83771a42241cd26832a9277471c29b923f041207fc7c991c51de20ad4b9b47cb85a607ecd1080d51aaa4ac47db9303342e3ebc53783c91f7a083404842d383f603546aa9a210c2a33343e584f11f6e697c0848fc30d3e1a8c7e298f907de1334bf882d28f9733340fd80d51aaa68849588fb7342e6952169c94d0cda25620fdc6150f962a0c4a881fb12760b4c6aa94a9007236bc06880e101464c4454742d384ea306460d94731f861a7c11d8fb71f8a3d4cc52840704c6554caaa8faf1f560b4c1f096cc927718543e58275127507ee13a8a29199a07ec6aa93d382123eda0fdcccd0472091c7a98ef132e2079c0ee86a11f263c947e281fb27a551ce2058fb6a7a7098c7d547cb8c2a09d410f86891832306c3e596b1078213c48e3853727a61a7c351824f049256947e28fbd07ce3554778947303be68da9e9c6152d623edc9c287cb04f209d47e193d3047235542058a5f129604146d78057288e64947d58ad306922a2ab58c7cb0c2a09d404847cb8c2a09d466687cb238e4e147db96b11aaa697c0848fc312821a8c1249970ad63333411c82471ea65214a238daf2076041c483894106b60974cb8956d1e491f2e666861504ea23cc3e5824f256269123e5c61504ea33344798fc30f96355412396b132e21dfccff56b184ea33344798941144211947db47cbb4c23f0a30ac61515462a0c4a8846b1f6d185630a9a1d01aa1cd429d87290eaa355405487570b4e561c7a982231de2648ca0a8e7b1f26385cc8e8ccc8c2b693c3e5823b0c2a5ac48e39a4f8f96092430a8091199a4f9cc6bcccd1de265c40ee859f23523c929f3c941134601bc510530b83be3ef23e5c61526161f2c9f396b1a90a0a341bb9384a7cf471c3e553d387824f4c01c8d2101a14f4e7a98fc3043e355412c809930721f2483499291f5e4a769588ea08f974c2c30a87cb1aaa091ccc38ef1199a23cc7e1828d253a521485d83771f26079c4ad47cb9ea63f0c10f80b101320964c1c907b0f963ebc3c7840d2d614c2e7e18615043e08d410b8239051a3bc46aa930b238e14ec29b9a6127a63ebc1d58fb71f7a102c3488a84a7a7063c1e08031081a64a454487e90f2202f435f80971f8e36bc36998d72d194c2e11c8d550c2a3f0c0489a60a53b6504d2c863112ae28bc83ac07114f523ce4a58a2300e229ba30ac21f03b223cc11d824f04923d4c6aa8ef101324a748e385110a2614ec29b9485065a599c98586152bca16a400493e71f8a63e412f89071e4a0d6c0eb46159f5e21740dd95690f6a3f1483a861504294c2e1e081d9041a07dc04295a527a63ef47928faf1c2e16542db81bb263a120c3dd8fc70fa24c2c37a85e0a53b3d4c0ec929d1f5e4ac4b64529d806202640dd87b90f1e02f42038fb695974ac4d0b8fb691e73f0c5659a4f34ba471c28885130a7614dc1969a6303fa08041238ea12f9e3e4c94e8d551f5e3f1cb4b8ab1081a23cad31da5d199a3d4c7e181d9043e3bc412c88b70f6a41d4c1c8095013603446d78009008a2174a3c5a4f95963f0c0ec823504723bc46aa987d0f761f44d279a61999a3edcd2fc40b34a9693e1e0820d03ee3ef47928fb70d225682565cfc3349e2b2cd2f5a4f848e41ec6aa8faf349e10345375a5fb4ba33347a98fc303b2087c7788259116e1ed43dc90750fce60e404a80d1008a3ebc97a8fb6b4bb3d4c0ff81f704b23c94a549a5b84ba36ba565c271046a08e47788acb1aa9694e1338faa95970764c3e87bb0fa21664d298ccd159669664a98a7700de26d2565cacb1f6d695e04b810301692b2e5659a558212252ad29c1d9041208340fb8f931f7a3c942db9a5114ce26d417985dcb4a31a447db5a4f83fe08048a05a4da0c24eb2d25c2e513b1692626e93d4b48f1ad488091f92fc169167db8d55342f102c2039a16b4870da4c7e87d2b483548c6d75a3fa88e3a4ad1bc4cf099a615c7925279a4f226c24f3c1071f6d25be4d58071134524ee49d8091199a25bc4e4c06d13cd24ee04889c912763332a0fd41f14d9589679282691f8954660708a60a28360847de4b4d8a765892565c46b08c6252255cc66934551e4ea8c8b4d08c62d52072c79301c9277e231898a938b0764105820903fa07d47de8ccd1de23c942ca952728de56824dfc3b1136d26f622992c7228124de49b89df00e227124bac975137e01c44de497580da2ae24afc95f01ba038c4ba495f92be03845655279936e26ec93c89b8920f) (q (ReplayFast.packedGroup 6 0x36bc08298931f5e16a462c8fc5206210c4747894c83f702d47db893b07823bc41ec87c701a6355457a81fb12fa28e44bf83b508d21f2c7d78943073a046c62c8448931b3edc49d83c11de20f643e380d31aaa2bd4351859f0756561c7d78f53044625fa05acfb712760f0477883d90f8e034c6aa803115ea07ec60c8c1b043e08ec05a8f530f1a1edc4bf8faf075600fc1f08fbd0b2a54840ec81df1e4a55247e282651b5e046c41d966121ed25fe2ce840720d524ee1ec87c701a635540fd8e5d15963ebc537846d079224ec54240d3849e034a3e3c3d9199a1f1c2d5824918b23f144bf8d551f6e65749e998391f5e3a8483384ed040207c41f78f25076e097c822861d1ea525fe2d5824918b253d402182551ea6095c0f88f231b5d1f1e66683d903f63bc47db87c71aaa2bd4a2c8fbd131a0f044bf8faf0b3a54a2a2ccccd1f6e1f1c6aa810907b22bd477883cf2d7252bc7d785a928b12636351859f2352561c4838f251ea6097c7e2916f04e642ba3e3c3d9049e035408b8daf0f8e54f41f580450b52035c62c80a1131954f66d78fb707b207ec351916f1f8a40c42188a7f08ce2a423e3c3d9049e03547db8ccd03f61f1c537846714ee1a8c1409971144152be015954d32014f4e83d8faf080e0f2c53750458b5606bcca8865e92fb28e42278a3a87b325f47478fc307b235547db840b12fa41140ff81fb129611bcab2907da1163eba822c97d1d1e0f647e18d551f6e102c7788231147207ec2aa894b08e63a4c5428279034d25f67e183d91aaa3edc2058ccd34be25f4822907d1f7a0fac3488a85050209ec833507d999a25f482283c11f6e0f646aa81091f86697c013840b040241f47d79067043e08d405f8f530f131e2404c962ca0fb165ca9480971b5e0474749497d9f860f646aa8fb7081607ec4be8a6f08da2a12822c3d91aaa3f0c1e090452e6e3eba5a5c06132490f667e181fb1696045c08f8fb71b5e33341ec94f5048e47dc7a98fbd079e097479281f120ce3ebc1f5840514dd0f666668ef107b2087c1128f530142418406b8fc5008a11d47d74b4b9f8607ec06a8239048e3d4c778907d295200e4d2e80d1330e028c7db937b27a63ef40ef9a2516954f4e7db81fb07560f747d78445080a29fc22e894aa6f725042348a22a0fb0354123821f07b23eda5a5d07d1b5d2716a7894ae931b68ec7e2498385923eaa166c2cd09a5241e483891388d22d2a3bfc913131915ae345953c87b33bc46668c1918364f4c7d780450ad60764cb881dd03ce1dfc1ef83d91e4a3e4cae585bf215a42cc16696768ad701142cc8ccd005622dc3dc87bb0f0a1de43e8898326f615bc2d185ad1f7a3f1c1e78691301e15ac03b8f251f26013c4e281d2a6f70114666937b212e0f042768077009e01440298daf1e4a437489c94789307040423484732c9a260c31c53d39de216646668c1918360f2c20292f513261f9c0ec997103ba079c41c8f251f2660d42df8fc5215a1a84ab681d30586019cc379192816b02d423480bc92ff355466685a9070a0f04a2c93d312fd51667788ccd043e088c62c8f531f8a1874a9195871d3236bc3448fbd32e216542da8e4bb02251642ef497f9aaa2bd47788027016a1e343db878332023ef44bf8daf21ba63c4792497f8d46561c7a98ef11aaa604413281d903ba079c7e28f251f26424c2dc8c590362392c4bf90de805f02643098e170c7200bc8375a0783be5684a37987ca08b3edc77882310b3233340138c1918360424205906d017e3f143c687b720120764cb881dd160a168c35090930b723c9485687092089648e2d582491cf55596c91821f045639ecab28f530ae23ef486a8daf33ff025cc495923b2521f9c41c859720d660d404c80971f8a3d4c6d7991d846a4c7a9e6d3cd017d624e08296b8a0d700cc8358390b07309241c5988d07d554a608484072a515cde7788ccd00661034c94823113261fa4cb881dd0f223c94d2b90dd1b5d5c761e483909307184c7a94907920e119c4c156b987925ae2836c0bf20da60d2b5cc4071603164ca944af18b1e1034b8e497d8212102cb5c897d04f60a045808af1046208ac7788f5320e63c940f2988d1f795ae620581090d12009c1e783cb1f7a3ebc350907b1f8a3bc430882310b325ae257ac099012e69047a94907931a11b44be47c7879e0f2c7de877f1f5d07ee48387c703f6047cb9b8281145260e43518af4b0731f1c0fd973704f628fc4838fb715063f0c31b8405154e3ebc3948757008a433429f9096ae6f241c0fd8fb7023e045c3e38a831832306c551846308a229d454793110a1e148429183fd2e6e093c74c882b07d55cde3e38fc30eae2c22483c90703f63a3e0918e92920f35543e38a8303f63edc20584071f863ebc483827b05021a8c514906732e1241e3e38a831aaa3edc2058fc3080e3ebc2d4890703f62a8c2288a8f1d1e3164d034e8f999a306460d827704e609245148ef132e207740f383df1e4a40f47c949079aaa1f1c54189071f6e2b2e20584071f8639747d749079aaa241c66687c714ea2a0c7db840b079e3f0c49dc6a31f79241e3e38a7515062a8c2318fb68f8f07ec4839385024207ec4839385024635540fd8907270a3de43e38fb725620a0408e8daf207624ec20584071f863ebc34f86a31d423f14cb884311449241e0fd8907199a) (ReplayFast.packedGroup 6 0x3d4c1158099016a100c01399f90ad5001e22581d9006a04d479284310d423bc40ee8ccd000e3d4c12c825d1b5e046c1444007826a3c942258ef103ba333405a8035086235540188fc304622c140ec85b90d42100c5c084751b5e40dc02a80970c1202f42d1878d000e3eba23acb8107ee43d408d8057014e0a3407a842906fe4dc2225c0b5006a04d479284311aaa16e43508fc308963bc42d28201308e16447a984750d0333341f1842688eb02d42018053004e11d43c6856a8b2308d431199528ad7026411580bc88eb0f043c188051f6d112e05a8035026a3c942188d550b721a847e18403046200c4c3e87b90f1e411405f8f53170261747db84270212542c6664007806e001a218c26b1ea6696c1358f53072b3a4ca23825b1f5509ae3118aca826b00d42dc86a1016a306460d81f92ab6074c03380651f7e15c434080d387ee549201acfc5006a034c79282691b5e548cc5240d3826a3ef401a80d33246333412481f104aa419c6aa8faf30422bd42c995291f6d04d64bf80d2824f0924c4640d3806a3f1405a8ef1024e04d47de80d31e4a0e546d795231ea6088c6aa841f04d63edc7d787e70d1e0f2441895a0872b034cb12426b8b2a100c20f8fb71f5e00dcb8e40d39f8a04d47de85b51de216540938035016a100c0698f530446355420f8fb71f5e1a3c01b83c907221f9c41882650bbe36bc791997081a704d40938ef101a600d47e295231b5e090c9f08d55035207dcaaa85c908963edc21881b9144906a67de80b508063334cb88103073a0f3c7db41359de2034c01a80b5026a629405a80351de2034c09a8f251f8a548c2b541358b3e1a8c7e290dd235236bcbaf80f73476438c2df81f90362167c351861d22ea552cab691171829049e7788035016a100c0938fbd0b2a04d47a981a91e4a077c1358d5507074114a1a952084d7100c20f87c71f6d06a601a81a9199a3f1406981f7143607a47c982651b5e098c4c19558835302d420199010f721e3c3f390451caa06a209acef1024e034c01a8fc52a4636bc09a977283533ebc20f8d54826b3bc47de8595016a100c12181631aaa004c0058019012a00c405e878d0f6e40240ec81e9039e3e4c161813b3045049e0938f53314a24ec7e24127806a3f14a918daf04d653f4bb94007a0d206a41c18395000e120409381351c92385a135c0b5006a3bc406986a30c3a45d42a095231b5e06cc2cf8fc51836333413581dd31ae3c94baf85bf01ee67640b1426b943609a4d0740d3806a3f1405a8403043e093c11d864d1aaa3d4c822878d0f6e0994c5282631b5e3eac86e8fbd0b2a6404a908ccd03b207a408d90bb1f2500d67e28fc3006a087c069826b1ea60894a638ef084d7087c1358e7b20e615c479290d50ad509ae7e18ef1046226346aa40d3806a087c7e28fc3016a100c13584751ea608ac6aa804323ee3ef42c7859101a61db60ec81bc8b23419c0f898a288eb33347e180b5080641cc79284751f7a163c34581e501a616446aa87cb27c21db23e5c02703ca14f483c8fb707820424a2d476da0e63c9460c8c1b063a694a23ac0b523ee0804cfb426b999a00d410f8fc51f8602d42018ef10b3208c46aa826b1e4a077423a8fbd01a616462c8856a88eb3f140ee80531f8600d41128f530462355410f856b036602d408b90d527c215e42c085830b2211d41058289050a5b941bf83730eda62cc7d544758b22045c05084751f251646022825688eb3edc7e18faf25ea0f2c3f493430f0e0e4c70b426b9f8600d477882251ea608c4666821f1f8a02d41358fbd32e216d434584751b5e3edcbb786a528e5034e66680d31f5d11d67de8d55014208742bc85710c4a4f8460c811700c220ecc9287ed2e0a07d4ad7835b02de3e4c8f683290a7a10749fa91971f5e3f1cb4b859084d700d410f8fc3044a3d4c1188d5527c23f1405a8c19183643746d78fb708ea3ebc20e831d04d500d67e28fc3016a100c3e58fbd2aae20dc8348e8f1072333483298a503fe5be411a85af0b623f1c7d78035204a385a832c03d03fe41cc7a9826530fe36ba41cce8f1f8a02d4201955710721e3c41b9069105e39547d790651e4a603c7db5065816a100c0f8907320ce3d4c1238d550132009c05e4e8f9f8a02d4201955710721e3c41b87b71de264046668e8f1ea609946d790451aaa3c8cc515045806242da791c1f700ae51e4baf95c89d1f02d42019557106e1edc7789901199a20e43c7868b0c223a3c79281df30fa09a46aa8daf04723612747cef13202333405a840303ee43c4aa98acb1aaa00c483280bd03d2025c7c98daf05866204c114acb84724fb23e5c7cb12ff3f144bf8201046a467a3e5cfc512fe02d47e28fc30f963334a7e8f250ad6083408d8057324a5d7c04847e5b06a00dc3f28390931b047c01c90468f973bc47e287cb1aaa2b2c4c68f24959709a41338daf347e3eaa4c6cef10056166405a840321ba36bc081906d1f6d1f2e7e287cb12ff3d4cc52893ba1ba68b23e5c599016a100c3e58f2503ba549c3dd8779306a3eda3e5c23921ba07e46d78a1b2ada079c7c982c904d709ac7d547c7a7463eba2b5c2691b5d0f666c28dae873b009c04b98110f1602da0fdd0370d01034ec108e552ed215aa05ac3d90f8e648c1ec87c701a6355457a8ef11f6e24ec05a898d1f7a07ec1118f532a46)))) (q (q (ReplayFast.packedGroup 6 0x4bd629a8a80a5070bcc55a8a1702925aca937ca5f26aa297292ac9b9232f5b9c4d0512d8a665aaa878d5ff0fa666e285ec9bb225a26c2857c95912ae42bc49a50b79372475c4dd49e993d21122857d25f129d32761328269193927a622384bb0a1e158a4c2cab30cda2a4a49ec93d00da01c44f4493d930a01cc49e508f94f201cc4db507d94fa29e453d887f14e53f767ee8ef7044a3d6a430c5330d6e136c430507589b64952835d06b19f204246df506d805607ac1e79563320141ae08381031ac933c68358d37020e33c2835c10302123662822c24929890b362b7904485970b2c16650658efe2672822c5790cbd329e6538c48969f12ec2669508968f2d3c5a88b5b089a2d8a3c9cb470f2540fea4685269f7f0244b2d84f5007e0f9a653cca7044632427dcc14b30593e3e30e8f8e9f67004c9f94f8f8e52473a7c6c7292fed3c8e01e8f229a9734046a584831aa53ab63608eac9ea749bc9504f4f8b4e6112686c9eb1a19015601d80549e9b08c46aa4d8395e255b2641cd8319052bc62df8ae900ce2bc2797c56f0ae255ac0e94f23aa5656c2790c0092a853c5e10f821c847f028411f93ee9da7091c9ee4d4d9e9a53b46a64ebb8e46517a45bc8b728de603a747c24727dd360e68681031b0538be02c903e9bff00f4b174dd9843e033a6c2c97b00e22cb2664c5131c5d00e60298038998f04b49e54cb986fe0a3264fcb530ead305e94b84d297f3320c68681091d15260e9f0868321ea4c7c4c14bdf837e06f42b89418973b13bc27a90788eb714443ad4b538a224db25a4c513274d2c161b982f928a92bd620b90bc95c713d4c5d913915c52bc60328fbe93cf13d404849e184d6587a4c6d52d17f1187e30f867e930f3d1c7c782251db9260e2e1844492ff11c45a441c38b62012c0e1827503891f2e94d98da8edb1db43e58f8d03b63baa49dd075130d24ce03094788f771eec7dc4839992233241128ca6906b20bc769829d1bdd20be14d82b31bfd1f2e3e5876c8d031a047d947ed8fda3bac64881ed1db91fb63f681e703d2331a402ce2113960ba44f047ed9f1a07ac65c47cb83c6077c76e45dd8b6e16542ee946f2a411ed63da8c9e8f8f073c0e8801317bd1eee77582251e9d1ed63da81df03ca32423daceeb198e0774790478f88f2617a3c5c4bd2ced1db67908ebb03d23c5a340cf4d044a3ba22cec4eb2a0115aeb2c8e7d0d0d11d606e8974889726ec0378a7c886329745348a5f14c65a6453043e58026002c04743d9a0f6617483c43958d8643fa130da39140107ee2bd85c1318107ce0a498088377154cc7a41a9a5c2064a09ac1371bb102fe2b78686817716e42d2860a816f4b3c05ac4bb2055026e021804b0855000e05d8003017d025638886e905fd01de261851d0ed1015694180888073009c03b4037982e30242418b9c806b01bc5a9402f820203d2002c5a13299000601a8001000a648c12485ab199a62347de802f03b207940e08f250012551a017c03500020014124988d1f7a648c66680b5080600bc6aa8af5004e015479280531f6e04241e780b70f1601da017d923199a100c20f91f704aa3ebc7de81f11caa3c943f085b72a69001601a80010d3e02d42018c1918363bc400281d9160a025466695491e4a077c7de859f1e5e42bca7383c107ca0f8c3848fb71f5e134c01780370b3a0e447a987e90f2200e46aa8223208900e601c811f2cc1025677886170d3e01ac0ee997131ae3c942dc90dd03f500167788001006a02d42018005199a3edc0178f53012a35540188223208a1e343db9009037616547d78fbd041a0f8c8574095aa923c94d2d824f1b0900be0008035016a306460d823b2a46090c0b180071b5e355404a85410836041463e8faf2d723ef2003c6170d3e08ec8e787290e5e537c32c400580d6001479280071ea609741ca8dae800f000401a80b51832306c0d9823b2a46090c0b193e11b5e355400e80ab0352167c2dc935118f9001601a80010c2e1a7c05a85c52ad219fc1fb952523ba075a000c035016a100c7e180071f7a163c0008d55000a026c0ec8135199a3edc21386910b62419cb7c9683043e00bc7a94135813607640028035000e3ef40f281ed1e4a3e4ca97907303e636bc7a982611f55026e00280b5006a3f0c0038fbd0002163c201809b199a55240ff803d1e4a16dc7db84270d2216c483396f9043e3d4c309825d0c7236bc41b811b00ae20bc04683c10bbd02f611a8288813702d401a8fc3000e3ef40008d550b1e009c04d8f251f6e1a440849770813702d401a8fc3000e3ef40008d55000a07c4a9790731b5e3d4c04d810315e241f2002c0071f7a00d4778800532e2077cd124005816a00d47e180071f7a00046aa80310462100cc3e87b50f72423c3c780bd017e00147db8109199a55240e48f24800300047788043048e1db40008ef1048e09ac7a98135199a5524792825d07b104d60008ef1048e010c20180551e4a09ac7a9825d04ae36ba02ac06b0b8a07c4a9781d320ce36bc0278faf3042395401687e90f0e279c03b400184d63d4c3098403044a015466695491e4a077caa48f2504d63d4c11286130b1e3edc3488639106a20dc84787b7126600040e440558b1e100cc8087bb0ef2694431c40079f8600d405a86a10b7204d479284311aaa112c00398470d0200d40ec85a50b22) (q (ReplayFast.packedGroup 6 0x217c43391570fbe1214b539a32a25b29b48968a62a4bf4a0c535501f97ba065c7bc86dd26e2497c539950f151931ce506987b14310576958815c8913379c80f8eb882bb02fc93792f509120574198818f15662a1c4db871f0d7e48ac40588650e8218dc639526f82ba122419e8ab08913057419e815d031e12243698ab50d6e495609f89bb2e7e38b2244c15d031e1b7492a83310a62122492e871f0d6e54a2244d2550a621b740ae833124ba1adc2449437033204dc4d0525da84e26e292ac15d067a02fc54580bf15020cc44d69a0d1511475e52f8a6b14c614c4932926ea16f037cbe3411180de04423b8c771336505760ae8a6902ba26a40ae80bf14be48d4826d2b114c505760ae89b725622a74826833126f9413605f8a87247e39e453c415d817e0cc40ae8735216e475c545923525622a820aec0bf06620b9c92a833f209a26ec1b792b102ba1f5a92ac9b9151248d49588a9ea09b0b9c08080bf06620354054836f0fae205482680b31a92346c181819d06b66782826d2b124ba2a020afd255155902fe81584f302be26dc0af80bf287a065c0cd92b1066226844d489b1209a26ec0af9740a09b0b9c1a5904d24b9152eba089ba82bf02fc81584f325620cc40af8a9d205613cca1e8197033629a450a93a709172acc0b4d1dd14ad057e05f92b12056135425e943d032e066c947816914c6281c52e81370d760bb42a581492e42057a0b4c16923ba4d641a28a052e2a29420b4c1692dd257ac550416985e60cc4507848b143103ce0798a63141e2a8445c88bd02d103ce29986b701e6281c9b68a18a68b0bb4c1540bf8a72487405f522fb35a29628d3c4bd224131d62ec8c7498e70cec52147f385da4dba05fc0bf06fa50f2079c14926a502fe29c928f0a9a03cc05f87f3016e0fdc81591d52562514425b84bb097a40d40c38183237e4bcccf747f3817e03cc9478c7314c229744d4894714d2299c8d387f314da49c45244c73817e03ccc68816689171aecb5840bf81e614e48158649287a12eca2880bf219e4a0481a804501e2092c06740bfa87a03cca28902b09d614e4947848b097a12dc4a38a5d14c211644d4806f0c926124ad7935f027e0fecc0980be891750f40799451205613ac25e84b70a724a3c245895514f22a4c22c89b700de2a7432498492b5e4d7c09f83fb026e02fe05f8c7289170cc4079943d28a240ac27584d5097a12dc3248539251e6124ad7935f0e520fec90186b3017e122c4dd86dd05ce1bf2245c13f05e648bc4ac8949129e1b7409b8e2309160f2c63c522f85e604fcb588a7d2e7e2a5c225845918e502fe90b80bea34f29744d4894714d22984533922f140d03ce079943d2056616c0ce50afa83e299a079c0f314da03cc9588a63066226a4d068a6a81e74a3c07990af016e4ac4a6f9395268942be94780f32562469c8579524a34f4d9c198806b215e29f44dd8ab315422a5c55791a705e65aea857d367066242bc9bed4c7153942be36e90af10fe497c1798a9b1f2229ca9b3caad15622ad453d89b912ae1fcc54a40f3866250f481584bb26fa12dc0ce903501e65394c4d871d27124ccc1fb9367256264bc29c928f286a2384559895915425db4bad86b7089616b46755435866250f481584bb26fa12dc0ce903501e65394c4d871d27124d9c958928f28694e265588ab5271226e29bed367251e4df4a92ca7d13762564cd38a96a6fb4a3c9b3937d25620cc4a1ac34304ea04fc4e583092a4a24e4661537d94f626e44ab99a715294d9e947937ca6474d9c991537d812209d41a140bf88524d2421383f92a160eb405f86a480bb017481a52f58a664bd2846c4eb211a022c02c805d20954a0e94189b8a39713a436e937d0d76472a43fc87f1361151e50385472869550e19f80a880532ad41728028a34f115c8d3553da296296246cc46b11b154b6cd68a18aa571534ac192ff07b642caa94d9910e795496430946e96630bb459855218b36345aa63d4c71561542691b8426aa035e4c4ed4e6d9cda4622917c5d5245d53b617689baa98f26dcd068ab2a8e711e4ce35455a8aa297a707cb3d0da604fc707546f956226dc09b961aa8b3583ccfd45458a8a5ec2a2ac545071d50d65038a5f14da2f743189a150e3e2984a0f987910bd4ba6b6591f10cc64ba2a19c13f136a603454d541986de57a43ea525595565b9c509510795562a144da9235153540ce92a89b68eeb1dd4883978c82f718ccbd6903302f5463646688c9136a44260b48a12a06713fcb5448d9a26a1dc446c48dd829214d41a397610a1205ea46cc38f2bce1afc55047718c6244d4b5787708eef0d940ce88ad0c6223640a482e50eee1984a1c8aa091b328641c782e5116347e41b748ad951622c4456816914151fde0368cdc8eef1c7c1a5814902f60dac27f918c8ee31fdc89a96de8ccb48ac4a74169869605a21c7c631342905a6d2384ff33a9059e1b2828a80530d2c0a488dd11b257b48848369094e1b7c37084ff0a0e14240b381690fa61f543eb877120b65f04c7e87f70f465e5c54a86630cca058406d8051005240ccbb7877714f60e3c544415d8f4620540ae8aa0a7e72abcaf58a1282bb1aec09b815ca7db0fec0629784a25b29ac38f912d10be663c50353d3abe650ca9d3c34b05ca04dc9d1d9d50a121dc29b8d14b134d4db64d0925f141d) (ReplayFast.packedGroup 6 0x44da3a0c47909de615a358d28729e25602280c4ef0e2110c623784691649100653296e714210c3e0ba98ea82bf0df475c415d804a3ad2079d1a70ad100a6079815f1a1600a205fc56f285900a6079815f033600a405f92cb31ca1b4c0c788eb0e5e4ad409f923102ba0c3c4d689b7136a27e4b6989aa861f603452b415d8e5e4ad447598e5031e48c409f86d303362b4c2b484bd0ed2198c0ae874113590576c068a8714f20574549415f817e03cc0af853b08024fec014872f272e0c3c8ee97ed31ce0d1437284f331aa0cfc9c387a10ea11006014830f02be14ec8e3850123ba0c0c2008a692f26299c52e92b10baa04fcc098e0c8803057c29d91c7061e00a428091dd0606024c52a8a4b33c6295a187c02915a6057c29d8561097a46fc39780bf096e153495099790ce6198c90f92b12386471c8ee87d9067e0c3c18592312a361004005801b01461ac43a886b3102610c40498d3282bf0cc405f802901e6057c8ee99eb14b229245268a0514aa23744d3415fa3ba67ac958815f09e6639c91383450f431acc5248a05134e1e84528415f827e4774181815f13b651bc54e415fa3ba1f7c52c96e7140903ce01487a702be03cc19d9123148503ce3d387d9005247744a2815f017e00a445691dd0e5e0cc45248a4d14b2281452b853531ce0d1418580f314aa45dcbb040f381ba4e5c33186e509e614d445088a315a641dc52786b322ca0fd4229976526ae5adc9768a51100e217c254850901e61212456d1dd282e295a0afc0290e5e057c95a87a7067628ca0afc7a7005247743ec815f12891f6639a954282bf00a48ee80bf06621f64b8488ad14921bd4173815f28322962456d1dd0dea493418185370da650cc23587df05ce3e823efc6f506065e4cc098e0e8fb30d0c01491dd017e0cc456997090fb2281452482e7068e26f4afe8a948fb300a4569935f06be4084ade823733151e9e01487a7224212f41be85688f4f00a48ee8a490052087c05f8365068614ec926890c8f370e3429887de8e8326dc4dc89b1135e4c3c4d540f3881a1d02014c0f300524b2a0aed2b1031e04fc09b815c80530df40144777890e4f9c03889aa8ee34edc89887128bf347c4cd1402981e6487c014409385ca269a014c0f3012600a455a8a6d27d24ac42a3c9bb143207cc5504029805203cc049833114d617e45338547017e51522fcd3e9256226a45038a6302922924a688a1f05d250e2014c331017e17e43b88777005226d435e89a0805300a48c688dd2a591dde049827b06851dc654488ad135917e607993e901250f4e177807307a51026099849d30250b5e6108c33081a2e3206fc0df258e1e54059810c812703cc90f80931352024c4dd82d7081214d404992b1066226c4cdc87d5226a1afc8804409812626e21e9c4e70f4e0f4a1c7c4e7203d0c5666793031f91042e05999da81270b5c0798331021625645368ab505ca0c5455780932fa10c5646c99b28127042c53682e506860b5c52d816f12b203cc198815123e20d6c18a80db012628c453e84650f35042e198810b14d66834826410b81e602fc198810b033a1984204838f225910262048029955a00a450b44098eee46321c7c6e90cc213cc9c294d101224e3c92a8c8d1d3e24ecd06893882170b5c0798331196e042c9178a5482170cc48f880db062a042c4ab895312820e3c8fc97c88217042c20443158dd213cc17d92670e321c5418a85f927ea5fd429b9a0a881328ac517925505ca11ac3b8410b85de01b4085836f0faa1f6489a8799021e11ac204840b2f622ab292aca2f341a289a65bc331196e255cd06926ea3af077c6524cb786860b5c0798331196e4ac4896ca59341a2942738c091090e330a65bc16f02a247c41ad94d101260244ce9848780da4f9a049c6e909e615348e385fd0a1a144429b8711012649b4c92832f05264fd4bdc85ad049648ca16bc48705ae14ec07984f3017e297c4a5923f14de01bc89695130d9239c4a45907b19d632dc1548c9aa25b0b94540813f026e31e47088e1b841202423fac7d72bdd0b5e05f82d725622a0216bc2d7090f02fc4d642d7866202fc5449a0d15150576226838d0902121c70d866322625b2435240f3866202fc0ae80f305ad1f7e1d987f485af25543ef82d6a03f14c409b838d24d64f523efc53b238e4ac43ef487f85ca0d2cd2147df94f226dc5438a9d027e04dc1c68e1d276e5b249b042d7950e2ac429a8ab305ae23acc728a79153a0e3426c86bf24ca121216bcab10a6a2acc46a88d114d226dc9be9a470cc2065c50a40f381e60cf4079815d017e0cc43ef98e512962564c868957126a14d436e910105ae44623efd1d701e6057405f8331031e1b4c80f87df10fe2ad23efc8eb031e1b743ef912ca3af468c079512da4ba2a2280fc33112b2255cd06893481e702fc198901f01e614ec8e392b1225a2a2c5509235137544b636e912d14be298ca1389a8a25b1b74173912d23ae0d2c8a295ed0a120524b6086bb1361475e50491f5141d44b650595eb135903ce198901f24be4ac4369912d01e621fe35c925481e703cc43f501f82ba02fc198935331fe296c7bc81970cc2490c9b38a4d203e687c8eb501f832e198480f536794d629ec55a8a89153e0b9cae7535392b21b7405f894b250724d4a13926fa562253a3efc36514c61adc26d92f52202))) (q (q (ReplayFast.packedGroup 6 0x295487289a6a86f448c13c8a5714a629644a297010a5e207c52a9437134d4f569ea9435869e0ceca1a545b86aa0e02a2cd4012d11515655795ff142544364db82eb22194f56a2a816127aa09e401489a714b239bca22ca5b14aa1c7c4a29445140a63ec8b5545582c242b49eac95b27aa294c13c89a7128a296452d84e32de6206c8ab871f14aa378c06d866923621d8cab98a04a7ab448c9ea514f85ea453aa1bc7a333094f560b0833b2c32295c1c0835127a92af657e8abf283a2af2a1ac161070150b65188a2f144628ac97a86b70c62591a639ca131416285c639893ea8331b7435b971b25bd453e80a914f103e12ccb1353c98d724f2295cd7e314494a2e0cf8e92a477138c2748aa4a3971b748a751a3936e378c555514f89c2175c91d978282c309dc0b05107827e1222727c445088e0eec87a450b942a2aac99a8ab2839f26cc5548aa51a1e472a0b0c1610676073c1a782f906fe50e4285853b0cc20a4cc24450b84f205840e7837f069e50e4c68895b06761ca417c827105c2142c23c853f0d9a6124ac38249064a0cac16185193082395ca0c81df1c89142e8a598d112b609e4c43850a8527194411d86d505260c9260bca01145a268c51892b91455142e0c791070a1626cc55292351505142e0c79437303250d436e942d1431073e0b0872906760dcc1bf9439319608eca7086ab229e05841b9943906761ca4c65823b29c24a5c13882790eae14342859841039e14ec11a821931a252641bf895b310e0b8492c91a332da1c34383928b182e0eec3c98e4ea3471ca4c43833b0eae14fc0c791a314ad50e619d918b297e1d4a60bd7af182d50ce4dd8a973456322a8d1d44323ce294a687c6691545058668791a302c124f649e8c8c9a1f09dc687534589e2572a687c16104e250cc8f182f91a1e268c924ca311282280451792491459343ea1c943305f205848f182e128aa01b46878a17142a4d14cfe4d0f8292516455a8d0f1561516617096e333f951564aa8959127e51644ab5439a8660be40b091e305c2509649a89b7137226844dd96a7069a21cccbe9424a867058417089a72562063ca22943914b14ffe6758cd7090631e29fad1c926b146e65458aaf0c622ad23e2c573052d073e0e881cf0af607be00a829682c350cc0b0945514a50586a2d82f927ea296417c8271143a0be44d3833b02c209dc4a2416189c65bcc40f87a30f8a206c8ab871f05c201b49ff9a0302c20ae425981ef0ebe099c8dc53f5a8b64fd417c8a5aa21b14bc4db84e1221a52f2a2dd43304e20c14a2ac37f229550cea1993f528aa0be45295433a7ea09c4170943305f228745028a5914b614bc1a689a724a649fca22943910e65eac0358073031e46245278a4b14aa17f4a4f5433a7ea09c4a1989a3146228b4b7b8a00a8674fd413b9432a8ab0b84a2d8aa4a8a32ac455a9455142d50cea288aa505c22ac44aa8a15286626daa28c2e128a2516e4d98a11154e2aa4a2cc4e92c61514617094511432268450b91198dba4462a28d451156a5156b7b89b8a8a314bcb80881b22ae5a9ca16c9bb285a2562a1bc955155628544db80dd1bc54e5600e8013001600649ca54358a5653329fad1dd27e950ce297942d80da49faa0cc37f1d5d4fd6891827106094466b8c9118a7ab281452989a7029229648f48a5aa4b3535492c53c3852659ca9dbc2971da14e9e11a98b8a4bf1ba492f5395a93258ca93fc4e3029249fca3b53898846090c2125337876a4cdca2c52af88ce4abca7897dc9c6738cc14e8e34a6fb1acc3d0414d89de05329a0c39722f646343619340a6e3138c3d0536f802a5ef29b6c8331c220ac470b43d588e601c42ec8fd52a1a0f529b3c2b51b9d4d4e1ad9498a68f19a48ac488b81c2222a987c0e1021d3f562ab846d0bb25d1a0c8c1912c523f52976c37934054b46a678e74a56b315c6a481ed1ad94a2e373928aa533155444051a9920a14fc80d92990b15417e27a91a89bc701b46f1474189de0d4419d949931da1d0210ac61320be08523a0c33b09de11e41a8816f0aa6054417c86e905ba1bb43a090f729f66792937c47930c149aec818d5490b713bc1ca900710b549960a883550aa613bc17c86e92972497e3a082dca4bb150494284c123d92b06b358ac0a4ab35b46a486f71ae948beb4b8f9286b30d64ac496493061121e080848681bf114c06f51cd85da47328e5c2ed239517760ef85dc900b0764402439d82060e724ffc48113fd489e0148fbc9f933f248a951f980523e4a8f7d94b29051e6e226879a968f5ff4a8047938f262d1a4bfc10112fd167629b859c905f0ab441751a7804e695a8c6c4f52f8945dec968f20a15b00a4b0c43958dc60e52265c4cb215944de01493469b6b00a46da512d80525ffa880ca1b04fe28d2870c54f2e3d407e0a891ee8d6b0cd435a4beb8c462faa314c5710c513f26ac999829c1f0794a2d43278e660c9a24cc9050931383607092d09a67131c9e14d0b8a6e43823e5c6030f9532de26b84e3136123761a588dc964b0384b8b49f987ee4a044089236887319b421c47a986961ea24edc52b3381273e0148a52937b329464d81db198524ee69f82311d9d24e60148aa891bb0dac3d4c7d30f52416c8ab84ff09fa566246cc1952d15217e8a58a148fbf068474a47d9836a06cccc547a78366273c42247a18a5e) (ReplayFast.packedGroup 6 0x26d44838aae8f431c7c3d045458a5e18cc19c97070a8a219cc3a89ba92b713bc88945458a5e151249ec9a514825e945234913940628644d08907867220be38f937087ab0f54a3b89348f4b032c29e934084ef138ca4d416184ee0582380ca1713722ad4bd28aac8de748ac4dd460f936a5b3c4d145c99226241c4c089df13390d066fe882f055e0a646f5433b8dce6632149c0dd01c2283213cd2b1226d09c629f969c83971c4ca27911309ee417a0b0c1cb0676487c0e5833b05260d3ca1c86c702c209c49e182790dd21ca4891860f06821e94a46815123e20cac16e8b4b043208ecb2f954b0b9251acca0429386761ca40e5860f06820a4c29d994123161b041bb870085270cec39481cb224e5f943078341033e0d44a24943931961b1c11c823b149a432c00690972465072e19d8341127a072c29d834f328250e4958829283971e940e58955127a2a9413c91f101b6468c1388a2c839f492ca4741cb8de609e4551833b0e5224f43d28355068205bc195821902c21bb437998b504f205448f0895b039646a40e7495b86761ca449e87a506aa0d040b7832b04320584376895d0de62544c5a827923c227244ad81cf839e063a4adc1510aa6256a4aec9b30de724f43d2833b068247840b0835504f225744bf98b502a2154c39491f102de1bb4195821905da581c0c7853f235234cc37981cb216639c24bfc4e1137626d423986692f062084421989d04e2268a4aec33b23c224d44ac86dd067605841aa827912a662d40a8855306821ca40b786ed0656086417696072366063c4a4895b88f22aec8d4493d927a256c30781991409256e52b89a7128a294c13c8a55229e09c450e493d94ae0cecc43893d309a29544d3894514b61b74736493d82ea1e960cf860e8e0308eca26460f8676183c0b083411cdd183e19d860f213a25fc502460f8e02183c56487a522962c823d2c701127a0cea380c33b0682183c0b0945b15c20cec1a0860f02c2516c19d921512ba2b2430789dd12b61b742eb89d909d20bd438088570f4a208c0a3922093bb0cec307982f1592257413c8b230a762b744ad8271012218342eb8ce100da277249ec53b15ba256c13880911279183e307833b02c2397a307c97f02c20cec13c83410e522b1c29d8add0eae256c13880910c1a183c1249186958f2b244bf8ac695932b2456f914b15c309e452a4adf92fe2b7c42f8a5715bf2b8456f895c95c32b248a58ac9067660bc52d4ac992fe09e45098ac912ba25fc50a8adf88e619a4c058821108662744ad4ac992fe0cec13c8ac9293a2b7a564c97f06762b248f08a18959325fc19d8ac9310e2b82564c97f067609e41a08ac912b609c42eb94d91d5d257619d834102c20e044bf943506a225724bfd0e5067625fc84097e52396322c88f909d14a5472e1a081612fca447c554818f07020d14c3296bf1d0d4396840833b213a2512840d43502c20cec13c90810a762b744ad82710c1a0244c248249230e29542eb893ca10309e452a8a57128a25fc5298a5b266a11ccca3497fb10e0cea489c91312fd39b6993850927ed2d46b88979692ff25fc5a8846516b536ce06e834d1b65272637a860d01222724b2794f71979378e3d188152699369635f813726f1329678f8ca503ce3b0a65dc4052c8d0cee138833a9917528c0c74c738bda5eea578d9950e311d0661d8c2109062e9a396d99927120c9226dc387070a0f9a1e2c0812c750d6626d941886770cec517827927aa0d640cc83c5067622644a0889b1456268c50081490e821cb47368a308e834f541ac81990676268c1e291e324910d6619d83c515e20d644d18a291456250423997dd103a178c3a0922b031d0d6619d8af1145228ac4a08473145a0d649a38a3086b30f140b0835895e30cec5008a291456250423997dd1036455c578918914612bc68ee83c5943a0cee19d83c48ccb255c3328958878b09e41e249bd83b6326a1e2d3d5078a066487281611bc60ddc4de8ab51372285c03680dd069a0ba46d28cbb2be258124dec16127aa43941e28de3033215346458c730dd213cc9f887192e865fd457882d50d561b5c9d38537210236a403689bc9b5326ecc3889a098e7378c0cc91cb247601b463995f12c0a0ba46614c73833248ec6f18c73142a0d3406e82e91b4931ce036819905ea36a46618091251e40ecd1a8c72a47726dc1759424a39726ec50c8aaf156605249e44de3833224fc4ac8935069a0ba4b10466592a224d488c895487ab5f74b79847309c626d21e2c3d527aa05846458279033e0d5433283c506aa054437482dd0aa6497cc3b985523e10f161e289b9154e2ab455882f523950f166f189b31546343c552923b05ea175c99686dd0789378e8f880db23465c0440d881f22ae205499686692b5a26d2332c1510aa6255c4a8893512a614bc27194692de6255440e925f0bc619921eacc8b27aa067c1aa90e502c226ec4ac8ab51552138c29796f3103e491c3d182791376138c0a88553155e50cc6f1998501b62acc0c986e90a3e148c16e83d530ae13d453e4c8ba1ca322c9ea819914b2269c13c944499174394529827914b214bc52d894514aa269c3348c8b202a378c7ea8a4f1042036c5258843206e4b6452650e5a3ba43928c3cf091f46079c67050e5a7aa50dc13c918721ca0ddcc7350e5a2421b6c4a28a0514ae)) (q (ReplayFast.packedGroup 6 0x290c0ad8a3f02f2250cbfd9017164228e451e8473072e4344520428b82b62b84519944102b628fca9b8a031466042c51a97031349056e1458943182e290c958815b158a2b240548b4b0a661adc4cd8465071a290495485db2201305e14592cb2562056a5acc99b169750f451c428b86ca05e45a5828b148d2d2e0548b4b140600a41a48a3306b65d725a5c0a912862d2c523833521e12d2e1b2817905172b4c1454b21a50e5f74be5980b2ff628f45228a3714865f5451c4a1b913a2c820bcc1791117291c21bd1dd146505e651d894302f226921bad79d204605f20bcc0e10cda222c51f817914060dd421b845308b228e456285390332487451a8a4306920bcc6fa443781c219b44458a3f02f2280c1ba933b0f2a20f45a58d890ebe4cc4562887107ea06643ff8a39146a14e41a48df5143610dc1798c8114652d2e070866d111628fc0bc8a0306ea12bc9738a3306923072445c45d09c64cec952437589fa1c7c054888b147d05e63368179029228fc1ba871f01512c8e1a4871f25cd2c868318a3295c328fc0d38adf821628ca564d2b114792b1e179924e957713ac84f4a1ba142286a4f5c3351559277ebcf89df1e1a08a476749df844208bc7b849dd91b6234cafe889493b314fcb5149d180ce0b2a4e4c1b32819267667081dd1e71260e72282ad1d0d260606183fb318525fe5ed8c2f03d62dca4adc2dd06160b6a0dbc1b719b924f662b8d2903d635b2380ca6d069a281a379d57117b519965ed9567171d183e307822f045a345a307cd05046638fa2a2d3671bad072e72d8dd302ae31fa0a6c22d044e3b3a085d1f3029a09f40e5834f02160cf40b094db298a40a45ef9484839705840e5814d340a0a0c33241cb83960d3c1bf8e951c8a06e4c5941cb82161ca40a68283067a68141a781610396397c091921b0c1e14fc2a299410eaa286c4e885a70de6330c6d48073146d1516394833d02c214fcca087550b4e1acc3798da9214a305c27f85448de7169ca4c84ed24c20e7c1cb95d92b0e0fbc19583b92151183e0c7813f202e207c40a88290d6620cc09b860f136d199649e8a02839705340858283067a68141a797e5031e072c35986c7106604dc6d4410b82160534d0282830e0105368f9834f02c21554332833d029a5f6406a827f1a221bcc1bf914b2516346c74a8e45045a291c1a68a028de709fc72f819f2306256a0a6c665067a0d3c0b085550a160bdc0a6988d03e20b542169273027e4da44ad9059033e25b20a6c50b05ee1994379814d12b71ca419e834f02c2154c0b791f10dda0cac86a952327c215c43a997f70da9053617b833d069e0532379c50b05ee1994394833d069e05842aa97e5213a063c09f948d033e4db419591f1026e1bcc98f89b516ce3e9a489d8651f2a0ab477a46f3ad7e4eaa332c6f304fe042c4ab8161148a28bc0dc89b900da0ba433297b7320e0dfc661466582161bcc4dc895722961994a2846f38216255c55a8161148a0d3c2aa8aad08e6244c4dc90151036209c410879d10861bcc0cf91f101b63784cc095b9302e02c454a8a7b15124c5cbaf89832909244e0858aad156a26e41be86f2920f4f1c53d46f38216452cbd28a168d8710349a5410b8d860584085818f134a3964a3646c3a3e6042c0c79017103a178c89a86f30d7e0ce4bbe4665a80209fc2439458829b1554c36410b829a47cc08581611486291c88c89a48217042c361437b814e4f84312852682171994085827f23e605344ad890706f61b0a483c9071226138cb79881f102a05844bf8b59320e13b46468073211e56b453e497fac12241a4adc10b0506256a4aec32127c2546a4add1f3029a15540cf890712260ba474347a189c21ae43d0410b821605844ad814d14861ae452081510a5e68144a189a508e60bb4b0896ef21da04cc36d8a3721fa588c51c91291475256e361810b0ccb0df48a5410b821605340b086651482227444f8a4314062694b8086b905da5e840a4881b103e04cc8f487fb102a291cb6292a70de25b2c50d8a370cc64cdc87e8a3b2e4628e2332c66506724bb2332c10b04fa053433284ed23e61834297890712260ba47d18d353462423c93f4913a21a26ea332c14d02c22d648f989072c120ce43324907946228044d1978b14591ce695694a08ccb0df4000450b82c20a221eac9eb29ae3432085d1f3029a05840858a431406291cbc589a48217053439a8555033e14bc0b083d50cca206c40e834f226a042c17b8e8707020cc428594552f6653b2085c73909da042c5ac97071c8a06e451547398c1a3abc69a852f145a29e455586332b69042e39a86b30e7245ec32e80d502161ae45434867856a3ae239cd90d12a91b0e19c80008a8b28ac5188a2d221628821aace451d6a08c468d42f9856a39120a6c14d24ca1ba417c814d21fe058427794b929b61554141835486af138c26f89aa86ab500417c819f1d0e3914a2c81e727cd05360b08357029a29044da8aaf09c60ce438f937d12b505362a2835506ae13bc37482f902c2219c52386690d861c5c0a685cd0a7a4abc51c46c382c215141ab8867148e1c7c0a884ef06aa0be437482dd316a63b436187390c6228e42a984ef02de672a433c54512b61accb839a0510cd1ce62a29a050a5e1acc39c886790ce45c41eac52f07a915161ab816112b61acc489893d0a8a) (ReplayFast.packedGroup 6 0x22364e297668bcb222c46380ff0516160c2ba892f1232179432b92891251179646380ff123e135c4458919051624bc07b83892de6206c8ab888d275a243cc4c85e4911b03fc07b86630cee24c438f997a911721ec07b888b070e5d5446388830516229c46f88fd11c5222e2c1857d32ba23bc33f487b81fe235a40fc28b0a5614bc49044db851603fcc4c443791be0a2e145843711160044010801d002e238cae38897118e21ec45384db16050a2e29d8437111603fc145889111c6235caf58896886f10dc0b0801d0b060cf4394888c886f10dcc8a88c6886f222c0088021003a005c47195c701fe235c27088a7202e207c40a84369117227c44d838908f656bc1af88b331be008400b8011003a571c46390171042210c07b852b01fe235c1c285870aea233c23388a326ea47c433186d501b603bc34b86bb111610347ec489f9136231c010801700220074ae39887114e405c41387dd112e03fcbc488d6913703dc56980ff247e44b435980290e4600440108387003a005c46788d72b8e22acb6988b31ca240d4a2f8256911b087432dc35115f50a2e473901282ab1034540413d822a652a07fc0ff0516160c2be995d224619fa07fc28b027a055432d921f01fd196e463813d0516652c1c38385119e047408d8ea713f611b445541558cb605544638389027a0e1c07b94e90e6a0a2c1c288cf1166647c23392871042210c44686e52542198c34b862b24652236145921a8cb715d414585830cae0554463813d01ee0e141c483870cb6233c45994e908ce22fa32dc155027a03dccf881a082ab0a2c279921b0dca0552145c13d23866574ca599f30cc6036c32d88ed243e229c448889711c6237c1a5871f0515196e32d88a71107231c43dc10b1145196e448865b118e04f4cf9888d112d196e8e188e2827b196c463887b027a4fe492b88ab11661194c9c465b8cb6229c44d8883066a674244dc8e3027a5bf407b4883827a03dc1c28883219e237a441c8830902647a441c555027a4fe4448889b129e04dc441489b9166004400b8021003a571c4488011002e04f49fc808b070a226c037838d19ad226e09e93f9115522361a59253228e21cc3b184db8cc6657209ec13d11210566413814785ca0cd4904413d90f604f409988cf2b16196c43d88a7070a1204277990b31a6127cc8f84db11661acc40e8631226a5e0209ec65b01ee0e1400880210afa15d400b81470112229c467889b05de01b40ac87a3103e136cc85885d027a22ac3048c7489b7231cc9384e308e615620a3c011002e051c04584f50c06136a0a3c65b028e069c446819c828f03dc1c280110042007400b8147321613cc84f885d027a571c45992d51155051e4678385070e231cc93940b103e1e8c451814713f622aa0a3c011004201bc8d28c6d028e568c09e465b82c200442ba81c50cb5221e1a894848cb7221c2c18161003a08742ba865b0cb2227a32dd123110e49642c18161003a08741c4847b0aea227cad7865a913f0584008801d019e227c05448878b06058400e821d0022033c0548575110e09fc0e0889f910a22761be8e64910f1a7ccae48858b06007410e8258910722144a7888725ca220a445c87b3192231a12cc2591a3a02a2425d8251c891dd617686b9109510de36e91d085173034bcb4167866a3e4a0adc385219a6252054ca3302b628d405483492881056e0ad816714060654a9b41679466059c8f98a4682cf0d34054c167164202a421b92ca815310dc1458a4114861dd451f80a9158a2d64564477595be059a21bc16702b6066c590428b82ce0a0c0ad417982921dd20b3c167147e02a451a8437148e1c7c95889a5322228f20b3c9431486059c51a888b148a2274523828b147605e438f957d2de50a2e44e8a47146a059c4a18a4302b628cc4d2828b32ea280a145c88b148a05e4b7988270fba207c3d1828a913b28d40b389431486222c1a1815b113e2274397897d14766734520846708da28e451b83f7275a40dc408931f20ba0cac1ae8a3292fb222c522889f113a115422d8a37148213d42fe927b273645941708a3d066a457a445c89d111629044cd980722ce25f24cdc89f113a222c52091a1147a405c41387dd133625f48aa833106d5266e80b881b148e056c4cd8a0301de47c4519499b960640e433180db20625dbc51b84611471222e0ad889f113a116c233846d111628ec51c8a37140615041fb84f5275a5f5440898bd0cc628f482e8399160645a4523494382ce155451a815b128610dc4cd830f1405266e523974b148a1ca40ad888b02de54dc52089a505e60da41988a3323e20d6c0778115065625f49f091c0928728d439a8343260e291c50d95fd1405222e0ad845b08ce11b451d8a39235a28da0b3c88b02ce28d2145da491d3a5f8451e8133093a29120b3c167146505e627189a482cf059c50187a906da0b944d2416782b6059c253855f10361fec8ab91f101b603bcc318a3a82cf056c4d284e30abe206c8ab91f10eca578a0adca3302b628fc08581671102280a0b3c28b146e250c0ad8a3f021628d4be5881b02f257fc0b38a4685170a2c5218179128613d45a58a351336206c5708a032bfe291c5198167adae059a570c28b148613d40ad8b4b02f20ed4570854f034e28cc0a88bc109a52d2e0ad8b2195be28fa570c28b14861ba4519499b8516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd143ec48efa85a28b2476cc4103b6310a473c8e71e0a08847b348e7845e08a476548e39f6208cc6b0480fa30e203c0f481eb1985203e4078ee691c32d4cae948df83b234d455585d914f1236e0089508843b096413d821c91af0ce41998a6a919f20a43b98ed0919708bc1198d1e918f418412c48bb93860b8c4e947258b0215cc0b087250cbd18261e08608916b2c9c5948b3708ae2d022a2c545116a0acc72148b59d0a0afc71a4889916a222471948b59baa375c14d8dce8a8b15146f248b38b4e5f4a455ce2113962bb2453c9792fd225da452c1a325a1228e6038bdb05362fda44acf03056a3fd2433c15f049a0d0a250ce8710ce39120afc16133760df40af97b909424ab41298894913f605474a48958912063a250c1613376057cbdc848f827e466217ccf11044635d20afc1613376162429e889502be59042508659255a187444e415f912a162429e81610152094c44f88a3091e0df474382f902bd228eb9294730cb21874379489f84a6225418b889d86fa05842ba80a8913735b478482231ed5128629e95c52926128244ad4290b12107c29e816133762254a4984a1112f010409d812d1ef522562c4841f0a7a0df40b095dd337656345e180110082007c9ad927c912312e426487149117091c0f89576910b51c418592c09107329449181e1137921ee1a281610fb202a241ac8350442689a41acef1044e34a234ec69d1de234a41198f0c8d3b1a747a68fc28d3b08bc34e47d9b0661dfe72282211cd11b3e0b0860f01511a761168d708c1f183c71b464b85563a122f2ce29053a3e222c4d8851cee0cf40b08029158602a40858a550c6a18cc58d458782c222740544583979e2f44293457d86f23dea2a4c57d0a92160c229845d16b5160e832857d932215f422d845f131515f64c8898908e62d522a4cb630efe11a45ab44db805245b21c3cf4b1f4a08ac6a44385804a3a8a1b8c2231dcd006e00d88a481ff192c054401f803622942a4801f01fe0d2447040ff86e20e1426d8331035e06d41c384a70afa1c7c89d80ff228915f600f88e0870f14bc19881af036a156c41387dd329e0da200fc01f0fb2225200fc347036a06bc1b8838509b60cc41c3801f11c10e1e3d4913d06d203fe35982e11bd9007e0ba838509b60cc400f838706e206bc0da89dd2dfa22d4a2580e305c203fc1b44577b00212822bace691c8a088c68d44db803e0dc4a4c88db09b623841ae88a089b70cd4a4c8345327911ee80b919134910e1e1b88387070910de79f825f1ffd0e261a491430ab90e1e19a81b3036a232c1c38895331666b447043878a5e0d1ca7986bd33820dac0b2850911c2135c07f9a1b0e5e22ec07188af08f2618445a4385803e236a197ce451cea0aa475c401f865e0dc42aa801b035e007c00781b502760684425432f836606d40b78729065e0d6c450437186e2230a1b0c6f1036206d41b0815105bd0dc60d781b5001e007c09d802930450d06493891681a30d0441a401b81a200442c2801f06e2003c00d85770b120de40e688a081a352640d981af036a0dcc1c280d1055a0a6476d4385835e06d47788f8305360dcc7c9428b93e202a209ec56f255503fe3e987db20b645c4c62817e81ef1444a3240d599463c740f38ec081a305840548ee71f2608847a540218216295200ec0110ea63d3c29d84f330a5005e20180b30c6e197406a8d508023004414588828023004409e80ff0a7e21ec45388cf2a9e642c44888ab2546231a008c13d10f64ac40088283061e0044cf988968023008400b80ff08f6004400e959301a204f4958857501ee02a40e28905067a068c73240f7802e0cfc07f4021802e03fc09e80f70a9e0e2418b8f8c802f00742c18017043a04f407f853f3095005e008801d01fe564c0688021002e0e14325825904ea5c321c2c0ff2b2610dc0548011003a03fcac980d1070a04f4958887b0aea09640e081fd1122069c45382f31d010e1607f9593002215d40b0843704fe070412c40ff870a03fc809438581fe0a2c26d8ee481ff237c2be80ff3296036ccae8663070e03dc1c489cd33e621ec4718897265a0d2c43991152f2e224207fc575070a160c32b887b01fe161c46788df11661ae431886d1200115f626d88a6870b04f4c71857d070a231c43d889109d203dc2c183870aea5d8c33188df2de6206c8ab932d11c65d541278658870b04f429e80f7070a1a122bed93f0279136e0b0813d01fe0e14008802109b6538c29e890089b704f41c283892c3a058400885830aea197c0e28161110a0584054837d06a911ee09e853f01ee153c1c28011071211ec3a592f30256128221bc57518b26572145d2b1027b04f42c380ff0aea0a2c367857d09b6235c21b860529ba3fea21bc5e50aea03dc1c2801107122174817928f280e4e141069604827b179409e88b30d3a03dc2f2995d0cc604f4569843701fe0044010801d002e235c45588b311c6222cae3413d9ca250f409e992e91174cb440fd12b26a91a7607b85e532ba652c20183850aea2174a0394a90d3a48ca2f2c883114e0a2c46f889b0bca222c463881f09c203dcb79881b11fe455c44f96d71239207e40f995c913f0d2496f481f913603dc33b828b01fe198c2f288c7103e161c2ba86cf070a136c4718fe522b20d2465d489b918e1794270888b32ba198c21b88b3119e) (q (ReplayFast.packedGroup 6 0x87c68340a993b202a24aec21f12b9004600880a89393272405447a58f4a02a239cc21f0e713a669ca80a882c3058405442cd843e0b32742c21f26e52b0610f8ac09d03087cacf4e7f843e577273dc21f242d39de9f680a897bf087c5ef4e71843e3cba737c21f1e4139b610f8f8e9cbf087c75647c7843e1f1a72ccebb0151394610f916e9c87087ccdd4e3f843e403271bc21f299138ce10f93429c43087ca654deb843e633a4f8c9f10151275e4eb80a89a1334240544163843e058a6f0c21f32a5374ebc280a89ba3517c05443c7843e0f1a6e7c21f32cd36d610f98889793087c5e44db3843e45da6d4c21f32c9362610f99549aa3087ccab4d1f843e557a68ec21f2fcd345e10f99329a23087c73f4d0d843e4fba682c21f239d338610f94209977087c8ba4ca5a1be02a2645c21f33bd321610f943e9903087c8124c7d843e467a63ac21f2e653166c1b80a89883087c6884c1d843e3a6260bc21f270d303610f8c7c97d7087c8614257843e095a5e8c21f18b12f3e10f8e7a9057087c4154b63843e536a5aec21f27b92d6ec2480a896b3087ca8f4b57843e4f82409c21f10252d5610f941a9697087c8ed4b419b6a02a259bd69f01512ca610f9636964f087cb3f4b21843e50ea583c21f2cf124a649480a895f7087cae94aed843e55e2570c21f263d2b7e10f90609593087c9d84ac5843e5312561c21f28292aee10f9318948f087c8314a45843e4352521c21f21f1290610f90668ec3087c3b049fd843e4212312c21f0c49213e42780a88c87190c05446418c8202a24f5c21f201d092612480a8838b087c0e2424d849a02a2122c2450151094612880a8867f0cfc0544247848e02a2125c24b0151093e12780a8819b03340544241848202a211ec23d015108d611a80a8847708ec0544239847202a210cc219015108de11b80a8818b031405441bf843e06fa0e0c21f038106f610f81bc850b087c1424287843e0a1a144c21f051109ee13d80a884eb09d4054464d8c9a02a232ec21f0cb9197e10f865e81af087c06b46538ca602a2328c6510151196610f86588687087c1a1427384e602a2060c0c10151031e06380a8842f085c05446558caa02a2489d8d10151215e17480171546215c5568a67136a2a6c5428e79247e29da42bc857119b2abc38f8a9b322226d2464c1512d99073e0e780a885d30ba45518953136a215c46488cd155e244c55689eb13fa442251fc33727a5244e27980290a764fec8e3902b142629dc542838f241e2a6a42bc01714cd0ba64a9801715460ba40cb8aab136a4fcc53342e99546005c55583b105d1032e06580a885d327f4509401795460f5c55782e910ae26d40cc8aad0e3e254c0b080a900520ce4899801715362aec542485787ae2abc1748a13155a1c7c4a98161015200a419c8017150a26d40a491331536215c92b8aaa90af26d427495ad0dba0bb48f2885734b24f42174c3d7155e00a44da98d905d22954509895302c20d3c17b8db3069a57c4cb3891285d30584054879b145606e41749850947b4d0cab094c10a7a4042067cf21019e248c050832a9477114cae084af25cd28e6c488022946f405cbfd97cb15362a14bea8a768e2f26f438b49d3823e485a470c53b0eb121ae6668cb3044e315a3cdc161067a344232dc7290cb51dd683394c52992238226ec6230b1506061eb8aa909ba0d341eb8aa5154e2a8c38f91b110da21cc89a911513660524461816101520ce489997072f46063c359852909fe11e4277886b328645fca438181074a04a409580e313a62a3a26ec3d714220f5cd028a5284e313743ba879a8023004413841cf8022073a4e4c01113911e9600887a4946b0044a564a3380224fd23d3c0110f4d216e008885a93f300444fc4a2580223d4a50dc0112969280e008972a837700440dd41a9802206a24fdc011230927c600899e493db0044b7249dd80225fe24ebc0112a71274e00890e0939b004491b49c580224c824e1c0113151191e0088646937b00448c749a5802264aa4cdc01117d5264600895b2931700449204989802232124bec01125c125e600890768e570044395497780225db24a1c011235524ee0088dd09263004499f492f8022584a494c0112cf52066008881882a700440a9474380221d0a493c01126a1248e00890a89243004493143f180220fc22fdc0110bf5247e00893c0923b004492549198022445a429c01110a5245e00891c8839b00440e6490f80224102422c01110892416008904291b3004480e484f8022406a2c5c0110b15008e00880228f370f5c4d980110f36241400f83d702c202a435c95ad0672294c42791350e7618ac7768a11032a23648b180c9169124161eb8aa68eeb0584054879b02161b744d3877514b123be14188eb86f2057a46fd93b2efe089449d47ef821629623cdc3d71552042c52d44dd95160f5c26e879b07ae2a0a3cdc79b02c202a436e87758e3e0ce43ba479b87ae27b408589d689bb2d740858b1a87af0a0c13e819b02c223ac1eb99492596485430688df160e19747fb43d7833650f41eb827d050628ac33488eb144263940c7819b02c202a451186350f3628945ee92cb242a28041a688ee87af23acc72818f137613741418aaf04fa28c40b080a914fa01cc2ec9949151668a423186350fde0f5a480d6db151123fe29996bc8fb3) (ReplayFast.packedGroup 6 0x13762dc84dc916322c439d86912dd9344e3ae8a17158e2862226c44d1fb5343e10f990491570b9c17289b6900b201445540e7862e039a5afc2830b11022e7458d13045a38ea02ec05d2646022a02ec05700b91e860b09727066229a43d08a6c894b416c40d87af0ffe58e425292c88e7b1acc01483310e7a10cc5af8a1113421b242718a1724165bca39ec16104ea299c39e8963049a3abc75a86911d4d20be014833113522994536882f14d532de0148331086628444d08a19105e285a5fbc43314092ebe5d68bb105362eba4b8c21700451cf60b086030bfe09cc39e85ed308e258c38589710052258c0fc823702c20c2c73498150fbd2e5e9688e8696bf00a42198a11134245445074b599ec234dc2068f5896a700a40d34b01827e21fa2eecef50bba3f4a56dc3c1011d2b4648b97f0947b054416fc35b05bd23262a988c88bbb3c9c2ee8d5893b72a044a7846908a62d7a4ebc34914b5258e0148161034125863a5834092733c2471282bf1ff524c6aa69008918b3b3c6fd82bf1ee9229e94b83130616063239ec029114e10cc39e8a10913f28042198a1e83af227c73440d381a6075a460c25f1d851e265fb8bdb055230f21a0c3411db61e247c5487fb2d2391240ecf031c460a9c7c347a59e063fd415f8e228f130afc702473d8e7a11cc2378ad08e7b258423689628c0b119c22d8a7e8bbf10cc5324559975a2e5c1538bae8aaf092c0128acb062215c45ae884a8a973d141548f748957405c8ae84aa89f71f4c3ea905b22ae44d48a49596886713ec2a58331196e276c2a584331361152e0148a5302ea00a419891dd15b624e44d98a9905ca5ca49d144fb868e155c2a584fb0ab200a427d89b28ab315640148aa523ba5d122acc01f005247ac8ee8aa706620b941b487d5226a675428484ff00521cf446088c50d6a2aa22abc4fb139d152e27d802914a600a427d89b323ba00a41988aa91a1e21fa27dc4fb08670d1c21944fb8a960cc446e44ab86625f22219c33109c605241729408873b16342154327b15a06b43894277a5964e1430241918b1e16dc0f285de82db16ac32c414f96b262c2049c0931491039e1938d048187039c01080c30cc65ea455c414b8b563a72061c0c301ce0084c9b814b155214bc0a780ef2ede0fdc94291810b8629f433f846d1faa185c7f88a310c6609ca0a7c0210d06064454b414b8186039c010993702da0e740d78277029629940a7868314c2064622d8ff2829f64dc532802101de5dbc1fb8e4f2302537c2198a5d019611b41a18e9d2c29052e06180e7004205b408081af080605bc0c884cf029e052c0a89285139a1a0c6b984ab1f8a0cdc27d44ab8662024c1c44191832200849e7881b0fa60d2429785572f2a26acb7994bd2f5a32dc3d289b684ef144c13b9937032205445294191b26e29941a4819106b6294a0c8c193023a064213bc53d004212ac4d48a6304ee20742f1922a84ef14a4287855704ee297422d918114c112ae65b938d0ab9030ec9b816d073a2a9c55a8a6b018614a429e99b5153d030e0d780c3073a039c0b68ab5004219a40d784331ae615641a18fc50466089c7ff84ab1ee5156655a86691ae6040420184fb849208d40018fff0f123dca219c68329be2b94942928107763a744eb439db26e0e741228432873b039c51e8403073a1ca40b784fb24ba16340108101310606b43418ab91ae63dcc7f18ff9315e0264580439d873a0ccc00044338caa032c6e88b5304e6422a1cec16d14ca039c0108a3d0a8205b42018a6d0866141438e816f122649742c6877514c2076422d84fb084e2c9c594800d007a1564b388a631e424ce49ff83c1073a359a2acc16f0e966584195835b219513ee6889429240510ce2a0816d01ce06bc489858d0eea10cc061c0c3019225f47724433804245e4530843308b629a4a898409027e388a219c4e114da00848578a612656116c43888730ffe45c4943855914c613ec498843314b928f6489854116ae16349c4416d82da039c341819500422ae475b416d832a039c07783f7250a20447278fb902da28f426798be9e43298c5328a6114ba42bca7f92869e3b3c74547845714e93c76236845b14e13bb634d94f10abd0d5e1ab855e9dcb05bcc4b4ebb92fa062a073c0e704f5236e4de878e81cf039c2a086490502290421380f72caa42443ac40e78502290446d80e7312e095466440e78506039c1408a41084e1a8c1a18ee523e23aea772cdaf1f6e3ef47d799ff1aa9236e1408a41035e053c0a58ac511b53b068f88a5882db030c0b697869d773aec19b8a489d7729ac075c33714b1039e14080e721163162073c28101ce00340758a41022e109a075c5ab03821932073c28101ce03ac0d78023139a012c62c8ead958a109a557c58d084528f60d78023139a012c2124a139a82340c1558d74936b44bcbbb490989de4222466c9090eba00823edc33106663742010c7db0042005a3edca67155e0d2455787db05d2233452a89b5142628de3d4836c936b1f6c4a9914b10af04748f847db919a215c557834931de2aac1b687d30fb6455c8b88a372cea2ab2466c2e51369215e55192b11546215c4668aad136a2a6c014813f026e244c1998e16843f087c51e40cf843e033a4e9c21f13a51dd610f8774918f087c4634e9d843e42aa683c21f32110dee10f837a93b3))) (q (ReplayFast.packedGroup 6 0x14cc5588a2d211e1fc49af827b12151fc619b8ccd0f57048c0484533a56214e48e38ad304f21fd44dc89b1134626ac4d786b70a660bc42ed86fb11d221541c587f1241a24d43d58c588feb1fd429c91c7103209ec04848199032207e8ee8a1c90330bcc29c91c706ca495cb9c80732e62330a3fac2f30f570d9492b8279005247741838a59066e3e4a3b1c7630a72495c13c87f521361eaa3fac81f0ec6495c13c802910c267f4402830911ae206476e8869037204cc51689a3145e287c6f187f490d300a441495830da5218640f87630a72495c13c8029090204fc369882905c248c418491f3238e02444308339156228bc4dc89570d7601b409b8c7690c321a409b89b9136e21844dd48699bde31c40dc93e6903f1d8c92b827902c21eaa40cc0290f9a43ac2d690831bf91f3601488291da204fc09694908f570c2401492b1027e519a3b1d08b0ec6193473b827b1d1e109a3b1d08b1c6e3ab237fc3c9079e32a41108c928dc725ac49b43a9930e0ea4762822f1e910ea611082291dc10b7e5e38bed182208945e5426f8a722d5c9c4826f014201146ec426f96ae14e42148163205613c427599e884db3334675873719c9029e05382df0e0a4ac403186ff24ae04fc1369813076a388c4a3826f14bd09b695880a705be1bfc965813f243a143c286925709e61c1403180290a9a4ccc6a88445030a061c13684d323be1ba4371829704ea00349b782ff15960ea4c0988bb1c16382467f89ef18dd1bfe05387052562018c37f470582c2066438246ff827e1b4c59e98131c590dae2218449030e6662053c0a70a72242c1fb8161205612ec6a840a78ec6018c242819d06d6029c48585690a1e580a053c19d0cc2251c05395f10dfe5a348ec83a90476297c13788be8ec712140ce870596ae3544259c4bb0ad11216014816116ae64149588d51031e12ec1de83b50ad249142b08f77088e2b7c00594c11f660ea41bb827f0d3e477c22597cf246623cc9ff444bb20a1a721b5c36b02c22d5c6a883bd1eee1a84223436b8d423cbc48580a70a1e30fa137c46514b9071e5968b33167e25ec5778d851c29018e1b281c70896242c031826f038e029c225850f0d42600a031c70504de071c0538485089657c4b46836b15a60dec1b291d900c614dc1d497d1096614dc8ec8365121a2b4c3b187cd150e1eac53c47cd8f9a286450b8a0b141e282440f92de8f9b5b9c53d8a890f57119445f4763a3b2511c79c44b3a466252a031d21d04de029c0e3844b2d1a476407a806326663c5c1b2890d15a609d41bd89cb09651c1613780a7038e112c07a806326663c5c11d448586d609bc053853907ee374c0b19280889709ec1378b571aa212ec08e856886d709bc0e3870506d613c41da885d008a4a3ca5596c7022a19821b5c26f06d614e41fb9389008a411c08a80cb15c256ea1b5c26f038e090c569837b014e036c01486ff022a4b2c90a866127520d9440c836b062a4bd41d88ab086d70d9440c831502920ec40bf8ab1150e29e454e87ab09ce0e342f18e9b1d121cdc24243158ec62862137c44b16ae111c56f800b1486111425d902f062a09bc34f92b120560ea49198a8884df084c0e3831508962d5c223902f088a12ec266826f15a60dec331871f066e529a137cad306f6198c0148a19156a29f419b826f1566495c9588a8b271e2a8431b9a290d3e3eb2137cad306d61f4c3eb87cd04de25644dd8ed9050228c235ac71f066a1ad427d97e08897112c25d827b038e0d940ce8568896721a443a886906da3d343e9905b22ae12ca43aca192dce2aca259d2dd25be12cc8b58a14903326fc4d047639a262852225c4450a1e071c22591d48dfb01bc232838d265e3372225c36504f606721bdc3470692286218ad2451e5e12ec6c49616838f071c16fd245242a12dc25d82df088a14845ab8b4085bf14ec2a6818306f6585a0e3cbdd15a6071c965925725620b7c18a818704da1bf43b1834908951d8e0148fab066e09d4048876312de33423b1c091090e334218ac2df038e487428785132562495c5ee8ad3088e40bc2228663099e064c1a283150dfb24d44ac99b1129d0c5618a844b93762a2c550844b1c8e29f218ac71f0ec621d43ee833533710b7e0e3921d0a1e4ac492b8bdd15a62ad44ab89b9153e2a241a482df205e39e453d42dfa4ae2a2496589b917ba255c958818704da29ec4c7806f08ca0c52136d21d0a1e4eb42fe83b523b22b8413a8fbe838f3d4c37e88ab15a62acc5ee89b712aa295c8f880a701b60d6c0a8834906ca084c0d9836d0fa61f348ab826d25ba071c36d84b305ba0b7c8de8309052229e430088188dfb3d4c5698bdd0dfa24d47accac712b11bf67a98ad30dfa0b9c9278a5a8dfb2b4c0a88f5908f213ac455924f137613a435c83350dfa0dbc36d84b30fae49b43d1844b21f53d667ac88ab249e47344dd4f5995422b1c4d84f5395a600a45588ab50dba0d244dc82f309d20db482787d30d66455c0b78a592bb60d6c38e83290522524435d8a9e90d3285c5588ab5145e21a453d4f4d929225044aa895912ae13942ed871f24793ce67e88fcb19a227bc6ac48ff92ae25544ac88ff129d3cbe224844709764f125aac0a716a93c9e106811b05193c8604e806100453bd6491832c9dcb295c76dc2ed134d381652a91dd004137466a0829d1a05) (q (ReplayFast.packedGroup 6 0xe0a313c01f0e2d056e0ad95128b0f0dec380456788be4c3a0e4c1e3039114ce2c382588a63115c36c44fb97d6093226ec361148d13660d88f20890f06cc26e444d8052238221cc33d11dd104678b8160874f0b1c35641b5836a1aac2c543678e46440ccee8979272e1b9491243158a6e283a0f9c379160905ee19b817a821f52644f840df9572008205ac38f02fa003c05a80df021e26b44d589af08ca487c1d98b231371043e06f80b509e60e3c0be800f03e60d9c53884530cda038499d8795021e0c545254367820201bc21c8a8d149e0e3437494b9271e024466b41f382fa037c1c7800f14fe10e453740df816a0e3c0be800f0052018c90f81f301be2a24cd88a8081bf00a4007817d071e018c0f980b5243e037c10eca7b336229ca06fc029001e05f41c7806303e602d4965810106ca01bc232821d19ba0d9cc7093032d1e48cc34f8f2e816b0e3c0be800f005202d403180df03e726c44d689ab071a1194cf68fdb01625b2422640df871e05f4007802901be07cc36e84e905e60e9c54083490d76413a1d3c2f302fa0e3c10e923514e50876080806f08ca337470d8fa083e72ac454e8a8714f25a1ca3d40df871e05f400780df158e2a7437e8a7881bf003c10e40b5871e05f400783a701be07cc05a821d958e2a1a05ac0b51c1a29e205ac7350eba01bc7068a9d016a10d20f9c9b1135a26ac4db838d09b208749aa40df874e05f40808365001e07cc0ce8411206626b406f89a088230e3c0be800f082229bc50587f3150d1046208817c81bf585c1a580de8823114c75341f382de07cc54e8a9f136213a4179841083e70e9c1c7800f0052121ca0289ad135607cc4dc4487871e003c0148ab1150e29e40f9d68703e5104636e800f0052153429d87290eaa1acc82783450656189cac88526874f0e3c0be800f14e22a3453f8e79135d0e3e1c78411074e1c7c5469911135d11367508258882300a4007817d074e0d940809385033a0d24bae818706b6249452643a7a70a48fc0be800f15120e3c54a8453074e10441a48fd08823061c4348dc0874f2a5408090b7142d0e3e9c2817d02020d940ce91c70a1e40bc03185130a224e14014818706550c56a5c8486843b2034c90880d0ff2201c3fd838d0a621044081930482fb05f410e921f12ae1c7c958894f322224d20f9c38d089905f610e81f3243e4ac454f836527d2285c4dc800f151205f403184f30ac21d74014948504de0d8c16091c5071e29ea0f9c21d27d24ac438f81f31342644450741f38e3e08749f4875d06f6003c0f984fb135907ce10e93e9256213cc2b085290eba0dec0f988bd11721ad20bec75d27d20dec90f800f062a05f41d3871f06ea29fc27dca3f04f50dd6071866d06e90e9e54489b9152a29ec1b4c0e30a6505f618a875d27d20dec279921f256200a42fe91c505c209ec1b489b9152a2a7c071866d02fa1eb43d19a4886d30d9438f83371f560da49f299cf09f50c569f4921f2562268450799b1142d08763ae800f00521d8c3fa92b110c20c542b381970a2615a425f8f7922c2062c10e8875131e046c1d3833704f50e9e83e8fb70796333210ed6c91d424ea41d38571043921d60cb8e9e862b0c544d04861a562003c92189a11416285450786dd284d1fd6007894b12aa1b7494147638ec657ac36e834b0eba003c95889ad136222ac8fa9279247e26aa3b1c34b001e2a1c46888d5256226dc54e85310ec629e491f86b515611d8e4db92b1153a003c1c78a868a67675cbcb44ad923a1d5a13ccad5132a038c4b2426f8a22657a007c00f24ae14cc4aa8533095a09bc0078279128e4734cfe42798a66003c13c8956895b12b4299c2810ec512b6256826f001e14cc92b827912aa255c4ac82f3066e47ea256c533001e495c13c827b04de25547ac895684df09bc13d87f484df12b44d4853324ae09e43fa89b9066e21840cb9935213e09bc25f901890c326e44dd89b7314226823fac00f126912b600799491269003e007943c84df42f44db40b581c221a454989af158e2a5a007c00f095a09e4760887510c24ac400780b5251e12b492b82790a661fd4080802904de22ec45f8337347922fe53089a9087229b245dca5d066e41f243ac8612562003c05a928f24ae09e408080290c9a09d435280910eee34641368a9514f611644348c6290c314e4958800f016a4a3c92b82790a660404014869f10ea15ac45d827501221ddc43048bb87f214e42b092b107f6148425b80290a9a341445d99b7118d22ee1fd81011d1e277a43ac69f0852108c0229827075921167378844816b02d481a486981c22a52007c00f04ea1d8a430c26d19ba2a5422c8a7a8eef04043bb400f80520404256800f1592060c0c392b10a72158494793a10a4266644ae832a801f12b40c1800f0fd704043f5481994c2116452e400fa562040429c8819001e2184022897690c314e4940869f016d20661fb853915924a3c9d047f5833250f2256c1010a7212b41fb928f0fea058481592b1097640d4af888188feb04043fa481995924e8202ec3f70a720172256c101251e03ec40c84ad1b8226bc22c89aa903314e494781011216040414980fb04fe0404048848718d514ce299902b097a14e4cc9935f12151fd60ce943c8fe301a401145338a72426cb938281205612f4a1e8539238e0d9492b82790052) (ReplayFast.packedGroup 6 0x166e1ea859b033d152687a85491acd1c969179255045a3b9c78887058dee3c222cdc61d07aa075c0b087250b56167c2d385a910f61c142cd833d310e0a0c1bf952302461eec91792551c9e0fac11687931e0521ee30e872507aa1f1e1bf8f4e8e4b0584141983e8e0b166c141988707aa0cf42d4859f0b5605843dd952304fa048c73883eb1c9e1e4c0db8a2c8b370584141865c899320a40968ed087ab0f5430e81610992197c2d385ab0b360c44197459b87aa0584264861d0cbe16ac0eb8ecd000113260b083d50c3a1324c1f85a70b52166c29f9107031d166e1ea870509930f5430e8411015a02ac2cd833d04fe002c32288cb0e4a1f1c264832328251f1e39283d50c3a1044005818f2bca5304244472587aa187420880ad0156166c19e827f00321d1426487490e8a0dcca2986ab03e65d42264c1b302c21c94bfb898b0992131c34f86a306e6172ca2982c30f8d166e19e83d504fe0e0418d8afc88c31184537846f12951186234846112910f560b0887b03ae166c1ea48cb838a058243dc59b03ae22722cdc59b02c209fc562459b82c2162432e81d728c61e6c13e859b1a35075ea14824312ba0584c82812110f6058446581d692d7290c22341d782c2347cc828da906e60dfc13e824303a6075a4b3cc95044232b24b2c2c32ab921ee43d838092bb1624465824c926f2ca455743a987523a32492cbbb175608bc5d9490d9b3e366c3478d989207240c239847114e9240e4a4846d12a123fe56b899712cd23ce1e68e55005a4e7a2e4c0252ca50e765ab8861073915262a490310b9123be7308e8b044238ea474ce3d1a2a08b474648e79c5e0222472ce3b1d4608bc74547f1898a130423f87f08d031a0446ac8d5045208bc76448d59ec2088477e48bf991e08a464b48bb9ac6089c7b0444b8a922ee21d4d9171cc6345411082551c7905360a68d3904663d9a0a6c229044e35a203ec161117601f40cd990480fb22ec03e80f302c222fc2258161005227840a683a8917f0dcc45f856923aa12f4b9748bf8cc21df4079887502c122ee03e8161005222ec3f6837f0c1d1fb63f69a10829b058432e80fd06ee053245dc1610f8a00a4a314835906a3d2a3e2c16101e6197429d8705ad02462a225c3d7320901f6170807d033642b41eb414d8e0a239203ec0f30dea0584225865d1a3e1f140cc837701fa05342e696ad1ca263e407d802101be22ec4a5893f129a68d403e48bb852637320a6c161089664140798029110e5a040a6488782c2518445d8160829b0584079844b0cba0b84c82853b0052153491792550eaa14740b08e6d02991eee32e861b0f751f160b0844b01e6485432e47bbb32e169cc1f47058cba305c2d3912d29bd112e0b0802908951676816876b15be130c82b4485805214ec48a447596ae0c72130c8e70f7503ce168802901e60a0c0078161320a098423a990f0d46183a23ac26105a203cc23a86a3321d11d6168802901e60984141800f02c264149c2827f0dea643caea85a51bc24d8a130c2d100520a0c0078161320a09fc9c286610dea09843cd859d117e4d8a130c2d100520a0c0078161320a198437a9215117e1a720c6d22f11d208cc1138f6e81e70b440c680f307ad06360c6826105a2198437a921508ea18ac34f961f127e25641a688fe88eb00a400782d102c264149b182d10cc21df40b08bdf05a2003c0b099050052183a0c6c2d112060b441b9818d0a264752130c2d104c204041b984750052221ca1844758e0a1f12130c00f02020b440148261090a4754288851306e60caa130c2d1270a0404330877d0122003c0b082e101f6098423a8293020203ec6354475820264140368475320633b2130c10104c1232e1419904917f341cb1548bd8a76546c92242d185a21a8c0cd800f02c26414014869d05a209fc63e816085a309fc0b082d117be0b4445e837f0336003c0b0990500524ac434e861d02c6197ca6096e08fdb232c6a3822d1dc116762d7859d2cb23782168c8bd06fe0ddc13f819b001e058401488bf245e0b44c5c87ec917f09fc0cd800f02c2641445f88d5158a23a669f88e1845235c246ac233044e2b147b848bf8336003c0b09905005222ea45ec37f04fe066c0078161320a00a491f879b05ea1fb445dc14d117320d469f414d829a05823f6c091320a1fb49f38ca685eb14ec0b0854d3282564473642d186fe003c37a81610052471c16885371a0e1a8cb15922e85a300a47e1819b02c2003cc82802906fe09fc1688d43045608c47a38bdf1db90b460cd8161001e6414014926b04fe0ddccfe91c70a6e14a40cd8161001e00a4a4282f511722b7c350800b1a420b44b4b48b98d4a40b42e68a2f0c6e41d457b487587ae0a223e2d5bf1046017cc92400d837a06fc00687c490d338fc2b9900a90c3058c00597ea8eff1dfc749480d98fe088463d48078e52627ca2947f9a7fa17f427a9139007e35fc7e4973c8feb56f49af44ff869a13fa3f9c46533d91eb633b8a248f3f054c91c802289ff57fc40d94bd09fe13f43cf47a39d263ad41178e448f2b028478b476382026412252c00f3209113e1fa844f068e038c252817f2eb212c459c471786965042254d6f32cea12a49804701872e45ec0a292010d8a0fe42c546fd8a5a61ca1c7d2b1071d1b6695880b48d6b115493a951c8d5b14dc84643838446)))) (q (q (ReplayFast.packedGroup 6 0xdc23c8253050255ec2e489b084c707040ad847903c641e428d84c10a1a12dc21185632bee094ca748793176d094e0c981c1048e010c0ad803708f226c482385c88383078c23c907902b600dc28d850d08562a040f1847920f20b5a0adc03708f2078c83c851b09821434124825303821a7cac884431832098c21282cd05024f640ad42cd88f22a044a789db01662e12131c1c10d46130c260851b0d3e110cac885ab006e11e40f19079035e11f4286825511160a042e589ed09b50706ac8824903822c9c13141c18492064c26184b70381098e0c999230c5600dc23c81e320f20f0c5d38b7118420f544fb89f513ca23342ea83cb1dd9094e0c9825317d230145d382b7187500de01b8263059a2fa416843d5ac863012168c47903c641e43a040af8242684a01bcbc104c609240d7851d015e1a7c01b80430242033c1bb9a12806f098c1248861006d02be1318249015e002c0218163006f0b3413182490b56064c23c81e320f211f426184b717da00dc36a81c1835a1c6201bc037044e2e0c2418b74815f098cc9182490b5606bc28f851d0982130c25b81c1040207c42e5969306560ddca2380af0242069c8159904859b0b3413140af8a3e146c05742cd964e0922131c47908fe140c13140af815e1fc2131c47903c641e40c982630a1a0b4428e82cd0eae5f3a16eca0914fa2c0c53a426387aa0b340c9847903c641e423e847f09861314122826306220c2c14b8bed05ba08ac0f88b8316ea2d8c241c48317150f56166819308f2078c83c847d08fe130c26295f72d2a5f3c14b96a512b607c4c5642db9a22091a166cc3307aa147c28e82db03e241cc5f6832d048a3204c56822b05990b6e23c847f0a060f5428f851d05b6620c2a485af2df20cb216dc51b0a1a11e40f1907907aa10ac28f851d05b608d4122832c85b7064c26184c505b611e40f19079035a155c5fd8b7d16d62e6c5fe840d079a04dc4f1455788f2078c83c85570f8a04dc14e931517e11f1623c81e320f22e7c5d08b69081a0f3458b455788f2078c83c8b8316ea04dc98a43d5835e147c28e8043048e55841ea855704c60cb483980a104ae1fc22abc1932ac20f548fb847903c641e426184c5183e30045d1969518562dbc2d783cd02ae222c16d89d487ab60a412342638052155c1be958e8327064c0fe8e37048d064e0fe904503260914c569883190231f413183d508fa11fc26084c3098a12dc166831106160a5c1618bed16fe096c5bc426388f2078c83c847d08fe307c1318b6f2d2a30ac14b82c3079a2f840f28af287ab064c0fe8245037a002cc1e857104563c5c5f6419383fa411423c847f0326140c1ea41938a3a14342d7819287ab146c286847903c641e40fe90450856147c28e847d08fe15241ea8297046a56aa2a4c50d0a3e11e40f190790a3a146c21583d50a91078e0f1908b098212dc10081ff07dd1d262c682448e4b02840114637898212dcb4d4549846a0cb226dc9db18510f5628e850d0eb2136c01b969507aa08cc5c544db88f22a0454f8a630c6e0cdc60843d5806e5a541198b7509062e0a168c03705a22e941578c0285a30ac415e8b9a859b2dd45c582ab16f5098e5d18c3105562fca0f1c4c1096e0fa426084b703af081c1f341938eae5fd20adcbed044e2e3203ec2010e3101b60b083d500da064c1be837f03ae066c0f1865d160e347c03e85ab307e24742c684db02c2345c90f947480fb0584c81807d3236056c0c7813f026e098c11182271bdd098e6fc822d1bd1078e0c983d503ae066c0b0837706fa01b4168991b290a48720ebc3d506fe0df40c9806d02c20004113854904c6042c0eb82cd0cba09fc35181d11e963dac7b28f1303c64dea0ebc3d506ee064c0b081d700da0df4000822728c63d5c2d5879b17a207c47b982671e25166e2338473129515261ea837d00da075c0b0828304fa19743cd946284f31fbc5534263950602cc4a8419384c61a7c0b081d700da064c13183d506fa0dfc1bb828304fe15243cd865f03820024005859b0c361a8c192960b24aa60140b794e5300609e467d459bb1724faa131c3d506ee05842a48c1700da075c69f8d7304c635620c9c06d07aa075c0c981608a9305842d5806d07aa075c0c9c37d117101b61ea81d702c218742cd81950e4a1d240c9865d0cbe16ac2cf837f04fe4fac92a8a2d02c639c44db895500da34844768c4683270f5419e8749232a621c392859b06a206540cc855303ae05841bf9523032613142a488070f891526a918d1f0a911f160b0827f0f36058ca6088288e93166c1a885530c3a05842d3865f0e92548c9d98e6c8e4b0f541bf861d02c21f1432f85a70b3e16ac1ea859b032a075c7a7991b06fa1c923e2c3d50b36065430e81d702c20cf43e2991b0f8e53e4c1f859f0b4e0dfc39247c787aa166c0ca81610f8a646c0eb837f0f8d201e29f8e6c8f8f0cf41a881950332154c0b08b5718ea1ca413f86a325ee1e6c26287250e9240fa3e2c33d06a206540cc855302c21f141bf952327d62d5c3a4948d23e2201a3e2c61d02c21f1cc1f459b8b361f141ea819b02c2232cc8d861d05ea0f540b087c70cbd232e2cd88cb0a7605842a681d712bb2e3473648cb8b3600a430e83d502c2197c2d585a711960dfc41448cb8b3618740b0865f0b4e16a4ad394c102c521ee5ec8bdb0a4d) (q (ReplayFast.packedGroup 6 0x5452012c6e30dd2009438a46e380520df40d34025b15a0094285821ba29600a44b88e451d0e545444f829103ce4f2c6464025a296278c374871910ce1684c56915b0bce0244012816102b61b8c6464025803e243c1a1834f2786162c36b8025062266fc10d82d50ec2054a433c6a310cd278e19e99bc8c8f191c03649db8052068c43f43f980660264c1d840d2c79026e1fc809a93af1d3c84349d586861cf24e7c445169e247a4e5c6c50d9a162a325d0bf2b890fc656483f0853f0284984429d8c960a7c6f2829d1ce50a7e14f82b71ba926fe1a1823c8bbf00a42ef8a10842b102c04c821493371a443458f9c932f32a41158c4c859b164c1664995939e0cc45248a590a5e269c4eb97de931b181453f8a8508ba09ec4a5498789c613844db48cd805223342198a11142a286497c8a0e919b2334534497983fa32024b7c96f302525de504843314b9192e735864b1bad1ef61048284835700b41e680530f7a06aa4bac9750d221a3c78549759dfa1a2c77f496f8866268409b8a0e92c71924036495b8d063fca380c4ed0e020e5c2f497c291e304840ae48a582e6404429380ad11bd220623c977a8d4f228c61a8bdb06222fba12dc33f005205843538f7b06160c444ad8881201622944b188f1168e3d2c7ca90dd04b63c7a452c57b0ae609ec139860691031a9c0b08029114a22044b1c1a30941229660a8f7b114a258c25048a58616452c08e85f88d4f1a9c014896e8d4f1684841895b0da6120435393b921d64eec87383c103b225d40b0802912ee499c13988a492ef05845a349759dce4c747cb497183422e5a3b5c12d061656f43b5495b92b646624b7c16104ea09ec402997e92b71684126944b21061d345ad48f783ba3302466c02914c6233453648f58aa600a40d18bbf175a0ad45d848ed9422119c50542ed915629a417689a8919b4be453247a1805229943d08a6a91972fdc52448bfa64a3c5a45cc2e111ea0adc14f8e008283011c10285010281222e0be89588bc3587c70980208877149c43d82bf174d0aae155843a859b0f342db82cd0bc11f863f085b703ca54d241cc1a702b920c61e68fec81cf0c3418880e6803b14ec279802918e6007436081ce905b51d436a983f2855019e033806521de59da03cc02b00f2549a17cc2f91ee920465338a5f08a22982403d0070b150dd630b8916869b0d341ba47ff923a23643ab46e382021b8c21989748fdf00f4ce447ed9882235a3bbc777126a252403993e68fc7010c74247c7907222fc1178221195d1f1603989348f7f362c0828d1a8e83251c0598a5e8e7f3c0c1168d668def2ac419b8a688dd71ba427987188c6b0c0426493b68b97245c3b445c99f4a08cc6a4459d83d6077c650455792ae064c4ac45498a1e429a28ec0a11c6620a2281c22d171910c62188b2e89b73c2476181e5193500960128e65177a3882241c0252a410aae509822b20023e241558e2888773d146fd82ab1ee910ae7878f73044635ca1eacebf1e0a079464b43c386fa0d0a0c8c7c30fa21efc3f183cd1caa18d40c842cd879a20b441887e30f0a39540598038815f0b3429c81c1015d0b3616683c304d664146d4812123ba4afc0128d8732090f0e16b84bd03821da428880af815e475216bc56902426412166c65d059a1c8c9228c1726b90b3632e85a72259098e05080d68383448437886eb02c200a439783532c3e07043118f170b3a006447b41c180520d4c39791210de21baca26419b82c200a44ef4179a0021bdc7fb404da2460134c2740d181a237f203ec1fd00f904c60148b4c809b13cc81581c1009a487c39f404d80522d340bc81c109e64ac49658561023a143c2889397009a4c44131404d89e615842889103272e4b2c0cd92b12056007c0e086e5271e0b5c098804d03fa0d7417f4131a56213cc2b08511272e19ec166404d80524b2c090825909e61584289850f023a048c0cd92b117022044222813f099e01341e1828705fe0b0409f813112e10f0e34e827285af1b9427985610a224e5c965812103360704014974f0e320cec84a984704e6477404987ec859b05e40e08263af6a04f436b417989e615a490e8511272e56dc8818373253e447429b850f0052098c27981c1225a40ac39f820b05c21b94091811d0242065c16685f713364c4412c8ea102f2281c52f8a67135229840a483f501c611449ab417982f20b5a168c7ff087505e69198a0b02f229fa166d13105a20b3416bd23313590b469198a6e859b0b345178a89131e2ab4039846319a50b3613680732466288a131d5b7253e070410582630a2232e48244263a176440a129c8ff066a257a0e0d12304a60704a0b8263005224d4958819d027e04d44a74263a23613cc14091dd05fe1a849cd425384a613cc8ee801f06ce2962129d12323ba0cd452441c1a82e448c08097d08327064c49f833511b9064e4a283652531056e0ad8945021600a40d3914b127e10cc4a3415b8052254201bc479006e063c0f181c102b607fc08f8d3b1d1d056e0e0825302422d4c23c81c104a6048412391f702b6078c83c851b0a1a5584131819304522fb4211963483270704ab091f702b600dc0c9847903c641e460f8c0118562dbc5d183cd02ae2792131c037032611e40f1907918122db44c68c0f079a2792129c1c1008611e423f814104c6064c0e0824702b6) (ReplayFast.packedGroup 6 0x15601d81610112024402a80592cde1b9401241c5898e170c429409397ea2f641538ba6804b00a40e292ef0382007c0128499012507160e0801f004a12648f889948127452c4ca4025804a071404982e105f629440148a53066255d2049c1c5004a00a409f82051bce069c0e08e1101260b949e389b3136226ac41992e52222030c4d641c5804a081409f81c532e63842012c205027e298c5248025038200a44d48a65149245446f381a705f64f1c8888a5d01864b9452f4205864e04dc528802506620c9c09b80291532604cb9f8a51040a069c9e38a7306925e44236828115350c9e01489b31362405c41387dd1376604c19899b8840b604c0e08029040a26cc4d884ab13460c9c8a58092864f3a1c17d89a6840b0b9409b8e8714a20bec01241c1805206840e0813f12de379a0e0c205005206840e08343048a39140e58de7057e32dc417420585b2081424e834304890b6601481a105b212744ea887e85b300a40d08e4503b213bc24084931d3e544c1a1824d0e7a4d2c75a832f081a430468d4205808e0194409873c839700a40e58205038a25c2102c0252839072e01481a10942071601282fe838313bc364853f2a26522c845832e837f011c10241359c5238ac3458e24803b00a417d813509ee00720cdc4bd275d06666df94471d4906360fe8bde831308bc781413585f61baa04dd21f001e13cc16b809a81eb0284560409ba562005cd04809b11ae01340078017005203d405a9a2313765cfc68040f58e82604c680409bb412013400b93e92562235c04d80f5016a151a07ac017005268ba04dcab5016a29aa04ac0950e2500d62d380bc802f00a40e083d7002e026c9c0803502c2641403686ce806b005c04d911f09e6198401a8161037e1df40d68af0813706340b080f5002e198401a80291c7e07140df8b5d007a1df40c7809b07020d3c4d381370396089c67e40f5802e198401a81c107ae05840148199031a38fc0e281bf179e0024005877d031e0e0409a8935190603d40c48822831b005c0c68029002e05843078199802e00d40b08b5d031a066c56580170cc205840c684850da600d45ae80290b0206647688381311620a20ccc0170cc205840e083d70efa0a240e083d7094a05820c6d43d00d9034600c8b570c4a05c42934017a562066401a81c107ae05840148555031e04fc068858d038a06fc04d827f002e06b4af882d900ca0c9c0c688f901be5dbc036867d1c250c9e8dd82d9806a058406881bf027e026c01481f106ee06b45ae827f0efa16341d1853b05b2327c3a28327085a632a1d1c6d309e62bc204dc03502c206fc13f803502c206fc5ae809b074614ec1ce82d8874700d40b081c50016246c208409b838200d40b081bf038a002c2c683d7005206b456f81631e2e178404d80650cf9026e29c809a864f00d40b080d1037e09fc81582d885eb31cc48c42d98a761df401a8161003e00a4036875305b220b42798c72831b070401a8161037e1df45ae858d031e0f5c0148e9d035a2b9434186d7334a01940c683a281a30dfc3e68377006a07041eb816100520344c828539251e4e9490e86d50d561cb216cc0290a7612b2068c37f027e00a416c806d04b200d401482f52fa6034216cc035005214e416c86d3110251d448a87450a720584014854d1a0a221a16cc00f0a720dfc09f803502c200a427982d9064e17b40688035003e1aacbe988d909090c9e0078161038221d216cc01f15e21c6472f86e70ffd0b4e48d8f16817b187432c403582c20b4c6f5813f03821554193801705b200a416985af0b5616940b0858d1bd615bc1eb80350c8e063cc8285450efa02f4241467d82c264140c787530d760e8a323c03503821554193801705b200a416985af0b561d4c2d281610b1a37ac2b8856f24b619f4709818f13fe04dc6ef403583821554193801705b200a416985af0b561d4c2d281610b1a37ac2b8856f07ae063c323990524b64a3c33e8e810069191e0b082d31bd6063c0e08555064e005c16c80290b5e16ac3a985a50b1a15c42b783d730520dfc2a2925b251e19f401ace1313324ffc4ff86bf0d7600d22a2c75307461aec0c690f51c250c9e16c802905a616bc2d5875302c216346f581c107ae003c079818f320a646c09f83268747646c193cd4b06722ac216cc02905a616bc2d281610ae615c400f93f109e62694389800d06fe0dcc8ef856285a70b4c03685a7003e15bc2b98647074607041eb81610f9a1df414442d38ae2058401482d30f2a277a169c16100521a72114c22d09b5086e5a395cc8303353445d8233045234da0aad86b0ea501961009912804b009403283790302452c10d83430e520de41a1889f03723914848908b190262b48228d1b09123a7ca89920302aa3ad210dc101049a092c11b82451c8a3ad47348d1b00620264169983a830301941bc80250052047495e4065804a00a4032811d06fa4af2032c6e90302086c1a7966305b20b5438c806515d1060618580250dea639c10d833d05062d7c085818084370c9c10d40258dc6278c8a5802506f20d0c126824b046e09142a28eb51cd2346c38a983b027e1f242409069102e3a7c249c4970926522c197471586f21b8c4ed884b1c8a227c75482c31d5e077c72b454589de1c3458040258dc60094277813f0e2a1514193c32704891c5609f86e3315a))) (q (q (ReplayFast.packedGroup 6 0xee01d80050126346c7348c8d02b6040c6c580a30aea39141268eb530761f243db987d32025d3486e8eae8147091401d80a301260d0c0ae858d035a0a143a58b2703fa1c4cb388489321e2a72051c09302c20cf40ae857506f2411413f815e80ab001464d8c79057e33aa01dc03b02c2338485f805506fa00ea02ac16101260574a1483792a2900ee0498029034e00ec02a82512852057202ac0931cd200a443f95151096229c18587df054e0b4c181403ba64a38cc1254005800a092cc41800500aa00ec0a08113023e0d0c4e999050d4e05cc39480a31a3a150410f887b05662e9a089c005023e620c0028055007604a41a181130e9623d2094d88300aa00ec0944141b106001402a803b0126301c7a58ee7044a3e9408f8113025313ec8cc411386861d1c6874005b106001401d8d491a520acc14d8d03198e350202ac03b000a024c00f816100aa2e3c6a498831a5214cc15a829b00da35d4c98874b06265254459885b02bd0156c41805501260584044c37d02b9015601d8055112e466202ac06d02c200ec00f85a70e96057c31e8089047a228c1418d0f1c661494b7a885b298100ee1bc8055023e00ec18582a71c9900ee02a8b532df600ec42540b9823e0a1202ac03b000a08241bc80550406284c18582a706110156002803b040a0de4104830b1ab2024c69f82ff058666a201dc03b04120de4184403b86f201545ea803b0172044c85f935b027e009409484ef0dca1c4426983dd041d044e002805504120bfc3748cc72bae34a41038f23002a050202ac20300aa0bf409f8025054e0d7c16c405586f21c343838bd5007602e402a812311cd01565ea870d000a1c1c101803b00aa346c08990bf1f72072a05cc551004901565e188e6800b02e41118161000a082411b8b531c9a2f0c02a4237846e024c1119883000a08240b080b90052068c734884b06160a9c74a830105a70b0cc0a4237800a082405c9219000a08dc014822302c202e40d388a73106212a0a1c497027d001611181610172620c0028b53172d00161118161017200a40d38237044609340b080050172620c01482d32a2a00ec09690b1028667d42408eaf1d3e3ad472281e90d850b4e11b914b2196507444242378446058400280b905a6082411b830885a7088c0b080b931062d4c2504223b10602c4049889d04450a3e04982f8847b525411e97d281130224a25823d2929088ec4180930162237c27d80b13106024c05c828503ee237c147869f08560014169822311810a3ec4180930162237c00280b9051e13ec169822316a63912147c0b13106024c05c88df051e082416a428f850a0cf447540058172620c0588093000a237c10686a3051e0a1416ac33d02bd001605c8161041a0014350828c800b083405c82d500ae001401f83e30119001604980b1049a620c186868905aa4374106923306223dc47678f731e263d947ae85970c2260d4c0e883703b641a47a59929102e62041e08481118a656c0024311849a02c4919824d062e10dc04c861306210c5e7f1825f1e550c462cb803320de18e2186c20d02c202e414642d581260b54a7e8311061a3dcc1348f128623024c6d08dcd04be365a186d88302c2083405c828d0d120c341328ff2861b184c20582651e1e1664b87892a85ab09340498f711ffe09946e540b985aa620c05c82230246391205cc2d50172093408d8dcb04ca3ffcaa4825d1e7d0b5605c98830162024c7b8824d024615d2169c0931d9e152c7ba88c5025a0ad47a58e491c9a0e9c28040b9b10602c4049862b11be046c13d82d301723b3c6d08f650b3224b4205892b0f221de4c1a8f732a923c4c0ef81db1ed63d2c2d183e30b723cb205cc1230172102c75340b98132620c04980b10c56237ccfc9883012602c431588df0246040405c80311c890b4ec41811b02460b4c04980b10c56237c08083f91cd10b4e0498f5d1b72099412e8fe32a923caa15bcffb056e389211bc9e70129086e7f282b71c39024e0498236831b00c449840e7987a21ec15f8ba88127024c0738beb0319039e049837910c2086c188833d1bda039c0af421b81264c940b140938622024c0c6821b0af9024e1698319062e0c345ab8093102616bc0058adf1e2e40b42c080250da21b543a6951b0e71024e5ab82d306320c5c1868311003e0b543a682a72a36024c0508acb0ae215e42c0947511022774a3e80d7208e108c09084970ab1024e18682d305aa0a9c3a68b5706320c5c18886652fee51d478b94c1138e024c45242d586860b4e0738589067a0df41bc8311172e0b6c1ce88130a7a002c16940e786220de41be827f16c6039c78b93251111039e19e85712fea246c13f8b6306fa0de418c8311175e222424a80e6847b007c1ca84ef100d083e107808e843706341bc818d06220df414e818d043605820c6c30d054e063418882d5053a0cc410d823c85ab0cc40fe8308831b0cc411e818d043727ac45f418d866208f4430841107ae02c42c68311061a063483982d5078648ccb38821b15011046198823d06860f5c0588331047a10362a0839c87af0cc418c8311081a0f5c9019429142510364df833087af0cc418894f514250cc61988236874700a40d0832e86630c443c4834106320d0c09f84790a7e039a193c62314650a9ec738024840b350469482a71a050226a2597d32331) (ReplayFast.packedGroup 6 0x3c741dd94e885a70a2400280170efa067c09f8abe859b00144ef891281fb001428c927710f502be05780fd12260ddc3ec40af800a4bac4899a13000a244c05782cd0112477439192eb003e15d408f81170832107c477800105a64e6472f8287139e46743ed88b485a72d1c1818e5b044238d2166c00525d6244cd098913056f048415940af800a47749758913243e02bc5a3830310690ace002946285570014c5842a7800a454a14fc00506022af214ed7d70b150a6e2df84cb0e121c3cc2b419182fa28c2094c00528c60c8c01a919280ab0014a31816301562d5c2a0872910f608b45c7895c805b06ac0b0802d20e60152016c79b02c200941bf802d1456488c517402d805a08cc6b68c5703ca34c2016cce51fee079479f402582c2172401292b5046604a4672402582c20644016823316c600920d5c16103b208040f881fd053617240c8802d046633947f08ff71e7e014c47980b3035500b66af8d711ada315c6988597079a00b402985b70f0106460b0829d0466357c6b68c571a62014c0c881c8853b33940128157158638a214dc16100da16ac201829b081a02f214dc00510d63d74789825b0fc23952147cd5f044e3d7212dcf6b044e35b2079c0f3002e096c026895481e703cc102825b9116251a12bc00519990006002800084a300149858ef0849b00146658cc518921844643424b800a3c92122c0051de108f6002821904364e4a11bc55712a100c601892c484630114742422596ae4eb2111c3c10969087e2ca85b50d1e07ac1e78e4a843716840da420f800a3f0a103c005167a1b4c7e08d5304623bba102d1dd1289059e00283650606059a0f6c497092a0a7a0e5c0050c36187430c858303962f9c84341cb800a2f920e0c005040223ba0bcc0051e063edc1108f6482b72be40858ae682830014bba412b800a277c061c0c3050a001404980a11c66290c414820b0d49044e00287528187001434e80050186277a06cc0050f45030e06c80c281cf0ce455340d9800a0dfc3d140c3800a1472020c0410e25026600289de811300147594041800a02242ff8aed10520104264801f0bfa179c2f88891221e026427790ff099a1ba44de890f1c421a8412b811f03a218a40348724813300142ff808915da20a426494c281130224049c0050d3902262ff8c7c80f700ec02acf71046634fa01dc22711c100e649083f0805311ac2348aa2804b33947f08ff71ae23cfc0bc82cc800b00e40148161000a505c01240058052058401d82ed000a09cc1844005805200ec08080050126330c7a5824b048a352412d8ee7013252bc7d140398052058401c81c123ba232a01cc029067e00a40b081130072281c2ef8a1711fa28648ee8bf6807300a40b08433067e1e82014c09301120d0c06180d90072039c014805500f61d2c59386f3051e3dec15a831306162f644eb82a7183a1c14089ca15086629a203dc03901b202241a187290126237c56187510a7e04fa014c03901b2024c03d8089005200e407381a101b2024c593857481cf00e406c8089068600ec00f80e7027e1264176805510ae0c0a073c0890072036447d914b004a2d1c181805480f725e446f405581260e1c6a48f4b164e0dc201cc0550256015406c803b000a0494044834300720c4c3a5874f0e5201ec0738b29006e2f5c293407b8076030c30d807b158a16ac140983e80f7015406c80930ae90156044834300f61d2c01c830b054e030c01d811323325cec044834300f61d2c002803b018600e408980550f4a024c06c87290e9e0c4c073861b183a226c1e7811d061660fc59085a90bf20fac4bb4113823a0c2c0148ac505022c842fc81a080f7022401c830b054e0364061834300760404002809311be16340d6811d2466044cb388a8127fe01ec00691dd23e2233444f81ed056d01ee04988df035a16340ec81fd070e086c15b807b05ca2cc2089d8ad10261d344fe905903fa07c421694a480730364061808906861ca401d8101012605040ad88df039662b40fe83871ba2044c01c85e48397024c155415b80521d3c3a5896115f62ca42d5828103fa06b408e8bd1307e1fbc30d84470f26056a0a0c08906861ca4095874f0e96258457d81fd053904ae049815c81b303640a0803a81b3030c0448029025603642a981a1178504ae01d812101120d0ca14874b10fd039e07382050a4d030e04483430e52150406181cb285210643a5812b12c20c4c07390c7040b10ec61d412b8186072c04483430e9650a401d80c90e525584860812b0f12431a0e5c03b0186050604988f0818700ec04483430282081404980c311be19240e542058a821ca400f9179009252ec50141cb81120d0c04988df0e961ca401d81cb333e1dac1d141cb812600840afc683157210aa0a0c0c301120d0c04988df0e960a3c324863f0c9e1bcc2a08729000a007c014911112c20c4c185843b054e28cc1fb841500421e9478e83eb04160c22061c08906861634061874b084d030e01d808901860d0c2a0877503fa163439480650ea2193c31f8b272ce2057c18581408187667c061415f8052068414e415b91723e820a0c0890076007c51980c305da2332044c093011210e401dc6e3007504a60f68ff680731d24049824504563d740d68f6b2fde1fa43c383cd03b207c401c8f12822700140498cb304563392051c40311e5)) (q (ReplayFast.packedGroup 6 0x5c14181611cfe09f4874815b154a042c0e8830504f21b42012c02506fe022c0ab80f501460094016816106aa0a240b18e43006a0bdc00c8297065d022e13f80a302c205540b18c7502ae00b434f86a301161b3c6908d1b1c8a362c75b821f191905560aa8157814600b40b0824301b10556016835502c103d60b080a301ce00b407a806d019f150402ac0cf00aa0e0207ac1610146039c016835481cf1ca412186473209028e016802505f20582012c02d02c2009404c80a3002e00940168161033e0362051c0e7002e0094016816106a205bc0498ce10002028c07a40e7804a00b40b0872902a9009600b8024819f055c0574025804a0cfc067802d02c20acc18d815c804b033c016816105660094073816d292a00b40b0861d117e46620b6c377005a0c940aec61d00da0584a258f7b1e2e07b4a6040e7804a01b4016864f0c7e15048c580e711021ca42a080af02c20ddc19485191a09039e036854101ce462a0abce6d00aa0dc2073c06d0c7e00b40578161148a0c6c35585f9033d033e067824301ce0ddc19240e7819e005c012806d005a090c057841908420584a4a81570216039c18b8245056a0c4a0abcce10d5e067a067c161005a090c16c402582ae01b4016802504fe05840678f4f017a05b40ae841f0e2600ec670864b123505b6067815702c2009413f8f4f017a00b4159802502ae01b40b0827f019e00ec7a780bd224600b421086030042240c0e5948d03810576159816082af009413f9123005a05840ab8099012602840108e7b0f96240a0abc33102c200b44498681014238cc0c48e1e819f009401681610e52033c0aac6470081033e0b0806d0c7e02bc2a081b323160bd425b84b91cd90096012850a80773d3c32c4025805a0584012803b00da3d3c31e86a312c6007c4de871909de5f4c09f944a807700b40b0803b2fb20106c828092807709e4000403981260582016c017001a058471b802d069e058401c823f1a1a05cc01d832d13fa0ddc0fe88690a6500ee016803902c200ec11f837704fe1ccc0b6815c8077010c31c81608073005c006402d802e003411f802d090605846708043035e033c290832500720654357402d83fa0cfc00b819e804b1c4c3518040801b0004012802d0076058400680a38216039a01dc161305200042c6827f02ae06ac593803a805b0584c148001035a16340aa4025805a0584c148001035a163401280a302c227645ef826e804b0584593802482af0584c148001035a1634051402d82c260a400081ad0b1a00b40aac79b0c72011c051c1fd03e209fc0ec81610356084c113803b0c220a3c12d8d311a92340c036805302ae028a016c18f02c260a4000858d01ce042c01697cf001a09fc0d5822714b21afc6ba402d82c20094593904504fe07f4430816d064a246c1bb8532804b0584c148001035a16340aa807b007641cc016827f004905560b0837303fa2f7c1924005800a055207ac00501e91c16002979a8de700143f646eb800a1ed2371c00528c1060600281808dab0014b9e4635800a18d2368c0050ed91b3e00288e88d870014472408b800a022a35dc00512490b7e00282de8d4f00143fc469d800a1f1a136c00504d90dae002836a875300141d44261800a0982340c0050d0119f600287ba8ccb00145aa426f800a09ba32dc0051de9191e00291fc8c7300146e74629800a4502309c00528a5053e002814e8c23001443540cf800a033a307c005166d17c600288c68bcb001447145e1800a233a2efc00526a502a600280a88023001400841cf800a073a2e4c0051d3116de0028bf88b6b001472c4597800a3a42087c005021d162e0028d4e8b130014cb84581800a32922bec00527251566002959c8aaf0014620454b800a26222a3c0053171151600298a48a6700144b644f9800a13e228ec005304513ee002915489ef00145c444dd800a5daa265c00525d513260029498895b001460944ab800a5a1a250c00529b1126e0029614893300144974495800a2f8a249c0051769122600290cc890b00146914483800a5212240c00509ed10ee00291928873001426e4437800a37ca219c005120910b60028bcc885700147754423800a1d5220ac0051f5d10460028758881b00143ab43f9800a36aa1f8c0051f690f760028fba87af00147e243c3800a36b212cc00504b10e9e0028c90874700147bf4395800a3df21c0c00518350df60028e0686f3001470b4371800a3062195c00506550ca6002832886cb00147d84343800a3ba2196c00506590c960028324867f00141c0433d800a3552198c0051f6d0c660028fbc862f00147c94313800a3f1a188c0051b5d0c360028faa84f3058419c827886170014749419582c2322c0ca8151108901ee002807b32dd0bf67b282271acd0be61bf82d9800a1dfa16ac12101110b4e00289130c92277a07ec3f7165502be00282d301fa02bc48989df28c6192408b8121083205e4010943d00020ccc532846d08b629749888a6085a7001407e891313be1924d0942cd800a23ba07ec0050a82244c39482cd0c92196ca31841901fa05e48c580af0042193c00b82d31102149c808817105aa42fc20f841921fa126c78e84bb1b6653a4bcc42d5800a1b5409f997685a7001416686490cb6244ca318179083e10642a0918b015e008431f8017003e5f9448c82d3231a) (ReplayFast.packedGroup 6 0x206c37e8a6f0666063c364828a832700340e0821f034e292c8f880ef032507c60e0827903e229dc13e8a7506924414cd584a709fa619a13ec1c104f207c453b827d1292065c35e8a0884fb070413c810104e209f20f8c1c103e2585c0be800f020229bcc8280b3067909e652581c103e629d413c8a7702fa09fc1a4830c84ff07041ad827da1e2282213cc1c1335a29ea0f9c1c103e629ea138c1c104e21b6453b42718e5226ac29d825b14f213cc9ef813f14e604dc5d3901f1495096ec2c81c082cb26acc2c816484a70a040aa416582ca29da10fc1f114f6059453c8a75000a063c53e81f3869214bcbef89aa83e3059453a88a914f213ec8f5981914e60014cda8a7c83ab0d24c7741658dea05940ba973903a905960f88a4b141249c40b28a7a83e329d453e81ef86922ada0eac1d514f229d453e8a0909fe25220eaca7903aa07bc006830f141107be07791f11495075653a8a7914e2059453e8a7b09f6188453741938aa629c453b806d14ea075440d88270ff6064c3ee8a7d02de4ba421c82ab2d961cbc1f983f517024a54537958905c20dbc0c7986905165fdc05f41d594ea01b41ab419395fe66020c8c00d342505960b28a752e7223f453e4165a56226ac8e68a7282bb00340d3403b82ca05743ae803b12a905760c8816502ea057427f833312261ecc543419182ca05d40ae833500d301a45584165801a05d40d1819102ca064c40d81d503de48440f841ef86961acc89d41d5abfe255a0c9c4df2f965bcc4ab4165801a05d40d1819109de0d2c0ea81ef1036059490886b32276255c53d97db2ff6180c54a90a3151105961a5875d032607cc53d846111522524297912508e6059449d802083e7064c277860303e5064e1a5819312ae5f6c54a41938696064cbed8a4e83e70ed41f38a59072e5e540c997fb135907560068175034606440ea881b03df07bc0f8d5ff128907be0068175034606441a592110d6644ec48341d5afba4b5c4dc41918322206caff933503a9064600686c9069605d43ae81ef03224364b8941efaf963e140eac87923d6254a0c8c75d129222a48f58717004105560c88a2903aa207c518834903e228040aa89412bfe1ecc27f80dd1036288c51684a9202e5f2c0f78a2e82ab00340c88a2903aa207c51881f114021ea444c81f31456055451389a3061e28b48f597e1145d05560ea81f11402064440f8a3114522374b5f815483e707c45008191103e28c451497a5134507c650e800d032266220f7ca212faa289a0eac00d143d064600681d50322288c00781ef14620a1c2da41ef934600340f88a2d0322288c00781ee83e3064492b8a2283df28acc2c8a1e832300340ea853b143e0644518804d145a07bc25091c7134634d417983091f4506460068a1f0db200340c881010519064600681d50a76471c510875d143e15540c882e908c6487c516860d0c5e3fb20f7c00f1446075491f8a21113244b4098854b144a1eb435992b9144d07560068a1f103e28c436c81d483db1d6c69941d5801a28ac50f8a2f14620cd4cd641cb801a29aa0e0c00d14b906ae0d58378831306240b941ab857e0c4a0cfc2c303de07520cac00d128e0cd44ab418f801a297419a8a7a82bb00340ae4095801a02520c4c2bb057238b20b9cf11048a0af46fb4161801a069c185415b801a068c0ad4005a3ba00120aec1a30615056e00680fb04a6360415182a11aee62dc6be4005801a0014372801f0e561c641b3804d05fe09d4140800106660ce44bd94170e5e5fc45a18acf081e673433192b31675001600f800502b60134553804d02ba0cd40ad84ef02c21afc189870d062e4774d254161809a2c7a0add6fd282e1cbc0ae84f509de007c9cb91030cc60d140b0817330322a040c497df066a0ccc0ad8ad9089e2d820c4c9e507a227ca0b9c16102ba13bc02682a702da0cd454f4161801a05740268161054e05b419a833304f6069407d88ff1b1505b6006870482c300348818345272e198c0ae84f509de013400f816133ba12ac0ad813f03420ccc2cb4161a3ba058419a8b1d16360f4458c41618a565f7c8af82e10ee24c5420a415d89ea13bc26a86e5009a4774a0b872f339a05740068173161605b40b04173801a2c420b6c00d0e5e05b459a96c3159905b600689a9001a1afc9618455161d05860068b1482bb007c002d9dd0009056e07f99dd0225055e006828682ab0d2c51b4129801a0a0418091d31dcd042e090849281eb048406c40a3801a235a045c46708da29ba036cf1d14ee2a4422a8aa2807700ec034c34b156d00ee01d800d0762256493489ba8077003499e4035b33a0d7c19382aa805b247421140258be209ca00bcb8104b1003600b802d001a00b40b0802501423c5c2b88b5c804b00940b088f1285200b600b802502c209f4141802d06a61cbcc439359205a47742e384c9097a134426686ef006a278408f8117065601a42918171124653a44e680452aa20fa43c98680806b00941418161006a096419584830c2e148c6424035804a0a0c0b08adf07fe2e02016c161005a00d403680af0a82090c02a403996ea08b45cc4035804a0a0c010816100720484044826b10ed00b60128161006a00b406c8121012500b601281610506390c016861d0486058c01d8129003202ac0f94035804a058415b82d8805b0094036840304e2))))) (q (q (q (ReplayFast.packedGroup 6 0xa641538a410562055215ac0930836426443d850306e10ac605181b904890a665208089056602243ad86490b5229040d981630016243c398832305321d6c32485a914821aa421d42998142481428e81e3892e1b5a050c4f5311d022620e841f0142078c8388299148204843128088855f06c4b3b815330ad0a6614081e38b1a078a147c00d1071078e20f80450217411c04c40a1801a107c20b8045083a546c08584c108fe11e40f182df051e06cc050812b050a008c9d2808127690a3e085828f03c711e40f19078851f107c09086ba8217107c20b841d23da149c2c6810b001a16342a980fb051e0ccc4af8b95045e2e42147c58d008a10b4823849481870a04061428386660582109c16500e21f120f6c00d04f609d4b0b81a7027205820cdd2971095064e0068409034e04fc67e41878a7e1b2421141699d0e0c2c0b482ad1c8905a618582af0616007c6f3935b264a011c011812d053239d209cc1391d0e0ab415882af1c8a3ae4c5b8de6827300340aa82ff0272391415082b91cea379c09682c327965d3209cc00d05fe0c240aa81391bce0af41518eb91cea1c2c6ff82c31d5e32340f28e568273003417f83090dd204fcc5b970b0a0104461f58164821b143c290840c81bb3abc75383c91d3d01ae3d491fe804b0adc0358a93021a0094569819a80bb1bc40a8926c804b00944aa8aab136e04340358a9302220374947816508e20172088c193056d037615b806b152604344db8aab004a2554543846b01ba285408893852076061c7e84111936e2aac0128955150e11ac0b2806f19ba0adc08689b7155600944aa8a8708d6037450a8167156605940888a9d26065832088c66902ca11ac97f86ad02661b6cbf9886f10e24c6c3cc8843261a044206ec00d02ea0d1c06e819d16a24e140378164804b0adc55589b7021a01ac5498bdd142a0d1c09c84f102d24e1401291c682d34a4c81b975f022a036c08c8663334a5e5c8ec862b0f5e173434a4139856e2aac0b48ab30cd201ac549810d17ba28541a397bf107a04e40aa816503da2a1c1fb943d205612ec08e844483db118c763827282d30034555806b152604345ee8a15027205540b292b1153a05a45438463071a0cc47ed827309561bda0b4c2b70506043209cc2b7136e05942738149068e0bbc8479496821b04e450a810d02d1064e1a4848a82d3295c0068139034e217a09ccaa5056e0d1c4c389b7029222ac5e9410d80d62a4c07791f114ad038e1a380e308b619acbab817f08265d642588507167101ae035842f02d2261455980bf869a142415f406b80d6285421789850cc66672035c06b154a285421788d3017e2aac22d895b1fe604f401a40bf942a064c15b8a1500d604341e08aa5085e23444698ab306921884543821303da1d94bd3951d0dc21b7c558871d0e42295c3248701240e05bc1ad8a9d0d6651d405f8613106626d4343813920b240142b6421391a614bc2958ab10e022a720f6c87322e22a944c3855a821b2a9415b816502ce115426f8ab306921ad4b78855e80d70adc50a806b021a059c0cdc6d91565043615b838f15660a3c52b406b955601ac0cb810d08a2115c543929302c904360358197085e67ac8a6406b9556154c217895501c2117c15a88030ff6084c3ce883d00d6059c168406b8a72117c070842f09e2218c34c8567021a18ac2e6806b01620fbc0cd8b4903da133c2608c0a856b2aac4aa845f01c263cca2b82b485a30adc3418ab3069206647e7421392aa2aac54382b701c257ec55887fb107a200c3e788630c5604c4559834914762c9452b871d042605bc1ad832a857f038c1a68e03262614143d784af05a1009681d92b1004a0464b63402589e20ed404183e9009601141cd83a12272583c287853b275a424ca8b8024856f003453441ed8a7213c41f78dbf169207b202ec10102ca017441242b5950e0a5e9478164851f059c8e3851121ad0a2e1fb8289a75a0592143c72908190a0e006804d136e0a0c45591dd06064ac454e813f026e0df2141c04d066a0ccc2da8ab084ff00341d8416782ce46bc141827f14a50a0e938816782ce5b7213fc00d0aaa668213cd1dd03e700345244167a3ba667c0f9827904fe22b4173804d02cd09fe9af800d0de20134589800d09a20d7c97b86f101b6251c0b2827f02aa1e5c1468ad3161d09fe006894702ca053c37782ab04ea4ac453186b704fe11c413e823d1fe909fe0068a6684fb11c4b364279a6be1bc4529427180e2055210ec35f099240b4ccd803501de04f20f9c1f306be40b43318165115a4774b8088211086494452a41f383e60d7c2be999d0cee40843fa41f38a5e05940f995072e82206c41387dd043a22b419a82f306dd087600687fb08aa087433192cd01b647c4524421d801a5b2c52441f386be51fc8798a4e838316ac32b4193a1e6295a0c7c6b308990596b9a818f032607040b2911f14f226acaf5827082cb064c4d5827103820b940b28a7914ea063c1a5847b204e48a4539418f843a29d40c781f2843b08740c98660843b26ac10e81c084e328248a58a4a82b30564bca425b86da46dc6fa41f188d6264a0c9c1f10326096c0cb8271031d096e00689ab032606740f881c1020205f453b825b14f2487c0c7421f803a05520c9c1f103821d7453a8165043e29e453b86690326282416e933514e6) (q (ReplayFast.packedGroup 6 0x25141028959013e4ac41ad894f126a04fc09b8e18813f081404f814d040a0d7443c81871c0a47ac27d894b12b22544310894d0d4e12ac23086151fb5061e0a68729040a0d744ac8951034624fcb6c8b03030e253a0d1c15d229625120a6c025040a0d7417389590dba2544270872906924ef48f393db129e1acc29f842282336164012411589e20592074d12d0d660db43eb88150df6175406bd1c702c9029e22d998110364b5a009c1b10012004c03081a8813704c489685a7237e0dd495d408f92a611945424063834614d417a403d811e03cc13d808f01e60a7c01e806301362d5c6a881230965026e08f8258811f023c0b2809b0d4263e204dc29f007a003c03192b1011e059427883b507ce501c2d68118811f0f040808063012209d401e829f094a024a031c063097603a2031c0d7248a023c13592b100c600f414f80a704f6026c051820681d3035c0478d8904f6029a06bc08f014e035c2878447023a035c28793ad02ca14ec5ee808f00c62b4c00792cb004a09fc1938a0b14320c549aa880b10ca44fc13d40d7811e02ec5ab827a8177110c22384bb023a158a047d2b1007a0a7c12c800f011e4ea402283b52689023e01e829f04b2003c05d808f021a14ec92292150976048422199050d4203a205dc0bb10ba059401e829f04b2003c39a80d70d021a74c8282d7079e0a042798d1904c1035e05d885d02ca00f414f8259001e09ec13a80f31002055403880d7243a143ca8881d3022a1a842d0870b1e5e15240da8e672895045631481b708ca0cd417a40d782aa1cd40b280251a32500a05dc85d02ca0a7c089808f04da02ec13d827504e203ca05dc03d053e09640958681022e04841e783cb13d21a847ee408f90ba00f414f82590162003c04780bb05aa09ea05dd90504ea071a047cad3156a0594007817d1512263c3f9403d853e003c05d853b0a6e3a8406b811502ca00f404780f3037a053413a81551f0201c40eb826d1511075e05d8537037a14ec28985112f9e0cb20a6c285040205320dec0a7011f0a0405d81550a1e00f408a816501ae003c29b8ea10a760a7c13d808f023a111c350814d00c616442d781cb04da01cc0d3408f84f600f408a816501ae003c05d85371d420a7c14c81250d4264740a6403d8176143c0478445077a00f2047c057007b00f408a81ff011d045600780bb0a6e3a841da84f103ae217206bcad301ae04045ee81bd022a4b2c012827f143205f416f41bd81ae02ec007850f088a12ec16b827a81af003cc828246817702ec06b81af053e044c5a085af1385035e06b80bb037a084c13a91d5238e511c3d58547057d084e06b80a681d34874012827502aa47548e382130f56500c0b240d784f602ee0de800f06fe03a406b837f037a02ec14f82810236047452091d90ac6059425d814d266629121bfc29f017606f400787e306fe1a920a6c629030205341e483cf132e33521bfd91d00f5003600687bc8173003405c437d801a10c2103c00d040d0bb600682ec86ef00343794373801a20421b3c00d0c690d8e006874086bb00344a34357801a3c9a1a9c00d2a310d460068818838f00340e3434f801a20121a6c00d0b0d0cfe006840086730034a0f432f801a55ba194c00d343d0c9e0068b4486470034c09430f801a3aa2184c00d1c990c1e006903c860b00344cf4285801a0a12146c00d0519068600681a085ff003417f419d801a06720d2c00d03490c0e00683028603003458642f9801a298217bc00d14c90bd60068a5e85d3003418442df801a281a16ec00d060d0ade0068362837b003405d921d238e05940de827b04ea03cc01281550bb601c4485800d23e2024418391d3197906f600680bb001e471c83d8165037a0a140ff8629053e0adc20680a2837b0b7400791c720f6059405d921d053e0a040de800b007a18a401281550bb6053456f8b57088d0b7615b8037001e153402183c7048d0ade29082d0817748748e382b70402169430580bb0b7a1122168d2fb08890ade15b91c70b4a487414f82012562475430595110f56043468c82bf801a03cc0b2829f15a6003c0aa87771f0209b454586d91665035e02180d6856f04748ea429f801a1a7c797952305320474a2384830ac2242c25d81830886148419542998ad2475425d946a846f187478b8c7500160064a4041a7801a26a20d1c71f2b524d3a0adc00d14d90466958800f0d4a04642d9940702b6096408f990504ea661a0adc15b025609d4048415b84f60a041f28ade82334ac40079303270a40ec08c94a9014e0962085ce45191a5d340f58ae91d5d00d601a8397027d00d6044864d006a044c13d800f02b609d4085416189ba3fd20adc165022609b44ab8aa708de3372085c00d02aa0594038809f1322059c002835d03460a7a04fc00d046e251a01ac08904ea00d425a827b001e00340d3877702c231ec15c8c6c806b00d41cb80890c9a244c13a827b013e17f4369409f801a055400786a515c615ac73e90371076069cba640358112193404f86a50ce606d433b827b0002132c13a800f006a056a04fc6a115a1022604482bf008a027c08582991481042e15f8045056e03d408542bf856e2d2404442b78112107c31e858d0a32147c29285131a0a0aca14cc2811bb1022604486490532003c14080a302c10ac6cb190c48113163404480928533) (ReplayFast.packedGroup 6 0x2a0a022c0450162150403583310e7e0bf42d590732a462f444b440a7850a00140ab406b808a00041198ff0808b15046b3853f008a05949d48fdb00d6029c0bc91f7324620c466e40a7848601ae1988ff1093608bca7a8f0280d304841c240459ace1504c82853f000a047c02283af07d647dc2cf958702f10116c82811f024201141f591f70d8501160008ea1008a098c46a40659ab6313c6b083eb034500ee52c8065007600940738a1701c6029c0e5834b27161b7404f8069154e00f40078a952b822a22034c0e7142e072c034803b9372038c8ee8ab50396029c0b98aa701ce285c01d847b153d00ee0e580a701c6477455a8173154e039c50b89b900d60554002803a80d7072c0738a1701c6477455a80a702e601ac55341738aca02d2073c0a72295038e0538aad01ce2a54071972d1569038e05380e3142e4dfc52c40e381ce2a5455681cb02e601340718aa682e700940738a9503962ab40b9809f08be0d1c0e592c70fa60db417989b882e7072c55680e7152a05cc553819301c6285a0c9c0a72a7905ce0e58aad01ce029c02680252716285c0b3929312023a9a073d6dd02e6027c55680a7156a064c55380e715120fdc753846d02ca460450b97a51371039e37e881b01ce29620c9cab5155a19a40e58173013e029c5ee8a17287a4cd49c8938b151220f4012819332e6072a0c9d2f104e605942318ec681cf029c99a80e682fb11ac7534173839626e41728a591372029c0e5905101cf452c50b40a794b2039c05389b923e2036c0cb835b0396477455a817d004a0bccafc86dd155a1d9c0b9417d83960d24172836d1f2a1f4c17d87fb22ae0a34c318173807a2a52053c9b90342057405c91f101de2a5406d8aa7014e2ad413d821c814f029c13d8aac81cf285c0e589b905ca072c0ba81a1033a04040738e0527220192073c17d00cb477455a400d82e606240d5400983da002403286c9000a039c39482a70019039e68880e70131002600480650c9203fc3648005001b0a0c1b181928013019400f863b138a1b1c4de86c11316192407f86c92852592c1218005050a2f4404f81790012456c94d816515760df49b5846f3496084a004c005050a076404f81f5001a0024103833306f9019608980ff0c920014c828005013e044c324864501fe0a145e893eb00ca1a8c10481f505663774015801f317608dc39f828306a1087e2d697f4840b11ac22f8a7e837316f42dc84488277381413f88ec8253336c7eb40f587d60594c5583cf07923182075cecd061501ee5c2822d0b05001613d828102aa01ec07580f50aae00140dc812881eb03d413d807b043e0adc1bd8333061903d603d81f281d701ec0f9807b04f603ac00040b98146000203dc28102aa087c13d810100f6003c958803d23ba0004051923f02ca02e40be8a8b14322a84d148a97137605241e940b9869a069c16f82f506d20be203dd1dd0502087c13d807b0d4602e4520992307d605940d080dc817302e403d86a3043e0d34140815504f603d4091880f2ba20cbc11440f584f6087c03d80b90566058c00c800b0d3e06cc11b8c75069a0a0409283e5061603d4374915b0276081207ac02504fe21f450640b980f61a8c34f828104f6048405c811704aa090c126407b84f601ec11280f480f709ec049827b05022f7c03d421f843e04748f8827b00020ccc0f94229800208a449e421f84f60a0411282310d3e1a8c10f82450172045c126c00102aa203412681eb075109366be8e4104ca38c2122c21f044a15d413d421f8462089413d8c750486087a118c27b044a0d5407a827a844b09ec14083770001087e092811b023e154c351827b05024b6c25f84c5099e0acc30e8b5702c6002c055891107ca0c7c29383e72706087ca77865e843f022413d4213af1e330a103c5eb0561079608081908393130423e85fb07dd071e1f68164825718145418451151d03ee181996a813b2b84112402b813a00ac0b2831904ae0f3c198409d8632095c0f2824a80570f040de8689013a040413d828114820c6412282570056092a04ec009050a027c18c825704960cc4084833d048e071c12288b7041d00260de868904ea0224004816520f60274005804501f6058c37140fb841e224c2f8858b079e084a04ed07b277e4b4c0954009837a09d4044809f013a072411885b7288e0024a5984ed073e03ecc0f83c5030a1e9c103869f0a89081e12c81fd070d00261038009001603e401e815c840f3a84af290970b5a04aa0e4c09f04ae0cc40838310813b081c129809f0632095c1258331020e04241e7805306220cf404e81c90f821f0c3c287d10726603c1bc820f1c66093a015c5950056383a109c24d074d081e12586a107ae09a4188830b288e099c186420590960b0471c82b91bb5075e13f8a0a838f0a1412741bd87d618a40b241b59f7228e20d4c2f908ae0dcc22d816525260bda0d1c3cd02c906568ec8164830f02040b2414d8492109a079c3b502c9027e1ae8187040a256436e8025128a0d240a6809f01e638140ca838912ae447c0ce835b061906561728934830f053404f80f31c0a061c4a299e723ba25620c3c187029a027c4ac80f3220a38120c3c09f009a22aa0a6c195029a251410289590666061a0c7c6f90c56063a0c3c879013e061c49f809f01e64e44702418785ce0b8c10f8024829b))) (q (ReplayFast.packedGroup 6 0x23da033c06703a5020622b8fe880f764dc04f406d8e3a1c7c01d8037168101a633680be802f554400b406580ca312c0828c5e80cb041c0848cf280b736c46ab8103199d016601b891d00b1004601b801080b3213c2084055809616c4a77803704920a1a010c03f0daa019402a8021075600140918e050226055436482e9004a0d3cb3e40558042055429f847900ca01141d580371a420244c74928d0f62480400a805900b64d6c12c9487093a1b141748bc513925b3407d40218a7e11e400f8065008a0eac01f803700f6027c13a820903ee01b41e083e107b6480404080550e524d844918aeb0e361b14364852704b2009405689c90046022c0348029235e2324010846b135a2a2cc2c83008117512c148812f1dca134c7cd8f991a8a3b7c78c85c11336681a036c065007e01b203dc53f00ca00fc043806da5a64d82035c2c7058901a60ce85630051019672e83db007e00dc32894ef2b4a190402283ab003e01a438d86c9139601ac0328ee500d90196276847911920194043834f00db0c5c77382b91c2101ae95880370c82007c4e586c909da11e407f82e90606021c49488c900aa06940cd90b280d313b40358069010e02541744069803e00dc03484ed22fa007c01b80ff0ca2190418182ff010e0154d0088da80d713b4a458f7a80d324a407f8055216665140a9406580ca06743304065834a05a202ac54d0a2a145c28c854f2afe112a022c1ff2115010e1f5806a80833fb41e68fda80733fdc67283cd1fc100de01b80050072010411f99050c92003c14740418002011417e80370072001402280410b1a0a14100804303fe0004071806502ca08cc0944041808a00dc0028285007207fc66e82012a4616340364039806e0014022804100d21ca401c840d00aa0cc2034c2d3320a121201bc19100f600dc0228069030101ee03d8b29035a1fbc03d858d324606b4a148037008a01ae035816480f700dc022817880db027c071806502ca040cc5540438bca3f9a01bc037007301043948243081900de02080cf006e0e74a7c403780821ca4067800116ae058c055800b0c3a381401b804300da3414bfb800129760ccc191803880db154427b8333067101560b180ab0e522d5c020858300f608b45c38e6c806f0114020826b0c4654fc3948d05006e224ca9f80410e52188c6828037008604f413580552b0d010e0c8804300da1ca40ab80450082022c08e811b2a460274000889307b2080403282331d45022e5ab854f1c9e1114223867909823412036cb57022e25aa021c191008201b402183f7019224dc0574043832201b46d981170a9e01046da8bc9011600dc021802329020f1c1ff87270e460eec33f408b80da06440908045059901b602282fd000101ae000806b00ca089c655406b86ca35841138f5e808b01ac0368045001e0642022c06d008a0594035809f08b211c42378041154619240448685151d01b6022816500d6027c058804502ca01ac04f845908ca11c4047803d14fd01ae03680cf000a022cb408b071a3e01140b28e0508c6115c0358a7f225a43d411b408b8176033c0368005008a05940208e050116118c22b806b0b3e16a453f921f01a22f74012812303ad034600080d101ce0f2c77b82211eb5039e4b3800081a31bfc00040bb819e01b40228165008216ac045c005307e186c5e88e050116118c22b80bb14fd01b603680cf80820a1a036c729008a0104068851f0a32148c036943d256204849d08b6500960512036c1ab000a011402080cf0192280c03640cf96ca163406740d1834606ac068854f0ede58041fb847f006e27340738b6481a3001402281a300da487c45e92b107f603445ab90590659068e0208422828b39b405740d182c602ba022c04501a202bc0a2800502ae021c100858d07d503460228145000a38140ab80870002068c0d5804116ae4e241cd80d1096e131426184c10c6e0724c6e81f90c3a26043f840d1808a01045ab9389073605140028e0502ae021c00081a30356034473689f9130210a4ad790b90242636c56e802504fe283422d8a10834715342a781a2835706bc0d980ae83470ccc0b9c2f908b60bda0a2c04503220a1432480890c02051421383eb07f639ea073c7450569011691f8173008a641404f804100520024012819303462a0c457845d14fe126407341a3813e0104059845308d22a3c2a7867102ba2ddca6987291a0905ce91f8045013e05cc0c9c2f508d20bda0b9c045247e00a4c82809f02e602cc2348b4b067905ce0048025150622bcc3580e783de2a2a014c09f00522a0c2cd8a84808b01048e380051c0a01040958045023a4c4433e810c808b001402281571c0a04ac98885230a42146c1da854f010e4bc40928025105604ecce283e8808b0014702812b01de055c09d92f10049010628785410a76011402080051c0a04ac035931123020ed408e811b0276055cc6d8024808314fc2a080411d42011429d809f01620594071c28503fe08041f540b188de1194541408b800a2f44702812b275a01aa020c0450a761504287808b0082057409082b32a460014702812b262201aa045c0450a761504287804101160014702812b00d64eb49888bd11ca2046c24483ea8117027cc8282b32a461efa020c0450a7615042878041000a3814095806b275a4c44b0781170be101ae0b2808b08c6) (q (ReplayFast.packedGroup 6 0x1e3408d80ef2a5e1e0c64682df1cae014c01397a500e9002600392cb06163a9c07f803b0012042e09d813880130024702847308d6244c54140ff866a0c2a03cc00725960c2c75380791c0a11c4236845708c62a3c54183f7043a00ec06c813b02aa1764757826d01c718242de85b9259d036619b82f680f3001c965800900760c2c753800508de004619a82f6800f001c702801100f22f0c5e08ea704ea1a8c35081551d6a3adc06c8e4501fe043474f80e3031e3234085974d2cee079c4e88e86821b166420287e481ff001c702801100f209d40aa800500e208c464640d99c0a1a8c75a8275000a091c11a8d1b0f7e39a40848851191a3a7c01f8057011a038a03cc0050d46049410080d88023001c702801100f202cc06ec0890222100c002812503b207fc13580d9048603aa059ce051d5e3a9c32686a51d6a001413a858f02aa02cc64695491cae077c72282471a36109c0a28591042a39a2059c1eb021239141238d1a80f3001c70280111d5e009406e85db011209d40aa4011800e38140128ea7000a00c413a815500f200ec07f92150d4a0044541898d05ea19dc17881d51515004607f8eb5022611a4229840b080a230c5478d1b1d3e19d424480112c9501e60038e05000a00c413a81551d4e01e42348453000e381405982f7017700f417c40b382aa001c702802505e25b9c74380b3067e00f450640b3a2960b7203cc02505ea0bc492796e7151623ec5054031861600dc3b1803b1a360cdc05982f4800f00947538007006e48540188eaf0d22175c75a815503ae04ec239846b150500c60039215006e1a247538481006218ac0eb812b0176438c13d824900f203cc0aa844906ae5d3205dc00700623a9c344862b090200dc84980799a1204ec1068109191900c60038481006e2f0c5e086891d4e21dc08685590b72424c09d81ab08e6117c2358a7f01762a0a003c689004a3a9c01d82730062001c136821310ee3ad42dc90930c6618b409d827730860764106820b03f211cc7228c8d1d0e395c029807905e60bda109c03b004a00c4003826d0d12438c72b827f2d0a424c1098eb7047666ba13fc30b0402082c4c1427b8d1211c4137c1c929d607b409d41f182760552003cbc317821a247538eaf0d22175c34785d50ba23ad40aa8eb7000e39a40f8840304d6051420f82211a3609241c18e4484d73a7c08881ff1c8a0b644c941f18d12545c0f796510b5204ec72281f11d3d00c6012803b04e61a24753826b1d5e1a442eb868f0baa174475a81551d6e00c409585432a2e03cc06885a9035900c675784030842106c68d8e9f022200cc1c881ff0fce03ac72287b9006109ae287803b06161a24135887704de100c29e842108363a7c13d81ed1cfa092475c82bb1c8909ee136868904ee181cc2181d901d6264c722426f90ee009401d82730d123a9c0959667088609dc079426b807609b401282730d123a9c2dc860704d6545c75a8633161211cc09d426b8b721a2401d826d0c0e076413b84030a7a09ac0f0841b1d3e264cc218e4484d716e4344803b04da181c1858ea71d6a18cc39b820d02763ae46469055021209bc1358d1a84db0c2c2cf85a104d909de01282730d123a9c238846d08c653ac541859f0b4608fc75a42739d4e19848ea85690a1e14e425d81150baa115c2318eaf14fe2a0422186b70b723ae42d080ba82f305e470242719c5e2b6a136ceb50e6e3ae20cfc5730ade067a134c0f30345099e8b9830f0221098e172833523f109862d48220804306b4010816484af1bc42a8879e84ab0fdc0804253822a158a11fc62b0c6608fa126c00f1c09071e1e681c6843b00dc065821c848b16b40e5423f8196109a11ec2751c0908de0798448846702fc0798164820303cc222408d8202023207cc10101f108c6080959a834b04040d2422f82020a320aec10102b90676080819c824b0404142409f824a027a041c083013d021e043809e80ff01fc04f40cb8196027a090c121013d045e08b809e823b047404f41238246027a08fc11f013d065e0cb809e827709cc04f40ed81da027a077c0ef013d0306060809e818f031c04f411b8236027a002c005013d00a609d8028835706ac493422b836608da114c23d055508561158214844b65ac8cc40f58b9a03d200ec037003902f601b80bc829700dc0a54221806e3a7210ec1d73185084e01b8cba840f00dc42740b9806e02e2051c037014507be01b865c815300dc05441ed806e39fa0f0c0371819076e01b864083af00dc32a40ff806e03fa0e7c0370ca102361e0808c83970f041d641c9878218320b2c3ef02c906b61f3816483470fa40b2419b872e05920c8c39b02c9063e1ef81648107020c0b2418187b605920bcc60102c905a62fe8164810f021c0b24085810a05920b3c5ef02c9058e2f48164828b0e640b241038be6059207dc5eb02c9039e2fb816481c70f8c0b240d587c2059203fc07f02c903462768164819f0ee40b240c9876e059205fc4f502c902ee01e8276816300dc0e740af866e0002020c04119b902b626d899d03d6475a055d21f004901760a886f106c2059c27883b523b2217402e98cd0b4611f448f9364813b00dc48940958c060592048c53b006e183c702408f8dba0ecc2ea84e50ffa4ddc97188150e3a063a00ec01f0039022e06a808b19320784771408b83b6) (ReplayFast.packedGroup 6 0x3a0c0fa90c91ca5079e4d69129135d079633582f883c70d1c50241d5a29607ca0e6c2fb03e5017e4be805e814b029400a816b005d070e16596768357154c18e92f6832705540e980ac831319a40ad405780ae03e20bec349137505a617a912905f1059e0b385b1009600d4815929c82cf422c0a5813a82a70474753414185ea0bbc4d6412f800a3812094c0350ac103de08e800281eb068400140bb88e6117c547404982aa00ec01285d72cc9010608a81a080570bd40c98453017500660208110801f15ec2b7809d00561b5c29e93b909de1b9c00c85ed2fea003c702801f0076028c09d812928fa031407b81bb01ea01240cd81ac8093007c37384ef03760a4c238804881eb15e42b7854f01fa236c02fc05f005d012600f86e709de06ec2bc856f02fa550446d80491b76054c111942f01e903de1df83bb0b86032407c84f908e203da094c019013a003c70280a3027600ec2bd856f00561b5c29e93b90bda5fd400f8b49084e10a4c2e83a50336125c28a83fb08e201241df81c501f213e407bc16901430cd41a9404989de1b9c2bc856f003e236c0dd812f2a820a4c6d183f9054635e2015c02b084e02740078e050146032c066803b0092332407b80190ade3b4c11c85e1041204440de832d0ee624e42388cdd02520f3439b8fd8809315ec00c801f0af21d0c0b3802b084e003c702809d0076028c01286b9019611c47fa402b8032003c702857b0af2027400f802b02ce1d0c024803b0146009435c820b027611c444a8f9e809300ac1008018805700640078e050af215bc04e802b0b1a00ec02481fd03fe04ec313807908e200942ea86b91fd5012601d8e05173a009435c81611ff61a448004035822a13ac0e5402b813a0034a4481888033003c7028141084e422c0aa802b003200d402489390bb2032405f8165045e048c43f4049803200ac3738155013a00ec0078141084e422c3ad8b491c0a15ec2b797f50dae123429e83a5033649bc214851507f60abc13886eb036e0cd48158172806b0504213857b0ade02740f18141084e0124015856f014200643738710803300ac0a08427211615bc00f80fb006a006402482230142072ca5d853d08521454a07815305fe178201ac5bd00561b9c0a08427211615ec2b7809d006a10a428a83fb001a1b5c38583a50f1e04bca2540358af615bc04e853d006900ae04e802a8283003c702809d0356028e01d80a3028106ae065800f045d00ae0aa803b2772009435c82eb05d23ea2007c09d001e5b54002802b02c6179c9dc81ab007501c612396fe805715ec2b7809d005601c476981c3006a15ec2b7809d0a7a15da0e1c02b00e2332407b857915964304196407180e204fc038809d0076001400796d50336125c0d5c0b302c101c6044827502aa0014b6a800f013a06ac0cd80b300e208c466e41ab838615ec2b780358dae0032015c02b0d490066213801907f6540c869402b884e070c12c808904ea15ec2bc856f013a007c0c48217063600ac9dc8367001a0a4401a8049061207320c4c57b0ade14740f1843a80571bd42e284270386096404486890ade027410b831b0bba06ac05084ef26920124be98189005506ae2e185c10af615bc00f866f013a07ec23c83a503760d320d4c5c10b8605f4269418f834a3a9a0bec5532a820a4c5c940b388b202ca0b4cdbf1b761a2c6de414b82ba000a09cc167043504be00f812f02a6432a089c53b01ad00f601e817d1c090436333808e821300f47024107832e158c28780ef088a133cce14105946a095207fc689045d03ae2b18ea708e2045206ec50f0a421042032ce0500ca08bc0f280eb0472091c06e80ff03f2082c08283c31b220ab46d341058d1a367412f8d9481bb381403281e5047203ac117810701ba0414084868d0d1e09947b3410999c61a4466f410583f23274658825d194503fe0328e0501fe1a3434780eb1b8503fe0328e051b8a1a440758dc681bb019406e80071c0a08bc0f281f701d608e407f86911e6e09747b440ff9e7609747b640dd80ca3814346868f01ba03ae0f2824e81bb08bc0f281f7041a08e479a825d1ecd019670280dd00ca03ac08280ff0d1a1a3c08480071ad1042611781e503ee08ec1068d2b04ba34e207fc1051c0a08bc0f281f7041a34bc6b5869104ba35bc11d8d3c81d7381406e806508d603ac67c822f03ca07fc0ec820d1b22371434885951b8e0e0c11d890c81d738143468dcb1c0a1a3c06e8065045e38140f281f704760834486825f1b2503767028109020e41ac11781e50d1a1a3c67b8cf5047607e4678825f19dd019670280dd0d1a1a3c075810518a6314411781e5047607e4032825d188503ae702868f0d1a319c632822f03ca08ec0fc806504be316a06ecc55020a31a2032cc45020a317202dc06500b502ce2378a8e80f303240b240758d120792020c471008100c62d580bd0481009e25f84cf035900262dc8608800f083411740039d4e001c965830b00f2000c01b803b01b20024018812508e6025406e8e048013001c965830b000600dc01d833701b201e475380051c0a06a4319846701e63ad417a8255259e045c0a580ea8007002400392cb05ee000c0048079000e3a9c23984691c0a05a405982f480070024003807925963a9c002813b1c0a0bdc23382f50196346c0d482790006095407992cf02b6)))) (q (q (ReplayFast.packedGroup 6 0x22c0028071006e020414592cf2ede133c26083bd21ba03c4044800f047a055444193490119003e0448037013a00140928099001e3c5c0258043018614f4b2b4089800a47dc1008125019d01c6038808b049a001404a808902ce02cc1134095849a00140598037084e47dc113407181160204045810302c601c448785df114101c604581790206058c0b78005095a049401b80950dda074403882350472109c0cd950b025901c6376808b006e05e400281250206058c0b78433052a01c411290bf04b102564e4829c8117001411584710116095414b80ba811702540458005020a54c41559540820b001405c8095003e022c115847108e60414002816f0a2608ac23880d701e9041607995330b7204140d5804503460874219810f24de06cc4e09447178106ce1a2809d00761734286853915322aa41ac8025017e0b3c529410587ee0014155872f0cf2041429c8191834a000a082c5b90a4e250c9eb97cc812b08ac0028471080611cc22f809481170014115847108be11cc201808b012b0a5c109408b817208a404581670482109a045c005045611c42dc80b90116086402282290366025408281910476109a04ac005013a00ec2388473047603fccd28095067e0092114c0b9047104b64418154820b02e4002822b08e204142be8229025a4662115c22b00ea0012115c22b048e089a115c0cf044f3c0c19882ad1f41088e08a81ac800f00942ea822301be54c47fc806f000e33a2111c9bb27c626ba00bc689002d00263448008805700ac702406d80da3812110c6890c110196344806481bf1a2406f41c98d120722081c1031c09001e344800680531a2401440898112381210ec6890c3d030e0618e0483831a240e042158d120dca0f7c689181502d605a8e0483db1a2448441eb8d1207ba0f2c6891611078634491b883bb1a24c7b41d78d12439a0e5c689212506ae34494de83471a2457241938d1216020bdc6892b2905ce34498a682bf1a24c0d41578d12599a0a6c689094104f63449668824f1a24b1f40e38d125972065c6892c8902f6344958481271a24a7c408b8d122e02040c6a11c0901ee33b8e04809717fc70240458d1219fa021c5f51c0900de3518e048063599418c4017a81e1822008c5d30705003e5ab855308ea4ca40b786650355002e19a81f2800b032c00b80051c0a002c0078011024e167c018803708da115c547804d008602f40af4037800a381400781d7007600442cf81270b9a18ac005801701961a6c41e88470ff645c4a828037027604f411d86090b7e010c547866b1d7a14c2021c011001e167c0028017027618242df81550196002c09e8031024e14e4026821b23aa037c091808a806f02f424240318b3e00141374011801e002c0028e05002e032c00881e505f200dc22b813b03da55a46b283f1044e08b47b180311dfd004600781d70076002c0028e05002e00442368457151e01ec4d78a0d09ce0d1c0a4817b027605541778073292d004600781d70076001400b8011015e04ea008c1d7007638140aa85d90085003e04e8017000a002c0078011006e38140aa85d90076010c2368457151e01ec4d78a0d09ce0bbc03983470292525a021c33506c900de70281550bb209e40f282f90d060202008c0051c0a04ec01b80a2801f002c0028e05002e032c007813b040200dc449803b08ae02bc17c400f8196109c2d18005002e003c304400b8016001400b80cb0022109cc2e85a30396038c02580930275004600583f7043a00ec0028e05002e032c093859f01c604ec05781e1017a5dbc242811d2b7605ca005c3f7043a00ec0028e05002e032c0a6800b084e08fc21285290a7a01140de804302760554ada8010808706f405780d914c611b402186b10cc608aa022c0cb07ee002c2128513029a048c08d8445099e062c07a400b87ee03b400b800b007e011409d8ada808b011408d976f007e001400b80cb02ae08240c9826130b9064e122848e8017032c005809f01de053407a400b87ee153c00280cb023a5dbc0d1875b1692002c2d894df056a5dbc1fb821d007603b409d81552a8e09e419a86ea8017032c0d1985d023a03f4bb783f701da005c0e5800b009617c40c941a3823a03f4bb783f701da00142d4822102ce064e09d8192829b0fdc29c943d023a0b420a2c123007e00d42b140f784a2092a00bc0170246000a067c167029901de0b280791ea2033c0e94017802e0a2c05c813b02aa001407b811102ce05144bf80ad101e01dc06f8f0f19d207ac7fc4077836201dc50d97f105921e2a07bc017051602e409d80050196068c0b38145042a096409d8155000a03dc06f821903b9085614581550c86077406f80f7987230dc6c180f683bb5fc448b86e52d21068e1458155084e57841118249034616ec2df81dc83470924145815521d202fc0d184cf099a131cc2b81dd8ed2037c07bcf0f1e8207746744017817204ec0aa8005019603dc09e811102ce005c2e280ac827b04f4bda85b9090e554410a842681ef03dc12a422f806e02bc01d40cb8172032a111c50d0a36109210dc70f205505ce17b846d051605ca10ac16704b103b61de80ed0889084e541828b151d08367818f3303be3fb20b1c1631c0907fe035929709a61c1c18141f783f23ac47558e41191216640fb41f9935a26bc4dd80e10692570a0fbc5cf05e6) (q (ReplayFast.packedGroup 6 0x18ac42187dd26c2017c1b680ff0cc6045406f834d007a03cc144836b00420ff409c40e98a7601348ee8025030a3b6c0f180e881675d044d389bb034a000c00a819100be0d240598849004a1f7400e997306d9069604880030076027402e883d22ae06940ab89ba834b005400180910076027402e883f226a01340768024813714ec07483450992026a081c103135d01d68fc820b244d00560ae801500ea3a9a0c7c0f3004100565298003002a0d6c0c7401594a6005450881a52e91015e8ee81ec802f015c048400b802e002a004c00900150016005800503ed07e6005800503f1079e005800503cd05a6005800502d106260c4800a828300140a040498092002a047c08f001507be110800a8147028c005410d821a002a0f6c0051515037e06f800a8043001401040198032002a0e4c1c9001503fe07f800a81d303a40054063800a018a014c0050052002a095c00b000a04aa0f5c4f9001507060058005038104d609a800a83cb25d400541e18016001447641dd8016001410a41d783de002a0e5c00b000a07b20ddc005141506ce00281eb001506c600281e5001506ae1c4800a8353223400541a3800a2a0a0cdd7a50015066600281e10015064e002952a83232d9c005418b92e6002a0c2c0052499060e95b800a82fb0774005417b83ae002a0bcc0052b4905de0e5800a82e706ac005416baa66002a0b1c1930015057e0bd800a82af1574005414f8ffa002a0a6cf91001504f63bd800a825f4e44005412d800a05cc0054129add6002a093c00b000a057a092c69300150466381800a8213002c0028156820b5b4c005410388ee002a07ed6a1001503e6afa800a81e3053400540edada2002a075c13d0015038e002812700150386005800501c5032e00280cb0015035e916800a81a74b6400540bd8016001405e40cfa512002a066c00b000a54ea049c00b000a024a062d1b50015030e8cd800a8177001425140b7a312002a05ac005087d02ce83f800a816354c400540a58bae002a050c66900150276318800a8133001485a800a812b00145404091800a26b2046c4630015022e348800a81131a3c005408188ce002a03dc46b001501d6239800a80e31a5c005406d8bb2002a032c5d50015018600282f480bf1a64005405d8d36002a02bc00500ae2a2c52680031d4e00ec938819c80af015c012805bb0b2002a02bc03b243e052a001c005001611cc238846b05ea2a0c08a89ad00060134922802500760bcc02b40038016001423589ad05ea2a2c08c8005001611c4235847315062a2c4d68003033a0bd410280f3243e00ec38f8a4d0dd2054482599111501015e00583350d7222c2022c0450015010e24086c101f602c2015c4c116e230840e38c2c8017002c0028043005604ba005c0050086069c097800b00de0bd40a5810905f20d4c21a904c801700140978ea7033a010c0a5810905f2002c0ad806d05ea045402b8025243a30a41a9866d147637047f98345030a06a4cac848280af001402182f5025e052c089803b02120be40058e0d02b5010e097814b000a0424097800b00862a2c54b845301c2015c550805b022a044c2b483311b8200ec4dd8337047a1facb0287f702a9016e0028a8b086a01bc4dd4057800a04bc084800b00862a5c0708a8b0a6e035c9ce88030f3a508c4dd4043a56202d200ac15d2295002e005812f333615f4155835f333a053c9ac821700f603e400a95bc8017002c0c8812e801702448ee803b025e0424149954100160c4201bd1ef006e062c01fc52301d900de8f781b4806b47c40f9402f800a5c22009c0051499004631089ba801f0be4336815a800f02b4407955b2a8e0b2400940058112001407f81d9002200dc29c80d7000a11c40038043001e100c0bb8d671fda033c11d85d31e060e0c7b24011800a052c0178539000e669400883f7084a00fc02186530251004629c803501fa4754a238043000e6694007853907ee10940b380350b8a015c0028471047619ec0db801119ba01bc0be81a680af003c0ca40118086001c29c83f7084a059c007800500b60044220811502c90046003800f000a100c2388fcd1aae3d540088ef2806b010c00399a50c86011411d82ab0069001e01b8539000e4bf40218037006a001c1268239049e015c02e800f09f2027401d80050556019406f80a1033101760218037006a001c06280cd25ee13244be4057805e00da01ac24d0a7201c4002402f849a14e4007800500be54c2003c037049a010c11c8247018a003c002802f006a03fc02b954128f20844a1e80150306511c29c82ab064a0cac003852105f61aba003c24d0a72001400380d6806b00dc29c8043049e0314066800524b601742b7857f077600d403092cf0ac611fc2e081bb0339017601b805d08fe01d202ec03700ba01d6030943d288e1322030c539008603340028a35033a475202ec037000a010c127925b0a9a029457a805d049a14e40078005043a017e026802504fa035a02ec0b7006d00be01b824d0a9a010c12780c5019a00140d88bff1266018426c805f24b600bc23f816b15ea01d4069805d043a02da03ac54d0ade00d487b4043800a01d4040400f800a052c0448043001e14e410d81c901ad02260028081849a052a038c19d01d5012e8cb81a68087082c007403782960012007c00f011609340c88004801f) (ReplayFast.packedGroup 6 0xbec21b82bb054a402c76b405d81960074021802b00d600ea027c6bf14c5009e663900b05f60b0c3758154803b006c044803b0056006c33180e3003a0d0c19a82bd054a06246f88ed52d96402a00ec2bb0661006e021802b0076006c2d480cd0d72009400e802700be0fc2013c1b30b520334001813b02aa01b405f805d00ee04ac0bc8537028900761ee82bb1e0d006e00c803b0056006c01980d3108e45c403d8535000a013c35f8a6300ce202200dc0cb0366010c015862b0076006403780610a6a006c09d8155003a01c441e88470ff645c4027806b00da0444013807f010602fc08d8123036a06b416f80f301f20be200ec01d00c101be0d9813b02aa010c01d8335036604ec08481bd2aaa03da035c06b066a0aec0308d251df6101c77b406b886e06f42158cc705520e8a033c0430056019c0de8343198e0aa41ca406785763c0a02fc2bb1dfd0076046808103ba007417b40538d720092027c02506525de4ad382f6808704b430d86170b0a167c01581090366082c09381ef13f6092414480df07ae0aec787402b8056055410580191ff6010c002802b02aa032c08481b300760064124820902d2013c0d3814b009a06540b1818900de339a027c019004a01940ca815d1d71010e0158155036604ea015c1d9003200ac09681270c3a185c61e8c3b20063dd414d94b6805706cc00c802b1ff63d0c12481df1e2100e601280a51ff500ae0ec81090366006412481d103a60b0c9ad8340803300e4015801901c200f6051813a807300ec019809d00f600640708ff080570ba400cc70b0e1a010c00c821f0055006602180190e1600ec05c803905b6032c027820f0b1202740aa8033027500e601d80190e161c3401c891b007a017c0f58135066a0ae4151806100a60274be78f8880bf00ec33181fb008a0134000833500c2298c17b84d7035100e6021803b00321c1c365805f019a02e4385806700720442033c16b003e1c1c386849102ce147412c929706420714269405f80764ac400083352fe2018417b818901023fca029c1e51e11010e02980190086082410187070e161c3401d81550a3a4a5c0c9805f0212259407b833500c20bdc040820c80bf08240aa803b00be0cd41c0830701ed017e03080cf05ed014e00c820904061c2c48d803d0076055428e97d3033e03dc027c33500c2027478682b91c51010e1018bd906e20ae45d340198e161c340a18043003211fc23c8e490055010e02195451785010e6178c23098e071c5b9401981721c3438380430e16006407f8307009e04fa00cc1430e1604ec1048018809f05540568cc702460bfc51e866101e9012e0fa8066807318a401c8335013a0182021c07d316d00f62d3809880670014030402d8066000c01680b9047208d4021808b0096357477c8595007a046caa48db71e52025c0ef818c807b022c2e6803d19a9012e05c813b005a08e411a80430116012c693805f18a641b402780532a8e34b202fc0b9046a08e4045804b1a4e04ec01680432a9234b40ef8154809702e409d802d046a010c0b5808b041e012c04b805f0b2a52bc0c6806d03be07a415d82a100d655240c080d517c23c6c79e81ff1e2901ae0f4859d197e309c65a405f817208d40458f0c809702e409d802d046a010c04585cd0096363c08d952f07aa0552025c0b9027600b411a80430116083c15c82bb0096046ca97859d02a9012e6bd81431b91010e044808b1fbe079410782b90576389c0a18ffc807b0f3c088402d800617341c583c9022200b404380a6805b00cc2e6838b079204442c98089011600b411c82351ade349caa48d2d03be264c03d81f0806706cc11d402d8006101c01993cc803b03cc11140158086039c07d802c800b005401e805f007600140aa80a50155001602f803b000a00540258025003a269a025c05f0076012c002803d0b9a0054032805903f1017e002804b137602440c880d32426055a02ec5a901d60334144404b800a223c01e85cd002a08bc026802500ca029408a815500ba00ec025835f0e5e17240f380f302ca061c0428257134d0176048813100b218ac081400580ba00ec002801505ca0cd41b787d50bc644d491581ab00760cd4026854d03322a84107873b0a6e072c359817129210176002921f0029016608a818e800b017439a8017002a0094179809b246a001402d8aa0800b007c00a802505e6017404d853b007a019408a854d08f20164a4586cd0d8a017c181806b060a03cc0648207007a02940aa85cd045e07f410480df016200140ce816f021d017e23c80150a76045401e85cd0006153402f405988f2005401282f300ba026c29d803d00ca04542e680030a9a016402fcea70042067426784cd01e605bc0eb80df1f39016639480a9004a0c0c74b80150a7600f4052815500ca04542e6800303fa082440e801f04ce01e40a1805880bb00f401280a502aa0bcc001801500760cd48e6826306de07f43ea87d7226a378c0768133012a436c68586ab103900f600a80b3007a00ec02e802505e60cd4131807505d1017600a803d0006013402f805d0186066202fc03d007602cc0a38848807b005490f8015000602cc0748735002e1ca429d802505e600f436d84af0dba510c828812914322a5c0b791f102a210f48259752807b009427482f30e6a005c00a853b029a577c06b885510b2))) (q (q (ReplayFast.packedGroup 6 0x444d39919004a5de440d87fb25d1001601480151342009c29d8007032e094c4dd801b0032001400e4015800600544d98023135d00764d7800d021900560038003137601a44d740078052044c014853b111e04c40ed8723039e172c331862b009a009489686b3000a005409289b1108213ac003401b803a00aa000c01b0001004e07480008023000400880128053007401d40238026113c000402185ca000200fc17d0025005e09e8012802b0414009400fabbe0002006c3f50025002e296801280130bcc0004005811a004a001c001000a000a003c0130002023417381188007000c077811d002e00340f08ea680070074000822f0276055401d8003024600240798015046e0404291800b022200840b380070081002e0dc94e702f60372004c01d0002004c0018121024608bc09d815500760034217808d00da002c00784810011003e6b08cd91b7601448d3809701c9002e00e8013000208bc09d815500da02340018121024600ec2a7802f089212ec26784cd30ae002c0078fe88017111c224802f0a9e00c400585a101b9003e009806d011a36ec0db8249046a059c1328b588007004c00b800f0005005e00e802c8007004c00b809f001a284446180370006020a00bc001045e04ec08f801d02aa00ec0068017004628444d0921f0a76094c0e4801e8047000411780c7018200647dc88c3004600fc75d400b899e12ec2cf800a803f004c046806d005100360098001004e08bc09d8155001a0234036801f1fd900a60398cd8803f0074000800d004e08bc09d803b003e1204018401f80260034013808d02a5003600e8001004e08bc09d8155007603cc01480bf0042039c07d8015023620ec08b826900aa0034144850f0a42220c3858422801b000400e803b00aa08bc0b197ed003e19e405d89190019005600e803b01e602fc01081010a1e007c00a4029803a000401980f3004e08bc09d803b02ea00940148041006a0082014c0291d4d00d60798027024604740af803480670074019403582ee08da019c115248a00ea018c1b903dd00be260945c803b00740004027800a000200bc013001f02047534003811a3a9a000c003034e004c013800102ba0bdc0d0808109c652c440d87fb006a004c06d80ef03160be2000c02f0eba005c00782f90002009400983f50062491404781148003005c3ae800f005e004c2798ff3243e00ec000809d0676414c7f84017802e00bc3ae81891fe5005e331802f0a9a00cc0128031007221c44218013018603f400b403980261b74331875d0ebe060c38e81f3069a47c40b780b52fee509c531403380261d740b9921f0076033404e8ff08063004c36e86f50076027403192b1065100be00980270eba01ec04681dd032e03cc16f8149005e487c02c80250dba00c41fe8033089206e4022403385be1d7406d834d02fe408c0c140318026023403d811d020100be958801300761c7c04e8da514c5009e01381d505be00bc01d80b710da178c330922b14c500be3ae802703aa0d3439a853b223e00ac36e818310de094c40a82ed0189009e0ea82df03360bda00cc0ef0032148cb018106803303bcce28106802f173402c401380c2006400b8027002647c408e914a805b485401d402b8076447c0124027804e068c048802d03da016c0158024805b0064074803a8057006490f803a804f004c04881bb0336015a00dc0a10692096a00cc013003206ec03091dd0035006603080050032065c0134019803206ec8a5801280330184b7380250032013400dc1ed000a02bc09d8155028204ba00cc091034600bc0cd81ec800709e40ad4001803200ec00d80010006006c01d801905c20cd410781ab0332027419a83130d7200940268027804e068a001c061013a083c80082bb057a3c340df8e2880030004015801b007600640168167027600cc001809d007100b600d80a2800300ac00d80ff21160554000803d00620294036802d0112009408a8259009a047c11980b100ed00c600d803b003200c201ec02b2116006c01d80190072010c01e83430e6e3c02021c3650e6e3faa01ec03b0032006c000854d0056422c01c809d00c2055417080a500da077c01280bf009a010c0cc81810356309439b81c31e6100e61078efd05763fba000c0010036000c01d801902c10006015803d2116006401d801b000200f40aa803900623774036816102ca00b408f8258808701e40db81650982012a01ec01b0079000600d803b0032009401880a502aa000409d822f01b2033c030402b803600ec00c802b00c202740218155039a009435c90008087006c01580190086076401d8061013a01241074039817e01b4018402b80760014057813b0056006401d8155008e009435b8038808f0554021c019003600ec0188ddd00da02fc0d6402b80760cd401d801b00320b84107809d012a569c0d898c70121009e0ac8090803700ec00d801d866a000200dc02b0076013c00d81c10c3206cc0b380930b5606bc021802b01c600ec00c801d008e5a0c35c802505f64d6c805865a803b033424f8809097a034401280bd00ca06247fc401b808600ac071803b003a006c013842a8037014c02e85a90132187400d801d008600ac07f82bb1d9609946c6811d1c79014e0d9801d008600ac071803b00a60d94001813a804f1ae421b82a9004a009c1d1405380a6) (ReplayFast.packedGroup 2 0x1400384e300420002003c009000e296a005ca53001303d48f8914b004e0472003c027000a02e40148007004a0024391813b02aa03c40528fa305ba435c0d08eae800f00a400297ed027e001c0b68379323204dc5284007805202e4948835f0342042a002c029002a268400289b3003e002c00189af001a)) (q (ReplayFast.packedGroup 1 0x19436e800f109a20540a796b51419002e01480ab0001001e01480010156000c0038001002600a2004c0010052009c0cb9214800f005c54b40018016) (ReplayFast.packedGroup 0 0xa400092450006045400040038006002400280070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41233 : (runProg 6 (evenMask 217) (s41233,get4 s41233 0) p41233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R (R Z7851 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u88 Z1028 88),(R (R Z5057 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1939,Z6554,Z1939,Z1939⟩,⟨Z2673,(R Z7242 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z177,Z4012,Z177,Z177⟩,⟨(R u88 Z1246 88),(R (R Z5166 u14 14) u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2155,(R Z6769 u16 16),Z2155,Z2155⟩,⟨(R Z2836 u87 87),(R Z7358 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z353,(R Z4496 u27 27),Z353,Z353⟩,⟨(R Z1461 u90 90),Z5473,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2307 45),Z6908,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3077 u64 64),(R Z7477 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z750,Z4871,Z750,Z750⟩,⟨(R Z1674 u128 128),Z6072,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2515 113),(R Z7057 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R (R Z5079 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1989,(R (R Z6650 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R Z7281 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4142 u14 14) u27 27) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1312 26),(R (R Z5182 u14 14) u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2206,Z6802,Z2206,Z2206⟩,⟨(R u88 Z2873 88),(R (R Z7383 u16 16) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4688,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u93 Z1509 93),(R Z5699 u27 27),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2325 109),Z6937,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3119 45),Z7534,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4904 u14 14) u76 76) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1773,Z6214,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5098 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2041,Z6716,Z2041,Z2041⟩,⟨Z2769,(R Z7304 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z276,(R (R Z4169 u14 14) u78 78),Z276,Z276⟩,⟨Z1387,Z5205,Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z6845,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2973,Z7408,Z2973,Z2973⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4752 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1560,Z5779,Z1560,Z1560⟩,⟨(R u109 Z2363 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R (R Z7565 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z932,(R Z4930 u76 76),Z932,Z932⟩,⟨Z1837,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3505,Z7792,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1162 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2060,Z6741,Z2060,Z2060⟩,⟨Z2786,(R (R Z7326 u16 16) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4186 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1413,Z5311,Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3016 43),Z7449,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4775,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,Z5841,Z1617,Z1617⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7022 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3234 u64 64),(R Z7619 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z997,(R Z5018 u76 76),Z997,Z997⟩,⟨Z1878,Z6386,Z1878,Z1878⟩,⟨Z2652,(R Z7184 u16 16),Z2652,Z2652⟩,⟨Z3632,(R (R Z7829 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1032 88),(R (R Z5064 u14 14) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1958,Z6574,Z1958,Z1958⟩,⟨Z2677,Z7250,Z2677,Z2677⟩⟩,⟨⟨(R Z188 u76 76),Z4036,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z5170 u14 14) u78 78),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2178,(R Z6776 u16 16),Z2178,Z2178⟩,⟨Z2840,(R Z7363 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4588,Z366,Z366⟩,⟨(R (R Z1465 u76 76) u90 90),Z5499,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2311 45),(R Z6919 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R (R Z7482 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z767,Z4876,Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6092,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7065 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,(R (R Z7729 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,(R (R Z5083 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z1993 u104 104),(R (R (R Z6670 u64 64) u104 104) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2731,(R (R Z7289 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4154 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1316 26),(R (R Z5186 u14 14) u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),Z6811,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z7388 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1515 93),Z5756,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2329,(R (R Z6945 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7548,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R (R Z6232 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R (R Z7768 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5128 u14 14) u27 27) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2047 u104 104),Z6722,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2774,(R Z7309 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z286,(R (R Z4173 u14 14) u78 78),Z286,Z286⟩,⟨Z1391,(R Z5257 u27 27),Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z6852,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2984,(R Z7417 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4759 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1581 23),Z5791,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7000 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3201,Z7593,Z3201,Z3201⟩⟩,⟨⟨(R Z960 u27 27),(R Z4947 u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1849,Z6312,Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z7168,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3521,(R Z7797 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u23 Z1167 23),(R (R Z5154 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2064,Z6745,Z2064,Z2064⟩,⟨(R u23 Z2796 23),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z330,(R Z4208 u27 27),Z330,Z330⟩,⟨(R u26 Z1427 26),(R Z5362 u27 27),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2252 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z7455 u104 104),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4787 u27 27),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5962,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2486 u104 104) u128 128),Z7027,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3258 u128 128),Z7624,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1004,(R Z5026 u76 76),Z1004,Z1004⟩,⟨(R Z1885 u104 104),Z6434,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2660,Z7189,Z2660,Z2660⟩,⟨Z3641,(R Z7834 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,(R (R Z5068 u14 14) u78 78),Z1039,Z1039⟩,⟨Z1965,Z6586,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u76 76),(R (R (R Z4052 u14 14) u76 76) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z6784,Z2198,Z2198⟩,⟨Z2852,(R Z7368 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4616,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R Z5667 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6925 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3099 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z775,Z4884,Z775,Z775⟩,⟨Z1754,Z6112,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z7079,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7739,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5087 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2006,Z6694,Z2006,Z2006⟩,⟨Z2748,(R Z7294 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z247,(R (R Z4159 u14 14) u78 78),Z247,Z247⟩,⟨(R u26 Z1320 26),(R (R Z5190 u14 14) u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2223 43),Z6815,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R Z7392 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4728,Z455,Z455⟩,⟨Z1519,Z5765,Z1519,Z1519⟩,⟨(R u45 Z2334 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7555 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z6256 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7146 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7782 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R (R (R Z5132 u14 14) u27 27) u78 78),Z1138,Z1138⟩,⟨Z2052,Z6726,Z2052,Z2052⟩,⟨Z2778,(R Z7316 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4177 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1399,Z5281,Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2994 u90 90),Z7434,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4763 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1601 93),Z5807,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7005,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3205 u128 128),Z7601,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4963 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1858,(R Z6328 u104 104),Z1858,Z1858⟩,⟨Z2639,(R Z7174 u16 16),Z2639,Z2639⟩,⟨Z3613,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u88 Z1238 88),(R (R Z5158 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2068,Z6755,Z2068,Z2068⟩,⟨Z2816,(R Z7348 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z341,Z4232,Z341,Z341⟩,⟨Z1431,Z5382,Z1431,Z1431⟩,⟨(R u107 Z2273 107),Z6888,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),(R (R Z7460 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4798,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1653 88),(R (R Z6026 u64 64) u128 128),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2507 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R (R Z7629 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5035 u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1889 u104 104),Z6506,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2665,(R Z7196 u104 104),Z2665,Z2665⟩,⟨Z3656,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z5072 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1979,(R (R Z6598 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4126 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1308 26),(R (R Z5178 u14 14) u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2202,Z6790,Z2202,Z2202⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7378 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z384,Z4640,Z384,Z384⟩,⟨(R u93 Z1501 93),(R Z5678 u27 27),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2321 109),(R Z6929 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u128 128),(R Z7525 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z813,Z4891,Z813,Z813⟩,⟨Z1769,Z6174,Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R Z7101 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R Z7754 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1124 88),(R (R Z5094 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2021,(R (R Z6708 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2757,(R Z7299 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z270,(R (R Z4165 u14 14) u78 78),Z270,Z270⟩,⟨(R u26 Z1324 26),Z5199,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2227 107),Z6839,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2959 26),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4745 u76 76),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1537 26),Z5770,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2357 109),Z6966,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3179 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1819 107),(R (R Z6272 u16 16) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,Z7787,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R (R Z5136 u14 14) u27 27) u78 78),Z1146,Z1146⟩,⟨Z2056,(R Z6732 u16 16),Z2056,Z2056⟩,⟨Z2782,(R Z7321 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4181 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1409,Z5301,Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R Z6869 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2998 u90 90),Z7442,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4767 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1608,Z5825,Z1608,Z1608⟩,⟨(R Z2457 u16 16),(R (R Z7015 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z7612 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z989,(R (R Z4997 u27 27) u76 76),Z989,Z989⟩,⟨Z1866,(R (R Z6346 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2647,(R Z7179 u16 16),Z2647,Z2647⟩,⟨Z3617,(R Z7821 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,(R (R Z3978 u14 14) u78 78),Z165,Z165⟩,⟨(R u88 Z1242 88),(R (R Z5162 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,(R Z7354 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),Z4252,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1446,Z5409,Z1446,Z1446⟩,⟨(R u45 Z2297 45),Z6898,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3073 u64 64),Z7470,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4864,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u88 Z1662 88),Z6046,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2511 113),(R Z7047 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7695,Z3328,Z3328⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5045 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z1924 109),Z6534,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2669,Z7218,Z2669,Z2669⟩,⟨Z3675,(R (R Z7847 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R (R Z7852 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z5058 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1943,Z6562,Z1943,Z1943⟩,⟨Z2674,Z7246,Z2674,Z2674⟩⟩,⟨⟨Z180,Z4016,Z180,Z180⟩,⟨(R u88 Z1247 88),(R (R Z5167 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2175,(R Z6770 u16 16),Z2175,Z2175⟩,⟨(R Z2837 u87 87),(R Z7359 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z354,(R Z4508 u27 27),Z354,Z354⟩,⟨(R (R Z1462 u76 76) u90 90),Z5478,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2308 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z752,Z4872,Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6074,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7059 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,(R (R Z7704 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z5080 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1990 u104 104),(R (R Z6652 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2720 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4144 u14 14) u27 27) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1313 26),(R (R Z5183 u14 14) u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2211 43),Z6803,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u88 Z2879 88),(R (R Z7384 u16 16) u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z396 88),Z4692,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u93 Z1510 93),(R Z5701 u27 27),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2326 109),(R Z6940 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),Z7536,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4905 u14 14) u76 76) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1774,Z6218,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z7122 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R (R Z7762 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5099 u14 14) u78 78),Z1131,Z1131⟩,⟨(R Z2043 u104 104),Z6717,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2770,(R Z7305 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z277,(R (R Z4170 u14 14) u78 78),Z277,Z277⟩,⟨Z1388,Z5206,Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2975,(R (R Z7410 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4753 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5781,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R Z2381 u78 78),Z6992,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3184 u64 64),(R (R Z7566 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4940 u27 27) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1840,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z7163,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,(R (R Z7793 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1163 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2061,(R Z6742 u104 104),Z2061,Z2061⟩,⟨Z2787,(R Z7327 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4188 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1424 26),(R Z5353 u27 27),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2249 43),Z6878,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),Z7450,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4780,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1623 u87 87),Z5843,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2483 u104 104),(R Z7023 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3235 u64 64),(R Z7620 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z998,(R Z5021 u76 76),Z998,Z998⟩,⟨Z1879,Z6416,Z1879,Z1879⟩,⟨Z2653,(R Z7185 u16 16),Z2653,Z2653⟩,⟨Z3633,(R (R Z7831 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1033 88),(R (R Z5065 u14 14) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1959,(R Z6578 u104 104),Z1959,Z1959⟩,⟨Z2678,(R Z7251 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R Z189 u76 76),Z4044,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5171 u14 14) u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2179,(R Z6777 u16 16),Z2179,Z2179⟩,⟨Z2841,(R (R Z7364 u16 16) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4592,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z5663 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z6922 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,Z7483,Z3093,Z3093⟩⟩,⟨⟨Z772,Z4878,Z772,Z772⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,(R (R Z7732 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5084 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1994,Z6674,Z1994,Z1994⟩,⟨Z2734,(R (R Z7291 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4156 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1317 26),(R (R Z5187 u14 14) u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2218 43),(R Z6812 u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),(R Z7389 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1516 93),Z5757,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2330 45),Z6954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R (R Z7551 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4912 u14 14) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R Z6234 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z7139 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z7775 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5129 u14 14) u27 27) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2048,Z6723,Z2048,Z2048⟩,⟨Z2775,(R Z7310 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z289,(R (R Z4174 u14 14) u78 78),Z289,Z289⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨(R u107 Z2237 107),Z6853,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,Z7418,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4760 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1582,Z5792,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7002,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3202,(R (R Z7596 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z971,(R Z4949 u76 76),Z971,Z971⟩,⟨Z1850,Z6314,Z1850,Z1850⟩,⟨Z2626,(R (R Z7169 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3524,(R (R Z7802 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u23 Z1168 23),(R (R Z5155 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2065,(R (R Z6747 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u23 Z2797 23),(R Z7343 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨(R u26 Z1428 26),Z5373,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2269 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),Z7456,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4789,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5990,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z7028,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1005,(R Z5030 u76 76),Z1005,Z1005⟩,⟨(R Z1886 u104 104),Z6436,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2662,Z7191,Z2662,Z2662⟩,⟨Z3652,(R Z7835 u104 104),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5069 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1969,Z6588,Z1969,Z1969⟩,⟨(R u49 Z2688 49),Z7260,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4120 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6786,Z2199,Z2199⟩,⟨(R Z2861 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨(R u93 Z1498 93),(R Z5669 u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z6926 u16 16) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3100 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z776,Z4885,Z776,Z776⟩,⟨Z1755,(R Z6148 u104 104),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7090,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,(R (R Z7740 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R (R (R Z5090 u14 14) u27 27) u78 78),Z1115,Z1115⟩,⟨Z2017,(R (R Z6698 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2749,(R Z7296 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z263,(R (R Z4160 u14 14) u78 78),Z263,Z263⟩,⟨(R u26 Z1321 26),(R (R Z5191 u14 14) u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2224 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R Z7393 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4732,Z459,Z459⟩,⟨(R u26 Z1530 26),Z5766,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2335 45),Z6961,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4916 u14 14) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6258 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,(R (R Z7151 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3467,(R Z7783 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R (R (R Z5133 u14 14) u27 27) u78 78),Z1139,Z1139⟩,⟨Z2053,Z6727,Z2053,Z2053⟩,⟨Z2779,(R Z7317 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z296,(R (R Z4178 u14 14) u78 78),Z296,Z296⟩,⟨Z1403,Z5282,Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R Z6863 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2995 u90 90),Z7435,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4764 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1602 93),Z5814,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7007,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3206 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4992 u27 27) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1859,Z6332,Z1859,Z1859⟩,⟨Z2640,(R Z7175 u16 16),Z2640,Z2640⟩,⟨Z3614,(R (R Z7811 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R u88 Z1239 88),(R (R Z5159 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2069,(R Z6758 u104 104),Z2069,Z2069⟩,⟨Z2818,(R Z7351 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z344,Z4240,Z344,Z344⟩,⟨Z1432,Z5384,Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z6893,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R Z7462 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4859,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 Z1656 88),(R (R Z6028 u64 64) u128 128),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2508 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R Z7631 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1017,(R Z5036 u76 76),Z1017,Z1017⟩,⟨Z1890,Z6518,Z1890,Z1890⟩,⟨Z2666,Z7197,Z2666,Z2666⟩,⟨Z3660,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),(R (R Z5073 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1986,(R (R Z6600 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R Z7272 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4128 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1309 26),(R (R Z5179 u14 14) u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2203,(R (R Z6792 u64 64) u128 128),Z2203,Z2203⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7379 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4644,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1503 93),(R Z5685 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3104 u128 128),Z7527,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z823,Z4892,Z823,Z823⟩,⟨Z1770,Z6194,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z7102,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3397,(R Z7755 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1125 88),(R (R Z5095 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2022,(R (R Z6710 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2762,(R (R Z7301 u16 16) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4166 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1325 26),Z5202,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2228 107),Z6840,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u26 Z2962 26),Z7402,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4746 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1547 93),Z5772,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2358 109),Z6967,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3180 u64 64),Z7561,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z906,(R (R (R Z4920 u14 14) u76 76) u78 78),Z906,Z906⟩,⟨(R u107 Z1827 107),(R Z6278 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7158 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,Z7788,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),(R (R (R Z5137 u14 14) u27 27) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2057,Z6734,Z2057,Z2057⟩,⟨Z2783,(R Z7322 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z300,(R (R Z4182 u14 14) u78 78),Z300,Z300⟩,⟨Z1410,Z5306,Z1410,Z1410⟩,⟨(R u43 Z2245 43),(R Z6870 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R (R Z7443 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4768,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1610 93),Z5828,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7016 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),Z7613,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z991,(R (R Z4999 u27 27) u76 76),Z991,Z991⟩,⟨Z1867,(R (R Z6348 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2648,(R Z7180 u16 16),Z2648,Z2648⟩,⟨Z3618,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,(R (R Z3980 u14 14) u78 78),Z166,Z166⟩,⟨(R u88 Z1243 88),(R (R Z5163 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R Z7355 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z350 u87 87),Z4312,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1448,Z5411,Z1448,Z1448⟩,⟨(R u45 Z2299 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R Z7474 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4866,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1663,Z6058,Z1663,Z1663⟩,⟨(R u113 Z2512 113),Z7049,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R (R Z7696 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1024,(R Z5048 u76 76),Z1024,Z1024⟩,⟨(R u109 Z1925 109),Z6542,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R (R Z7226 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3680,(R (R Z7848 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R (R (R Z5061 u14 14) u27 27) u78 78),Z1030,Z1030⟩,⟨Z1955,(R (R Z6566 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2675,(R (R Z7247 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z183,Z4020,Z183,Z183⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5168 u14 14) u78 78),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2176,(R (R Z6773 u16 16) u104 104),Z2176,Z2176⟩,⟨(R Z2838 u87 87),(R Z7360 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z357,(R Z4512 u27 27),Z357,Z357⟩,⟨(R (R Z1463 u76 76) u90 90),Z5483,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2309 45),(R Z6917 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,Z7479,Z3080,Z3080⟩⟩,⟨⟨Z755,Z4873,Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6078 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z7721 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1102,(R (R Z5081 u14 14) u78 78),Z1102,Z1102⟩,⟨(R Z1991 u104 104),(R Z6658 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2725 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4150 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1314 26),(R (R Z5184 u14 14) u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7385 u16 16) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z401 u104 104),Z4704,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u93 Z1513 93),Z5753,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2327 109),Z6941,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R (R Z7538 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z828 u76 76),(R (R (R Z4906 u14 14) u76 76) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1775,Z6226,Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7129,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,(R (R Z7765 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),(R (R Z5100 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2044 u104 104),Z6718,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2771,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z283,(R (R Z4171 u14 14) u78 78),Z283,Z283⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R u107 Z2234 107),(R Z6850 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2978,Z7413,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z4756 u14 14) u27 27) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1572,Z5786,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6995 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,(R (R Z7587 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z934 u90 90),(R Z4942 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1841,Z6296,Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z7164,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3510,(R (R Z7795 u64 64) u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1164 23),(R (R Z5152 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2062,Z6743,Z2062,Z2062⟩,⟨Z2789,(R Z7328 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z322,Z4196,Z322,Z322⟩,⟨(R u26 Z1425 26),(R Z5358 u27 27),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2250 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),Z7451,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨Z1625,Z5854,Z1625,Z1625⟩,⟨(R Z2484 u128 128),(R Z7024 u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3236 u64 64),(R (R (R Z7622 u64 64) u104 104) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z999,(R Z5023 u76 76),Z999,Z999⟩,⟨Z1883,(R Z6426 u104 104),Z1883,Z1883⟩,⟨Z2654,(R Z7186 u16 16),Z2654,Z2654⟩,⟨Z3635,(R (R Z7832 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1034 88),(R (R Z5066 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1962,(R Z6580 u104 104),Z1962,Z1962⟩,⟨Z2679,Z7252,Z2679,Z2679⟩⟩,⟨⟨Z190,Z4048,Z190,Z190⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5172 u14 14) u78 78),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2195,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2843,(R Z7365 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4596,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),(R Z5664 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z6923 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3094,(R (R Z7485 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z773,Z4879,Z773,Z773⟩,⟨Z1742,(R (R Z6098 u64 64) u128 128),Z1742,Z1742⟩,⟨Z2522,Z7077,Z2522,Z2522⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R (R Z5085 u14 14) u78 78),Z1112,Z1112⟩,⟨(R Z1995 u104 104),(R (R Z6686 u64 64) u128 128),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2745,(R (R Z7292 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4157 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1318 26),(R (R Z5188 u14 14) u78 78),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2221 43),Z6813,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),(R Z7390 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4720,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1517 93),Z5759,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2331 45),Z6955,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R Z7552 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4913 u14 14) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,(R Z6236 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7142,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7778,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R u88 Z1136 88),(R (R (R Z5130 u14 14) u27 27) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2050,Z6724,Z2050,Z2050⟩,⟨Z2776,(R Z7311 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z292,(R (R Z4175 u14 14) u78 78),Z292,Z292⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R u107 Z2238 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,Z7419,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4761 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1592 23),Z5797,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7003 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3203,(R Z7599 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z982,(R Z4960 u76 76),Z982,Z982⟩,⟨Z1853,Z6316,Z1853,Z1853⟩,⟨Z2628,(R (R Z7171 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3536,(R Z7803 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z5156 u14 14) u78 78),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2066,(R Z6748 u16 16),Z2066,Z2066⟩,⟨(R u23 Z2807 23),(R Z7344 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z333,Z4220,Z333,Z333⟩,⟨(R u26 Z1429 26),Z5379,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2270 107),(R Z6885 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),Z7457,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4793,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5994,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),Z7627,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1009,(R Z5031 u76 76),Z1009,Z1009⟩,⟨Z1887,(R (R Z6446 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2663,Z7192,Z2663,Z2663⟩,⟨Z3653,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1067 u29 29),(R (R Z5070 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z7263,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,(R (R Z4122 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1299 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2200,Z6788,Z2200,Z2200⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z381,Z4624,Z381,Z381⟩,⟨(R u93 Z1499 93),(R Z5670 u27 27),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z6927 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u128 128),Z7518,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z811,Z4886,Z811,Z811⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z7091,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3392,(R (R Z7747 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R Z5092 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2018,(R (R Z6700 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2750,(R Z7297 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4162 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1322 26),(R (R Z5192 u14 14) u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2225 43),Z6835,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2953 26),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4733 u14 14) u76 76) u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1532 26),Z5768,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2337 45),Z6962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z7557,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4917 u14 14) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6260 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z7152 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z7784 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R (R (R Z5134 u14 14) u27 27) u78 78),Z1140,Z1140⟩,⟨Z2054,Z6728,Z2054,Z2054⟩,⟨Z2780,(R Z7318 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4179 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1407,Z5295,Z1407,Z1407⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨(R Z2996 u90 90),(R Z7438 u104 104),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4765 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1604,Z5818,Z1604,Z1604⟩,⟨Z2435,(R (R Z7008 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3207 u128 128),(R Z7606 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z986,(R (R Z4993 u27 27) u76 76),Z986,Z986⟩,⟨Z1862,Z6334,Z1862,Z1862⟩,⟨Z2645,(R Z7177 u16 16),Z2645,Z2645⟩,⟨Z3615,(R (R Z7816 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨(R u88 Z1240 88),(R (R Z5160 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2072,Z6759,Z2072,Z2072⟩,⟨Z2819,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z347 u87 87),Z4246,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1433,Z5385,Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z6896,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R (R Z7467 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4861,Z724,Z724⟩,⟨Z1657,Z6034,Z1657,Z1657⟩,⟨(R u113 Z2509 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R (R Z7632 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u88 Z1020 88),(R Z5042 u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u45 Z1892 45),(R (R Z6530 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,Z7200,Z2667,Z2667⟩,⟨Z3671,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5076 u14 14) u27 27) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,(R (R Z6626 u64 64) u128 128),Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4130 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1310 26),(R (R Z5180 u14 14) u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,⟨Z2867,(R Z7381 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u88 Z387 88),Z4648,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u93 Z1506 93),(R Z5691 u27 27),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7528,Z3105,Z3105⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4894,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1771,Z6198,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z7103,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,(R Z7756 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R (R Z5096 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2035,(R (R Z6712 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2763,(R Z7302 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4167 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1326 26),Z5203,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2229 107),Z6843,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2964 26),(R Z7405 u104 104),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4748 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1549 93),Z5776,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2360 109),Z6968,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3181 u64 64),Z7562,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4921 u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1828 107),(R Z6280 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z7159 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,(R (R Z7790 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1160 23),(R (R Z5148 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2058,Z6735,Z2058,Z2058⟩,⟨Z2784,(R Z7323 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4183 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1411,Z5307,Z1411,Z1411⟩,⟨(R u43 Z2246 43),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),Z7444,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4772 u27 27),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1611 93),Z5830,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7018,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R (R Z7617 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z992,(R (R Z5001 u27 27) u76 76),Z992,Z992⟩,⟨Z1873,Z6364,Z1873,Z1873⟩,⟨Z2650,(R Z7181 u16 16),Z2650,Z2650⟩,⟨Z3619,Z7823,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z167,Z3984,Z167,Z167⟩,⟨(R u88 Z1244 88),(R (R Z5164 u14 14) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R (R Z7356 u16 16) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z351 u87 87),(R Z4476 u27 27),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1457,Z5414,Z1457,Z1457⟩,⟨(R u45 Z2300 45),(R Z6901 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R Z7475 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4868,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1665 88),Z6062,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2513 113),(R Z7053 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z7699 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1026 88),(R Z5053 u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1930 109),Z6550,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z7238,Z2671,Z2671⟩,⟨Z3683,Z7849,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z5063 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1956,(R (R Z6568 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2676,Z7248,Z2676,Z2676⟩⟩,⟨⟨Z186,Z4032,Z186,Z186⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5169 u14 14) u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2177,(R Z6775 u16 16),Z2177,Z2177⟩,⟨(R Z2839 u87 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z360,Z4560,Z360,Z360⟩,⟨(R Z1464 u76 76),Z5494,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2310 45),(R Z6918 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z7480,Z3082,Z3082⟩⟩,⟨⟨Z758,Z4874,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6080 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7064 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R (R Z5082 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1992 u104 104),(R Z6666 u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2726 113),Z7287,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4152 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1315 26),(R (R Z5185 u14 14) u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z6809,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4708,Z406,Z406⟩,⟨(R u93 Z1514 93),Z5754,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2328 109),Z6942,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R (R Z7545 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R (R Z4909 u14 14) u27 27) u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1778,(R (R Z6230 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7134,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,(R (R Z7767 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),(R (R Z5101 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2046 u104 104),Z6721,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2772,(R Z7307 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z285,(R (R Z4172 u14 14) u78 78),Z285,Z285⟩,⟨Z1390,(R Z5253 u27 27),Z1390,Z1390⟩,⟨(R u107 Z2235 107),Z6851,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2983,Z7414,Z2983,Z2983⟩⟩,⟨⟨Z512,(R (R Z4758 u14 14) u78 78),Z512,Z512⟩,⟨(R u23 Z1580 23),Z5789,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6997,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3193,Z7588,Z3193,Z3193⟩⟩,⟨⟨Z936,(R Z4946 u76 76),Z936,Z936⟩,⟨Z1847,Z6298,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z7167,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3517,(R (R Z7796 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),(R (R Z5153 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2063,Z6744,Z2063,Z2063⟩,⟨Z2795,(R Z7330 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z328,(R Z4206 u27 27),Z328,Z328⟩,⟨(R u26 Z1426 26),(R Z5360 u27 27),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2251 43),Z6881,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4782,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1626,Z5864,Z1626,Z1626⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3237,Z7623,Z3237,Z3237⟩⟩,⟨⟨Z1003,(R Z5024 u76 76),Z1003,Z1003⟩,⟨(R Z1884 u104 104),(R Z6428 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2659,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3639,(R Z7833 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z5067 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1964,Z6582,Z1964,Z1964⟩,⟨Z2680,Z7255,Z2680,Z2680⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4050 u14 14) u76 76) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1253 88),(R (R Z5173 u14 14) u78 78),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2197,Z6780,Z2197,Z2197⟩,⟨Z2846,(R Z7366 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4612,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R Z5665 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z6924 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3098,(R (R Z7487 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z774,Z4881,Z774,Z774⟩,⟨Z1743,(R (R Z6100 u64 64) u128 128),Z1743,Z1743⟩,⟨(R u49 Z2523 49),Z7078,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3378,Z7737,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R (R Z5086 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1996,(R (R Z6688 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2746,(R Z7293 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z244,(R (R Z4158 u14 14) u78 78),Z244,Z244⟩,⟨(R u26 Z1319 26),(R (R Z5189 u14 14) u78 78),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2222 43),Z6814,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4724,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1518 93),Z5763,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2332 45),Z6956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7554 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4914 u14 14) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z6252 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R Z7781 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u88 Z1137 88),(R (R (R Z5131 u14 14) u27 27) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2051,(R Z6725 u104 104),Z2051,Z2051⟩,⟨Z2777,(R (R Z7314 u16 16) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4176 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1398,Z5275,Z1398,Z1398⟩,⟨(R u107 Z2239 107),(R Z6857 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2993,(R (R Z7422 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4762 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1599 93),Z5798,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7004,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3204,Z7600,Z3204,Z3204⟩⟩,⟨⟨(R Z983 u87 87),(R Z4961 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1856,(R Z6326 u104 104),Z1856,Z1856⟩,⟨Z2633,(R Z7173 u16 16),Z2633,Z2633⟩,⟨Z3543,(R Z7805 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5157 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2067,Z6754,Z2067,Z2067⟩,⟨Z2815,(R (R Z7347 u16 16) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z335,Z4224,Z335,Z335⟩,⟨Z1430,Z5380,Z1430,Z1430⟩,⟨(R u107 Z2271 107),Z6887,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),Z7459,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6014,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z7031,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u128 128),Z7628,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z5033 u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1888 u104 104),(R (R Z6448 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2664,Z7193,Z2664,Z2664⟩,⟨Z3654,(R Z7838 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,Z6594,Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4124 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1304 u90 90),(R (R Z5177 u14 14) u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,Z6789,Z2201,Z2201⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7377 u16 16) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4636,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1500 93),(R Z5672 u27 27),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2320 109),(R Z6928 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,Z7522,Z3102,Z3102⟩⟩,⟨⟨Z812,Z4887,Z812,Z812⟩,⟨Z1768,(R Z6172 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3394,(R (R Z7753 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1123 88),(R (R Z5093 u14 14) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2020,(R (R Z6706 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2754,(R Z7298 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4164 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1323 26),(R Z5196 u27 27),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2226 107),(R (R Z6838 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u26 Z475 26),(R Z4741 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1534,Z5769,Z1534,Z1534⟩,⟨(R u109 Z2356 109),(R Z6965 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3176,Z7558,Z3176,Z3176⟩⟩,⟨⟨Z883,(R (R (R Z4918 u14 14) u76 76) u78 78),Z883,Z883⟩,⟨(R u107 Z1818 107),(R (R Z6270 u16 16) u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z7154,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R (R (R Z5135 u14 14) u27 27) u78 78),Z1141,Z1141⟩,⟨Z2055,(R (R Z6730 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2781,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4180 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1408,Z5296,Z1408,Z1408⟩,⟨(R u43 Z2243 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2997 u90 90),Z7439,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z579,(R (R Z4766 u14 14) u78 78),Z579,Z579⟩,⟨Z1605,Z5819,Z1605,Z1605⟩,⟨(R Z2456 u64 64),(R Z7010 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4994 u27 27) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z6340,Z1863,Z1863⟩,⟨Z2646,(R Z7178 u16 16),Z2646,Z2646⟩,⟨Z3616,(R Z7819 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,(R Z3976 u76 76),Z164,Z164⟩,⟨(R u88 Z1241 88),(R (R Z5161 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6762,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2821,(R Z7353 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z348,Z4248,Z348,Z348⟩,⟨Z1444,Z5396,Z1444,Z1444⟩,⟨(R Z2294 u76 76),Z6897,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3067,Z7469,Z3067,Z3067⟩⟩,⟨⟨Z736,Z4863,Z736,Z736⟩,⟨(R u88 Z1659 88),(R Z6038 u16 16),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2510 113),(R Z7037 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩,⟨⟨(R u88 Z1021 88),(R Z5044 u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1918 109),(R (R Z6532 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R (R Z7201 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3672,(R (R Z7845 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5078 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1988,Z6638,Z1988,Z1988⟩,⟨(R u113 Z2718 113),(R Z7279 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4132 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1311 26),(R (R Z5181 u14 14) u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2205,Z6797,Z2205,Z2205⟩,⟨(R u88 Z2870 88),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4684,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1507 93),(R Z5693 u27 27),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2324 109),Z6936,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R (R Z7530 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4901,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1772,Z6206,Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z7104,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,(R Z7757 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5097 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2038,(R Z6715 u16 16),Z2038,Z2038⟩,⟨Z2768,(R Z7303 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4168 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1327 26),Z5204,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2230 107),Z6844,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2965 26),Z7407,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4751 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1554 93),Z5777,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2361 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4928 u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1830 107),(R Z6288 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R Z7160 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1161 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2059,Z6740,Z2059,Z2059⟩,⟨Z2785,(R Z7325 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z309,(R (R Z4184 u14 14) u78 78),Z309,Z309⟩,⟨Z1412,Z5309,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z6875,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),(R Z7447 u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z589,Z4774,Z589,Z589⟩,⟨(R u93 Z1614 93),Z5838,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7618 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R Z5012 u76 76),Z993,Z993⟩,⟨Z1877,Z6384,Z1877,Z1877⟩,⟨Z2651,(R Z7183 u16 16),Z2651,Z2651⟩,⟨Z3620,Z7827,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,(R Z4004 u27 27),Z174,Z174⟩,⟨(R u88 Z1245 88),(R (R Z5165 u14 14) u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2835 u87 87),(R Z7357 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4484 u27 27),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5445 u27 27),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2301 45),Z6907,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,(R Z7476 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R Z749 u16 16),Z4870,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1668 88),Z6070,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2514 113),(R Z7054 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1027 88),(R Z5054 u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1931 109),Z6552,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2672,Z7239,Z2672,Z2672⟩,⟨Z3684,(R (R Z7850 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41233 ok41233)
