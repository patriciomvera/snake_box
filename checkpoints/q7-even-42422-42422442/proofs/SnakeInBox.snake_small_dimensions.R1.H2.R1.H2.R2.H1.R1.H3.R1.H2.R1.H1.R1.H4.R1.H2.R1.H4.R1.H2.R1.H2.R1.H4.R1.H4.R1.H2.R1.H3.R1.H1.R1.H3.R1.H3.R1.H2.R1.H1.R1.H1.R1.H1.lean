import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s14994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8560036922513145774088) (lf 57349) (lf 57349)) (lf 15906201741) (lf 1827033) (lf 3358995)) (node (node (lf 9887797105876965343236) (lf 6789194543922755797030) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 101716973740197) (lf 12986944728738600517712) (lf 3375457)) (node (lf 83418980840614172431630340) (lf 1613893) (lf 7315742763) (lf 139648580960286)) (node (lf 999887088878010510) (lf 8781650092016033906830) (lf 7852679253) (lf 1004393985764278284))) (node (node (node (lf 4630618117) (lf 1153035862943596552) (lf 4630618117) (lf 4630618117)) (lf 16040468623) (lf 794713) (lf 3195173)) (node (lf 113809185431687) (lf 4362543157) (lf 942187) (lf 3441009)) (node (lf 2080563207) (lf 13490512007) (lf 15906726093) (lf 123157382692916)) (node (lf 1008911880453030032) (lf 62127843418129) (lf 7852597305) (lf 1004399484933111844))) (node (node (node (lf 9597689991) (lf 1153018271562596372) (lf 9597689991) (lf 9597689991)) (lf 1450129) (lf 1827037) (lf 3162419)) (node (lf 44533509398541) (lf 8254906427) (lf 15906709733) (lf 3416479)) (node (lf 101715094462601) (lf 8560262142083443769480) (lf 17114718415) (lf 1835104)) (node (lf 3288653833) (lf 132506252353741) (lf 2089087) (lf 1044957720908464176))) (node (node (node (lf 110511187435657) (lf 1044931881311469616) (lf 110511187435657) (lf 110511187435657)) (lf 102266662445202) (lf 6241820749) (lf 3227973)) (node (lf 7674638256168252833928) (lf 69823350956063) (lf 15638257863) (lf 98966247473176)) (node (lf 3959676955) (lf 130305886822541) (lf 141303419314385) (lf 8265069198701746569292)) (node (lf 163834346553387) (lf 102762974726248130400632852) (lf 141304291786944) (lf 8559919828922833928200)))) (node (node (node (node (lf 155659) (lf 8560081958509419560968) (lf 155659) (lf 155659)) (lf 15906152589) (lf 1827015) (lf 3408153)) (node (node (lf 9731940485) (lf 828759092620623920) (lf 9731940485) (lf 9731940485)) (lf 134702322573477) (lf 1585320401457315920) (lf 3490145)) (node (lf 99516071190661) (lf 11953940565911115702276) (lf 15906726091) (lf 113260301500446)) (node (lf 123705863954585) (lf 62127843434573) (lf 134706483601589) (lf 1004403881369075724))) (node (node (node (lf 10000343173) (lf 747685508469276684) (lf 10000343173) (lf 10000343173)) (lf 96768433111182) (lf 729113) (lf 3162407)) (node (lf 10671480971) (lf 532537) (lf 1990885) (lf 3178869)) (node (lf 10671546515) (lf 99135164195684672269221896) (lf 1080994218402152652) (lf 123157785346106)) (node (lf 12148056197) (lf 62128917192721) (lf 1693418338057388088) (lf 1004399485067329574))) (node (node (node (lf 11208417415) (lf 801730904363253796) (lf 11208417415) (lf 11208417415)) (lf 16174686353) (lf 1827019) (lf 3178813)) (node (lf 10035389090457605750792) (lf 138001260109995) (lf 16443613413) (lf 3441023)) (node (lf 101715094446217) (lf 5302214667) (lf 62129856913457) (lf 112162668904506)) (node (lf 7046750217) (lf 123709085524113) (lf 14093884494345342271550) (lf 122607492382770))) (node (node (node (lf 2885787659) (lf 101165807681592) (lf 2885787659) (lf 2885787659)) (lf 133053390676114) (lf 15101305037) (lf 3457353)) (node (lf 10403094675) (lf 4362592313) (lf 15503777959) (lf 139648178307096)) (node (lf 12550627475) (lf 8707854107422429315212) (lf 8892402629997261095088) (lf 123159530176596)) (node (lf 1532075) (lf 9003002018649834406036) (lf 3187075) (lf 828750301493657608)))) (node (node (node (node (lf 1204357) (lf 8560117987306438590472) (lf 1204357) (lf 1204357)) (lf 129754184630412) (lf 1630359) (lf 3391773)) (node (node (lf 1171471) (lf 936849882932035640) (lf 1171471) (lf 1171471)) (lf 134702591025301) (lf 8302034753247350751392) (lf 3309923)) (node (lf 810731505810817156) (lf 117111747289221) (lf 15772246187) (lf 139648580960286)) (node (lf 106113677861009) (lf 62128917192783) (lf 134706416484532) (lf 1004403881905946644))) (node (node (node (lf 11074117765) (lf 8560036924712169029644) (lf 11074117765) (lf 11074117765)) (lf 130853696225422) (lf 15101272265) (lf 3162411)) (node (lf 13892837519) (lf 12886417588) (lf 133056612319460) (lf 3375481)) (node (lf 31337759285257) (lf 128106595147973) (lf 140203907735787) (lf 1572928)) (node (lf 161635054706694) (lf 114912858316945) (lf 8523833451) (lf 140752454991910))) (node (node (node (lf 1677860873) (lf 140748495519780) (lf 1677860873) (lf 1677860873)) (lf 132504104607889) (lf 1728667) (lf 3244351)) (node (lf 88520417992841) (lf 137451504222362) (lf 16443547813) (lf 83572547584016)) (node (lf 6789122479188201341064) (lf 13893197963) (lf 132507192107241) (lf 139650460008506)) (node (lf 3825508361) (lf 696403) (lf 1153061709118554334) (lf 140752455139384))) (node (node (node (lf 11476770955) (lf 17181179966) (lf 11476770955) (lf 11476770955)) (lf 3557187605) (lf 778319) (lf 3457359)) (node (lf 1220629) (lf 141300197695665) (lf 7584161865) (lf 131951596797976)) (node (lf 1302559) (lf 100948774286038799349235726) (lf 7852679219) (lf 1004393985495842824)) (node (lf 15772115115) (lf 729111) (lf 3293443) (lf 140748226887688)))) (node (node (node (node (lf 80273610948740) (lf 8560226073697495678984) (lf 80273610948740) (lf 80273610948740)) (lf 11879669903) (lf 5973385289) (lf 3473695)) (node (lf 87420906365067) (lf 1098979476296319124) (lf 876645) (lf 3260781)) (node (lf 954862087250813060) (lf 1026937276964839556) (lf 13429734148749317144652) (lf 139650057355316)) (node (lf 864779649745617040) (lf 62127843418185) (lf 1040503) (lf 122607895838776))) (node (node (node (lf 13221798021) (lf 747685509006147604) (lf 13221798021) (lf 13221798021)) (lf 7583703057) (lf 1007691) (lf 3326251)) (node (lf 26939175854093) (lf 105565532881048) (lf 7315693637) (lf 3473785)) (node (lf 10330573028832560988168) (lf 128107132035209) (lf 17114734831) (lf 1687630)) (node (lf 3825524773) (lf 132506252353743) (lf 17114816699) (lf 122606955511850))) (node (node (node (lf 84122371432583) (lf 828755800662409258) (lf 84122371432583) (lf 84122371432583)) (lf 1378164162030886930) (lf 9224371956932425629850) (lf 3440961)) (node (lf 114910844690577) (lf 532533) (lf 7047274535) (lf 1179664)) (node (lf 7969822190145161576584) (lf 100344827939109294114947084) (lf 141303419347177) (lf 8265069196502723313736)) (node (lf 7046897713) (lf 1728659) (lf 141304358904001) (lf 140753059438696))) (node (node (node (lf 13624500363) (lf 140753058922600) (lf 13624500363) (lf 13624500363)) (lf 3557072917) (lf 1827023) (lf 3424599)) (node (lf 5704458261) (lf 140750441873584) (lf 128108541542600) (lf 105563719991326)) (node (lf 10551960982613777367054) (lf 8781650092566125297862) (lf 16577880243) (lf 950373879711924232)) (node (lf 11879669901) (lf 581655) (lf 3375377) (lf 8560027915313891016712))))) (node (node (node (node (node (lf 90117) (lf 7674611221371986198536) (lf 90117) (lf 90117)) (lf 11879620749) (lf 1777863) (lf 3227925)) (node (node (lf 9731940491) (lf 8560081975002093977638) (lf 9731940491) (lf 9731940491)) (lf 101716973740181) (lf 12986944728738600517712) (lf 3408225)) (node (lf 99516071190675) (lf 46734412161093) (lf 7449960491) (lf 102265185058846)) (node (lf 999886538786652302) (lf 1712209) (lf 7852564565) (lf 1004396184787566604))) (node (node (node (lf 2483200005) (lf 8707908112678497615880) (lf 2483200005) (lf 2483200005)) (lf 11476983951) (lf 6510288921) (lf 3227941)) (node (lf 10671497359) (lf 3825639449) (lf 1594336947366314084) (lf 3457393)) (node (lf 10268893331) (lf 13893165191) (lf 16175177957) (lf 105565599039546)) (node (lf 1351717) (lf 62128917192777) (lf 1693418338862825560) (lf 1004403882979688484))) (node (node (node (lf 11208302727) (lf 9002839851673342902292) (lf 11208302727) (lf 11208302727)) (lf 1974449) (lf 1810635) (lf 3195187)) (node (lf 44533509398537) (lf 3959840811) (lf 16443580645) (lf 3359103)) (node (lf 88520954912905) (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 1966192)) (node (lf 7046832167) (lf 123709085556881) (lf 14093884496544902529118) (lf 1062972119417978928))) (node (node (node (lf 684626317392527492) (lf 1098975076840013872) (lf 684626317392527492) (lf 684626317392527492)) (lf 133053390684339) (lf 761941) (lf 3293509)) (node (lf 1204243) (lf 69823216705567) (lf 15638257831) (lf 8264952076524132401176)) (node (lf 10671579283) (lf 8117504253868195217548) (lf 141303419314353) (lf 8855365009061525962828)) (node (lf 163834346430474) (lf 134704470204565) (lf 141304291655872) (lf 7674485120582419595272)))) (node (node (node (node (lf 1161938600137375748) (lf 7674647250169005228040) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 96768433094796) (lf 2023647) (lf 3424537)) (node (node (lf 13758505101) (lf 8560118009296671146032) (lf 13758505101) (lf 13758505101)) (lf 134702322573461) (lf 141302345441441) (lf 3514795)) (node (lf 117108257235077) (lf 117111747322053) (lf 15906726059) (lf 8855392005370522796062)) (node (lf 106113677910161) (lf 44535523155985) (lf 134705544077493) (lf 1044957718492545036))) (node (node (node (lf 11074084997) (lf 792721504743063564) (lf 11074084997) (lf 11074084997)) (lf 130853696258214) (lf 15101272277) (lf 3211559)) (node (lf 13892706443) (lf 4362543129) (lf 1925351) (lf 3228021)) (node (lf 10671546503) (lf 99135754527523827993837576) (lf 1957999) (lf 131953878499386)) (node (lf 15369412773) (lf 114912858317001) (lf 1693417238545760312) (lf 1004403883113906214))) (node (node (node (lf 13356032135) (lf 90170691403812) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 2056415) (lf 3244349)) (node (lf 10035389090457605734408) (lf 102816283967642) (lf 15906676933) (lf 3473791)) (node (lf 101715631349897) (lf 13893214411) (lf 62129722695729) (lf 113262180548666)) (node (lf 3825606693) (lf 132505178546321) (lf 141304358985975) (lf 122607895035960))) (node (node (node (lf 2885804043) (lf 1044936279357980728) (lf 2885804043) (lf 2885804043)) (lf 1482805) (lf 14832804045) (lf 3391821)) (node (lf 12013707411) (lf 4362592305) (lf 1908841) (lf 102264782405656)) (node (lf 12550627467) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 139653010145376)) (node (lf 1400971) (lf 9002984002601856041108) (lf 3227907) (lf 936836692550746120)))) (node (node (node (node (lf 1138823) (lf 1153022668803866632) (lf 1138823) (lf 1138823)) (lf 129753781928076) (lf 2023575) (lf 3359007)) (node (node (lf 17043571204107) (lf 140749836894264) (lf 17043571204107) (lf 17043571204107)) (lf 134702322458773) (lf 9445746397716005191840) (lf 3342691)) (node (lf 954846693886673028) (lf 954875284611965060) (lf 9224444023324234301610) (lf 102266661453876)) (node (lf 123705863905425) (lf 53331750412305) (lf 1103514964915290292) (lf 1044957719029415956))) (node (node (node (lf 13221601413) (lf 8560081960708442816524) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 15101272217) (lf 3195179)) (node (lf 7600770206283894702214) (lf 105565532881048) (lf 1876069) (lf 3408249)) (node (lf 10330428896601853558792) (lf 128107132035271) (lf 16175194347) (lf 139650862661696)) (node (lf 15503515783) (lf 123709085573321) (lf 8523833403) (lf 1004399485335765034))) (node (node (node (lf 40133852274697) (lf 792724804620124198) (lf 40133852274697) (lf 40133852274697)) (lf 1378133375302656018) (lf 2056395) (lf 3350935)) (node (lf 88520417976457) (lf 1126002723126591642) (lf 15369543845) (lf 86871082516496)) (node (lf 7969714099905612644488) (lf 1053955576194228362) (lf 141303419363565) (lf 7600977402648716738632)) (node (lf 7046897701) (lf 679955) (lf 1153061708850118878) (lf 127558314950718))) (node (node (node (lf 13624254603) (lf 1044942876427747396) (lf 13624254603) (lf 13624254603)) (lf 7852171315) (lf 1040479) (lf 3490127)) (node (lf 1677893651) (lf 141300197695649) (lf 860233) (lf 8855247890182446678046)) (node (lf 10551960965571011592206) (lf 100949364644900102929465358) (lf 16577896691) (lf 1004399483054063624)) (node (lf 12550758539) (lf 680007) (lf 3350935) (lf 6125057697579801018376)))) (node (node (node (node (lf 1089541) (lf 8707800026287440527368) (lf 1089541) (lf 1089541)) (lf 16040468651) (lf 729173) (lf 3490079)) (node (lf 9731956875) (lf 1098977826827436180) (lf 942181) (lf 3309933)) (node (lf 1237015) (lf 5302198343) (lf 1639370194860933196) (lf 7527109350565335220276)) (node (lf 1008894837821472912) (lf 44535388905489) (lf 17114783987) (lf 14966587454))) (node (node (node (lf 7231862348606289805445) (lf 792721505279934484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 614427) (lf 3178801)) (node (lf 26939175854089) (lf 1531963) (lf 7315693605) (lf 3506553)) (node (lf 10330573028832560971784) (lf 7969930299079227113608) (lf 16175194319) (lf 131955623329876)) (node (lf 2617548809) (lf 123709085573265) (lf 16846315707) (lf 1004400585250062384))) (node (node (node (lf 110511187370119) (lf 828759099197292592) (lf 110511187370119) (lf 110511187370119)) (lf 102816485367955) (lf 6510321749) (lf 3522881)) (node (lf 6493974569610265067656) (lf 173727132631092) (lf 7449927719) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 114912724033677) (lf 132507057856689) (lf 8855365006862502707272)) (node (lf 7046832137) (lf 1744981) (lf 141304358772929) (lf 6124949611188743929864))) (node (node (node (lf 1155085) (lf 6494001601647080685604) (lf 1155085) (lf 1155085)) (lf 7852171301) (lf 2089183) (lf 3359067)) (node (lf 46732801155093) (lf 140750441873568) (lf 131957033582792) (lf 109961766567966)) (node (lf 88521357582479) (lf 8191291231262545068174) (lf 16846315699) (lf 1004417075240370184)) (node (lf 15906250923) (lf 974871) (lf 3440913) (lf 6494001586253917896712))))) (node (node (node (node (node (lf 155653) (lf 6789194527430081380360) (lf 155653) (lf 155653)) (lf 15906250917) (lf 2023641) (lf 3277077)) (node (node (lf 112709673787531) (lf 8560118003799113007142) (lf 112709673787531) (lf 112709673787531)) (lf 134702591025331) (lf 1585320401457348696) (lf 3440993)) (node (lf 117108257235091) (lf 11953940561512800755716) (lf 16040960235) (lf 109961766567966)) (node (lf 88521357598865) (lf 44535523156041) (lf 7852433461) (lf 792710505801580556))) (node (node (node (lf 4630814725) (lf 8781695088973470040072) (lf 4630814725) (lf 4630814725)) (lf 16040419495) (lf 729161) (lf 3260709)) (node (lf 113810124972175) (lf 466997) (lf 1892581) (lf 3482023)) (node (lf 10671562903) (lf 1646665) (lf 16175177933) (lf 112162668904506)) (node (lf 6778429477) (lf 53331750363153) (lf 1693418338862825528) (lf 122606552858660))) (node (node (node (lf 10134610055) (lf 1153022669609173012) (lf 10134610055) (lf 10134610055)) (lf 12953460881) (lf 2056413) (lf 3227955)) (node (lf 10035389073414974177288) (lf 34638576115755) (lf 15638241477) (lf 3383707)) (node (lf 101715631349909) (lf 1663051) (lf 1974385) (lf 2080894)) (node (lf 3825524745) (lf 132505178579089) (lf 14093884496544902398014) (lf 1071979318672736304))) (node (node (node (lf 900803497552822404) (lf 140749300826160) (lf 900803497552822404) (lf 900803497552822404)) (lf 133052988022930) (lf 761933) (lf 3408201)) (node (lf 3422724115) (lf 1432213955031851066) (lf 16040911015) (lf 102264782405656)) (node (lf 10671579275) (lf 8707800064226900869260) (lf 141303419117745) (lf 8855446073854818779212)) (node (lf 1342130966965346314) (lf 9003002018649834406084) (lf 1157564758318907584) (lf 7674512142180183867400)))) (node (node (node (node (lf 1106053) (lf 828737102388068360) (lf 1106053) (lf 1106053)) (lf 129754184630436) (lf 1826967) (lf 3473689)) (node (node (lf 13758472325) (lf 1153029268558086192) (lf 13758472325) (lf 13758472325)) (lf 101716973625493) (lf 141302345375905) (lf 3539297)) (node (lf 117110136316053) (lf 125907840344261) (lf 16846282987) (lf 123155906297886)) (node (lf 123705863954577) (lf 53331750412361) (lf 134706416615636) (lf 1004393986301149204))) (node (node (node (lf 13221568645) (lf 1044923083876270092) (lf 13221568645) (lf 13221568645)) (lf 1071953479747289230) (lf 14564368585) (lf 3260711)) (node (lf 10671480967) (lf 466969) (lf 1990887) (lf 3277173)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 69826572574799) (lf 1523770)) (node (lf 15369281669) (lf 123709085573325) (lf 2056315) (lf 122606687076390))) (node (node (node (lf 1122313) (lf 882795697656070180) (lf 1122313) (lf 1122313)) (lf 16174817457) (lf 1826971) (lf 3277117)) (node (lf 79724190736521) (lf 137451504287914) (lf 15906676901) (lf 3506559)) (node (lf 119307817394313) (lf 15772262603) (lf 13577312605488242360368) (lf 123157785346106)) (node (lf 3288637449) (lf 132506252353681) (lf 141304358953199) (lf 1044957721445335096))) (node (node (node (lf 9597722763) (lf 140749837697080) (lf 9597722763) (lf 9597722763)) (lf 31339638579237) (lf 123160135106764) (lf 3359055)) (node (lf 12013723795) (lf 4362543153) (lf 7584161865) (lf 8855446045267516456984)) (node (lf 172045) (lf 61028331806735) (lf 9445818463007429755056) (lf 122606285029384)) (node (lf 1925291) (lf 9003002017000365523092) (lf 3252619) (lf 1044923083607834632)))) (node (node (node (node (lf 1204359) (lf 936823494652968968) (lf 1204359) (lf 1204359)) (lf 129754184581260) (lf 9076798002143725928598) (lf 3408159)) (node (node (lf 43432789811215) (lf 1153049061915164752) (lf 43432789811215) (lf 43432789811215)) (lf 828761849185206420) (lf 9445746397716005126304) (lf 3178861)) (node (lf 954862087250813074) (lf 1026932878649892996) (lf 1941613) (lf 131953475846196)) (node (lf 123708011454617) (lf 62127843434513) (lf 134705476960436) (lf 122606687879206))) (node (node (node (lf 11074183301) (lf 1153022669206519822) (lf 11074183301) (lf 11074183301)) (lf 4362477585) (lf 14564270233) (lf 3244331)) (node (lf 1187857) (lf 12416614552) (lf 7852597349) (lf 3424633)) (node (lf 10330573011789929414664) (lf 114912455598217) (lf 140203907735783) (lf 1638472)) (node (lf 15436406918) (lf 132505178595529) (lf 17114816755) (lf 1004400584847409194))) (node (node (node (lf 4899086345) (lf 1098969579281874982) (lf 4899086345) (lf 4899086345)) (lf 1378164162030895155) (lf 1663131) (lf 3375425)) (node (lf 97317584773261) (lf 532539) (lf 1892455) (lf 98965710602256)) (node (lf 7969822190145161576596) (lf 1679437) (lf 141303419363561) (lf 8265060189303468556360)) (node (lf 7046733833) (lf 1745107) (lf 1148555360443678942) (lf 17181696062))) (node (node (node (lf 10403045515) (lf 1044949473497514064) (lf 10403045515) (lf 10403045515)) (lf 64324987412517) (lf 778271) (lf 3539279)) (node (lf 1677893637) (lf 141300197630113) (lf 1080992019110461640) (lf 98966650126366)) (node (lf 10551960982613777399830) (lf 131405666967695) (lf 16846332147) (lf 1004403881100640264)) (node (lf 15772115115) (lf 679959) (lf 3514795) (lf 6493992579054663139336)))) (node (node (node (node (lf 872488965) (lf 8781587002582412951560) (lf 872488965) (lf 872488965)) (lf 11879637135) (lf 5973385241) (lf 3522847)) (node (lf 87420906365063) (lf 1098979476296204436) (lf 876647) (lf 3162479)) (node (lf 2080579607) (lf 13893181639) (lf 1639371844329701452) (lf 102266661453876)) (node (lf 1008911880453079192) (lf 62128917192781) (lf 17114783975) (lf 17181696160))) (node (node (node (lf 1006706695) (lf 801728704534691860) (lf 1006706695) (lf 1006706695)) (lf 1369155863667154960) (lf 1007643) (lf 3211569)) (node (lf 44531361898505) (lf 4228341811) (lf 7852564517) (lf 3187075)) (node (lf 88520954929301) (lf 8560226109437932765320) (lf 17114718443) (lf 1736788)) (node (lf 7046750245) (lf 123709085556937) (lf 16846250171) (lf 1004403883784994864))) (node (node (node (lf 84122371432581) (lf 96767761170480) (lf 84122371432581) (lf 84122371432581)) (lf 133603213615283) (lf 6510321741) (lf 3547567)) (node (lf 7674638256168252850316) (lf 35738356244511) (lf 16040927463) (lf 139647641436176)) (node (lf 253979) (lf 130306155323533) (lf 141303419347153) (lf 8855446071655795523656)) (node (lf 7046897673) (lf 64327135043605) (lf 141303419248833) (lf 6493884492663606050824))) (node (node (node (lf 1140957189) (lf 8560036937906308562980) (lf 1140957189) (lf 1140957189)) (lf 7852171285) (lf 1826975) (lf 3391835)) (node (lf 5704425477) (lf 140750441808032) (lf 131957033566408) (lf 123155906297886)) (node (lf 999887088878043286) (lf 8781650092566125297806) (lf 9224480056519836713138) (lf 1044957718224109576)) (node (lf 11476967565) (lf 103367511432038938879508502) (lf 3457297) (lf 6789149491433807593480))))) (node (node (node (node (node (lf 90119) (lf 7674638242969750470664) (lf 90119) (lf 90119)) (lf 15906250893) (lf 1777815) (lf 3375385)) (node (node (lf 13758472331) (lf 1153022671085568042) (lf 13758472331) (lf 13758472331)) (lf 99517816152213) (lf 1585320401457348688) (lf 3473761)) (node (lf 117110136283283) (lf 11953940565910847266820) (lf 16846266603) (lf 112160789856286)) (node (lf 106113677910169) (lf 53331750412365) (lf 13724904574675183108148) (lf 1004399483322499084))) (node (node (node (lf 9463472261) (lf 738678309214519308) (lf 9463472261) (lf 9463472261)) (lf 16040386703) (lf 5973286937) (lf 3309861)) (node (lf 13892722831) (lf 3825639449) (lf 1925349) (lf 3506545)) (node (lf 10268893319) (lf 99135754527527676485877828) (lf 15906676941) (lf 113262180548666)) (node (lf 1315106070263537668) (lf 62127843385361) (lf 1693418338862694456) (lf 1044957720103157796))) (node (node (node (lf 11208351879) (lf 792723705108496420) (lf 11208351879) (lf 11208351879)) (lf 16174817457) (lf 1810587) (lf 3277107)) (node (lf 10035389090457605750796) (lf 102816351084699) (lf 15638241445) (lf 3408255)) (node (lf 119307817394325) (lf 5302231115) (lf 62129856946225) (lf 109963645616186)) (node (lf 7046897703) (lf 132506252353737) (lf 14093884496544365527102) (lf 1099000916437008432))) (node (node (node (lf 1006739467) (lf 140749435043890) (lf 1006739467) (lf 1006739467)) (lf 1089973376486105234) (lf 15101305045) (lf 3424585)) (node (lf 82814444134824463330082835) (lf 1581121) (lf 16577781927) (lf 1245208)) (node (lf 12550660251) (lf 8707854109071898132620) (lf 9445818464107210014896) (lf 8855446074954330406990)) (node (lf 1342130966965346314) (lf 8117540287063797563540) (lf 141303352131776) (lf 792721504474628104)))) (node (node (node (node (lf 1138821) (lf 7674674271766769500168) (lf 1138821) (lf 1138821)) (lf 1062946280492531852) (lf 2023623) (lf 3490073)) (node (node (lf 918813498284261508) (lf 1153055656837546032) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702591025317) (lf 9445746397716005191888) (lf 3162467)) (node (lf 117110136283269) (lf 117111478853765) (lf 16040943819) (lf 131951999451166)) (node (lf 123708011454623) (lf 62127843434569) (lf 134706416615604) (lf 1004399483859370004))) (node (node (node (lf 10000375941) (lf 6494001588452941152268) (lf 10000375941) (lf 10000375941)) (lf 130853696258190) (lf 14564368537) (lf 3326247)) (node (lf 13892706439) (lf 106115288703129) (lf 1990891) (lf 3252619)) (node (lf 31337759301641) (lf 99135754527527676485861384) (lf 13503584177088541573222) (lf 139650460008506)) (node (lf 125356406513796) (lf 132505178595533) (lf 8523833459) (lf 1044957720237375526))) (node (node (node (lf 40133852209157) (lf 1098968479770247204) (lf 40133852209157) (lf 40133852209157)) (lf 16174686353) (lf 2056403) (lf 3309885)) (node (lf 114908697059469) (lf 137451504287898) (lf 16443547845) (lf 3539327)) (node (lf 119309428007049) (lf 13758980235) (lf 13577312604388730732592) (lf 131953878499386)) (node (lf 7046832165) (lf 8855446076609906933904) (lf 1153061709118619870) (lf 1071979319209607224))) (node (node (node (lf 10403029131) (lf 127554087092286) (lf 10403029131) (lf 10403029131)) (lf 3557187621) (lf 794719) (lf 3440975)) (node (lf 7748434236364146507923) (lf 1441187619047669808) (lf 925801) (lf 123155503644696)) (node (lf 1279072873453092876) (lf 100949364644900102929465414) (lf 1990771) (lf 1004392885984198664)) (node (lf 12550758539) (lf 974937) (lf 3285391) (lf 1098966279136378888)))) (node (node (node (node (lf 1204363) (lf 7674728314962298044424) (lf 1204363) (lf 1204363)) (lf 11879669927) (lf 6510288981) (lf 3440927)) (node (lf 43432789794823) (lf 1098979476296319140) (lf 9445746397715736690848) (lf 3244397)) (node (lf 954862087049461892) (lf 1026937276696404100) (lf 1639371844329750628) (lf 1474612)) (node (lf 123708011454609) (lf 53331750395977) (lf 2023543) (lf 122607358967856))) (node (node (node (lf 13221666949) (lf 738678309751390228) (lf 13221666949) (lf 13221666949)) (lf 7583834161) (lf 1007699) (lf 3260715)) (node (lf 9346855575561) (lf 12886417560) (lf 7852630117) (lf 3449251)) (node (lf 10330573028832560988180) (lf 128107668906181) (lf 16175194343) (lf 1671244)) (node (lf 3288653861) (lf 114912858284177) (lf 17114816747) (lf 1004403883382341674))) (node (node (node (lf 4899151881) (lf 140748629737510) (lf 4899151881) (lf 4899151881)) (lf 11289920815357093109778) (lf 2056347) (lf 3408193)) (node (lf 114909770817677) (lf 483381) (lf 7449944167) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 59928551661581) (lf 132507192074417) (lf 8855355999663247949896)) (node (lf 3825606665) (lf 1990867) (lf 141304358904033) (lf 1071984269629177960))) (node (node (node (lf 13624270987) (lf 1099005863165591656) (lf 13624270987) (lf 13624270987)) (lf 3825639461) (lf 1843423) (lf 3391829)) (node (lf 3556974613) (lf 106115221553312) (lf 131957033582820) (lf 102265185058846)) (node (lf 10551960982613777399822) (lf 131405532717199) (lf 16443662515) (lf 122604673810440)) (node (lf 11879669925) (lf 974919) (lf 3244301) (lf 7674584199774221926408)))) (node (node (node (node (lf 2483134469) (lf 9002947931467330224136) (lf 2483134469) (lf 2483134469)) (lf 16040468647) (lf 6510288969) (lf 3178789)) (node (lf 9731956871) (lf 1515577) (lf 942183) (lf 3285391)) (node (lf 2080563219) (lf 15503794375) (lf 16175177963) (lf 109963242962996)) (node (lf 1008911880453079184) (lf 53331750395921) (lf 139654554599654) (lf 1004393987374891044))) (node (node (node (lf 2617368583) (lf 1044923084413141012) (lf 2617368583) (lf 2617368583)) (lf 1581233) (lf 104576584825608356753915930) (lf 3244337)) (node (lf 26939175837705) (lf 4228341803) (lf 6778560549) (lf 3219847)) (node (lf 88520954929289) (lf 8560262138234951729288) (lf 17114718439) (lf 139652204838996)) (node (lf 3825606695) (lf 114912724066449) (lf 1144052310303654074) (lf 122607358165040))) (node (node (node (lf 110511187370117) (lf 936845490254381104) (lf 110511187370117) (lf 110511187370117)) (lf 133602810945683) (lf 794717) (lf 3178821)) (node (lf 7674638256168252850312) (lf 69823350956091) (lf 16577798375) (lf 86871619387416)) (node (lf 483355) (lf 121509793800333) (lf 141303419347121) (lf 139651399532616)) (node (lf 163831125205002) (lf 102762089264516544363790356) (lf 141304291786976) (lf 7674476113383164837896))) (node (node (node (lf 5167521805) (lf 8560081973902582349860) (lf 5167521805) (lf 5167521805)) (lf 64324987297813) (lf 1843297) (lf 3318163)) (node (lf 5704687637) (lf 1153027619828400288) (lf 7449976939) (lf 1294366)) (node (lf 999887088878043278) (lf 8781650092566125265038) (lf 2007157) (lf 140752454746120)) (node (lf 15906201765) (lf 1777875) (lf 3522833) (lf 7674593206973476683784))))))
set_option maxRecDepth 524288 in
private def p14994 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fdc00d80250046007c40b87e50fbe0f8c133471b89fe145a355c6230d5e192c15d881505d60b6a354c6230d5e192c16d468f885a1052330c4c109ed190602581b48bdb09ac00487f7117e09bc13d880b103e15dc44c45e982d605a400c454b8a06207228ec169059d0d962bb881e851b1564410427387b60f7440b826786c20c62004c009006217b2102c8d50fbd00264108205051a1f94004880f04e6207c13384cd035e07fc140880310160b0c2b880e504ae239c13ec6450d5e18d2102c28d0fca00244078273103e099c1028807103612dc1b288190a96198414081ab101615c4072868f0c8217a434a86a90a3a161c1aa827c8d1f099c467436586ca09cc40f881b096e00244078205098e06bc27b828109aa1374405881d113a15c427f851709461a5435e868e86cb09cc40f881b096e0a343f28009101e099c2a283651032131c2aa81af103a0a0427f880b0a2e15c407288d10d290d96139881f0fca00244078267040a201c3308281101615c40728815057a0bac12b82db06ca1902330c4eb04ce134c330428d8012203c133828d09a606bc26388190cc30cf4279871e857323ac15c45ef82da1f7a27ac4e309ed09f61ed83dd0632205a004c27d099a00243ef84f50bde23640d745ef801217b646b87de89eb202c13e8205100e0bb413381ff0e36200a13ec4f509a600e4102880705da09cc40f881b04fa12dc00487df04ce17bc1aa831907b62354143880b0ae2161c35585ed0c9623022f7c4f509a600243ef85ef11b2202a2f7c205100e0bb413e82670cc21a642f788cc8cc309cc40f881b096e0814452880689eb08144038273103e206c13e84b700121f7c40b802106ae1984182832511a617bc34c851d0a8a152c44e84f51031234e00487df040a201c176827d04ce05b43f28035035e0a1c40588cd8c9a230646682da8cc309cc40f881b096e081440386610bda1a5c452c8c10a390026102880705da099c01881fd100609f40d780090fca0a1c405871b8586239c301c8e305b50d9635e8648801300c41048273103e206c13e84b703fa200c280800907b60f7440b831906aa146c34a85e90c62197c4734009840a201c1048273103e206c13e84b703fa200c280826703b206fc40c87ff06ca145c34a86970bd217b4318860303c6000c00482ad02010d96271854509ed0c261aa808e84fb081440384c703b22062139c27303fe07f43ef830904fa07a43ef881b04ce134c40b836506ae1c6a184c4d1057622940d7801111a60c22452c28906132334405427390061344133820504e60844184803111ce06bc31a8293051217b43f2880b0c8a2392184c80309a208141618211101600c414481ae84e708243ef827304fb0a4c46a427384121f7c26888d7035d099e13582730576099c0d7801104fa207c18488d303fe202c161880284fb09ac13381af006a09f2133c273099a099c401865f857e205213ec27d0fc9099e1848267103d09ce1358273099a06bc01a87e504fa09c440f88e9101509ce13584d3102e206c184881f096e09cc1338803114a06bc00d8031006a1f7c3f2806906ae197c46481e4914b0c2440f82671006206c25b8205100e131c40c854b114a1a542f4863111cd134e01c84d3035d09ce184881f10361404401826784d609cc13e880b0fca00d407581af095207a41334309903609ac10284d1035e004400d8031007200d43ef88170fca23b41848501100609c440581e911a523b640d8807118315142a5889d1032137427b4309903612e41ab84d10a321a5c2f6866106120f6c13888c1101517ce25185f30d2523ae0a287ea8a1314040f045078a52141c284845891d315dc2c748e791ce07843ef85010412206a473c06903bd2396072825291c7232432448e18072134c18a48df8072134c18b48c98d7a18c21b5c62b0d7e190a1b2c36b08860d92102c2030fbe235c464881709a606bc102881b04061f7c0fb880300d223541358501050e0a4c405881f058615c40f288dd8c6a236e2f6864504a9232610187df03ee200c03482051036140425c83571192236440582c303ca18c42f486950a35236614388d49193080c3ef8021040a206c1ab84b903ee200c46b80690a0206bc25484d1103e146c34a86970bd217b4318866103ca0c2415d82c307ba202c46487e491af00d446ac16d0fc9234e2bb826691a317a432088cf84ae233615e8814919712ec01181a6919303ac133465f8cbe03fc18448c788ce10ac24848c58bf2230e362861289eb137427a48c18aee0a242c948bf8fee09e43f248bd80f2116245dc5990b521fe617786b50d6e19622dec6a50cd113f623b84310792124227dc4fd094a13ea287c1c3036e1fe219bc477075a0d2c1bd4331866e0cc420a44038b7a16ec258434382ca006219ec34308060cf2286c50f0a1a116245cc43502ad22de21a8158916b1a0c459c6c10ced22c622f816f090622be30886c10d050d461a883808ce711ec20a85cb08b117d62fa8672915b07a416848ab88ee0ecc454c31d06fd229e2dc85d08d9b1fec40281c71011186e09c82cd8c261b14303415b8b8a186c34586cc82a3056c203815085970b3422b82ca914b140428b48a38252058c0c148a182ce05f244fc46f082e116c242489d903a206c2a3880680e701bc039845891370afc0f0489981d6099244bc02f011d) (ReplayFast.packedGroup 6 0x207c14880d48037012c405856f0ae2207c148858e80070004403801b0bda069411c803f0ffe00243fb86470d3e1a6431b80b90932069c001801f0cbe1f7c40182250402207427f881a817300fc3ff801b016a001c000880700121fdc0f0880304461f8c05c87df005e01c4047820106aa206c25d8518836317b40d2803f0ffe138c00487f71196206c14684f6834b17b440a8001100e0bac00386a881c71aec039c68b0c1d006e0008807102a0bac00d403f8002201c00481b70fed006e0038001100e00243fb801b0fc606dc3ff822704462074401850303c218cc35f863d047a073c2a2803e8037000440380090fee006c0db87fe8037208403986af0bda006a06ac4cf07c61652039c0070002201c00487f70c6a18fc460823d1006073c2a28225007f206427a889c8037001c00088070096202c00487f70c4619140e7881909c6006c025880b00121fdc26184f70ab2206c25d82768047000406a401b903e12f42b8803e800f205402582bd1015000640a804b10160af4025880b0002207c2b880090fee12f413a80231006001c3ff821d00361f8c03581e70c6a1abc3118645007f09cc12b40078046200c025880b0002207c2b880090fee09d412a86470d3e18b431b803f0fc6088440e850309b6001a01fc06b007e01cc0f340238096202c000881f0ae200243fb82750432085c10d87e30ffe207401f84db04aa0dac0d8400180121fdc01180010976206c0fd802300022054025880b00121fdc40182c501c618d435781a481c72054025880b058a038a0d2c49b0c8a069412a4023902a012c405849d00361ffc011881d0436088440187e3058a00fc0d8862b0d7e18cc07140238096202c40a82bd00121fdc00d87ff093a012c4058503100608643f1803f036218ac35f8643094209bc12a401b842e087c2a588028003000426a801b103a087c3ff84d91032130c2ab84f68037127c40a804b101600243fb84db0ffe085c10e88030fc60b1403581e70c6a1abc322825904aa081c072826b04da1f9415c880e80032054025880b0036206c00086930ca618bc31c80231006086410b87e306121ffa000c8150096202c00086bf0c42190c15e804b101600243fb826f04ef094c139c005034d008e16285088003208431580231032158c26184f709c61ffc0d8800104e5008e00487f704ee203c13980250046128c40b87e50ade133c14883e30b2509de00481d30fed006e00d82738096202c00487f704de205415e81a70c3e1af4314863103c209cc40187ff04320c243f140078362001c0f340d5900e00240e587f68097012c40780090fee03540e5880684e7085c071880284c715e445281b4840f1fac17a882083f3157c2f340d58096203c0fc80d510050816267858e83f3012c407820503f21ffa102c04b101e00243fb8277043a1f8c40a806b05d20afc30181de83f300240dc87f683cb1a7c326410188ce0fa206ac0090fee085c0dc87fe80e712740d8404b80121fdc02587df003e035418b881f097a098c0d386250d3e1ab40b6827b0fca0f6c14188990ade161a025c101103600243fb80d5062e207c25e80730576012c0fc880304c60814080881b009607e4401850101aa098c00487f700e60aec001802303ca1f9431882830d7a192416d82e7056108162808205034d040600487f701aa0c5c40f84bd00e60aec025820704e60b1c401881504c604040d3861f0d7a18c4071c89b01c6077a080c0090fee007c0804317850a09fe2bb8264840f035403982bb009600243fb857b05920994401826b05060a143f2881f004612f40d3861f0d7a18c410387df04fe077a183c67f0cc509fe0348067100608643f1427b82da1f943f58283028a0452139c073009607ec168426380121fdc135827b06ca0992102c61f0d7a18c40f040d581d61f9402580d5040a206a12fc4c90b1d08160b68101840e1f7a06ac0eb001222fc3f28011002e012c3fb84bb1196188c357869702da1fac3ef80d503f2023c401835504bd038e035881d04421f8a039c04b040a012c00487f700e6098c2bb881f04c203ac3f2827f097a008c0d386250d3e181407182b302da04b43ef827302010816178882080e70a1440f82830fca012c0398205060e09a2184c03f03610c1e00487f7097a09ac01181a70c461abc34b801700221fac06a81f9011e200c103830684e7004400b80090fee12f401181a70c461abc34b83dd102e07e440182730996206c3f5850101aa0c2428d427387ba205c1ed801100121fdc25e831904e60c1e1aa881b04bf140428d420585060812039c04b04d60a0c3f28285103e00243fb84bd0046069c31186af0d2e189434f86ad060e208417882b704be15ec2b784a90ef21dec2c383db07ba205c2f78033062e0c6421a835f068201cc198c32100310c1e25684a909ee00243fb84bd0a8a155c2ad881d0e36206a025c0090fee1de43bd8807036e073c3ff881909c606d400a804900960984134826b05060a1425485790fca207c01184bd034e189c27c867f064a0cc4331881707ba0c1a025c80700121fdc0db87ff039e206427181b50092012c00a87790ef62334132826b05060a143f2881f004612f435581a6919b12a42bc825d082a0ad421a84f889eb130427a48c180d6077a452c01504d1226e281889a8cbf197c0ef471f81d6045a00dc4c90012)) (q (ReplayFast.packedGroup 6 0xc04197867f06511a762cc869c8d3f005408846078afe181a34ec52d0b851a5e21e85c483e707cc168450f8856143a349c5990b851a460b381828d17005c0884689895a163233fc3f90b4204e2286c5990b890dde286837706a519f618e837a86c70d3c1b1467b89da152a33cc11d02ba05ca33bc53b06f919c622f848502ba1a044618172840f081c242466988b6161433441b188c20c0c0d883de8beb17d4353466d825200622cac4cf062916462ca84a90b2119ae21d83708cd3120c45a83d08ccf04a4077466587da238414e44a38be2128a331c6650b45197e32d865f0cc60c042bf83ec8ccb0fdc193466389da16aa32fc6330cb613b419383f70b5119761a3836e8bef00dc18a40818bee0202313c52d06dd17de00585f6805b00a401683e68493092442f450f88ce123a176c46f05d9127623788b089131064313447588de1272238c1c10a1d05de23a817687c311bc244437188e20dc21e8c3d107c1121e23784868b8b11cc2e2417388ea05ca0bcc47502f1171e23985c68b8711cc2e1436f88e20dba1b9c47106e5002e357800a8bfb1a942fe43fd8d6e0ff232dc6b70d6917ae36085ea8cb31b04335443f8d8a10fa073c6c501cd180635e869c89471a44251443f8cf610fa2f5c67d087d0ff633c83fc81cf1804073400b8bd6002a2c3c5b302c2161a240c46f090105d623a81748ca7108c241c46f090503b6142857701da099213ac42d08d609d2312c12502f9172623985c885eb11dc17a44e7876a189200fc47d003d12560cb849484c7139c131464d88f6229a1a8c47906a115f61eb857c81df0f64077449388ee124a248c4770921123e23b848e87db0f541f643e787aa0f9a1f5c3d507d51926037889686f711e41bd449788ee125a1bec47906f90de623c837886ff11e41bf438188f20e022eac47b0ba9174623d85d0801300243fb418188fa06020bec47d02f905fe23e817e8b9f11ec2e745d388f6174a307c4310c1d0a362cd828c8c8f11f445146458246054a313c39b0c4d190e0558018830711f40c14641895a13da195c4f30655183e23b8469077a1242305c2390a990f6e23b83da87cb11ec2dc85ce836306c419341fb88de07ec34486850d161adc35d860b0c450dae237836a86570f5402b8429055a19041fd83f70272183430786a50d1619a435d832b0b560c042bf83e4813b1a941fb86690659026604c809d0031188e21482ad00ae13cc311448588de1212320c3d508520ab427986410b520fe435c86bb0d4a1a2c334860f065604cc18080f107cd190621482ad00ae13cc071c13901c616a231fc475023a05d231ec38d0bf118de1d1854c8c2713bc30946338d6e199a311c6230271189629d86248c631b1423986c30b8918be23d85390ba118b602585a88c57117c314c5b302be0b8c0b2c16507e20fbc0ad462789e60154181832e8c4b11f405888a887bf0f441ef41a588c603e40d2403f88ea00fa309c47505de195432c86c50d6e184c35a81750c470fec2d446218cce1adc2fd45f986360cb22c9c13b0bf1157e1708599055211d408e84290b26157a2f8c00b0cfe17c21afc45f02ba11d41af461f823a04da30ec0610796037a308c3cb0ad5182602881388c0f0f4407883e08bdf16a429685ef0d7117fe32e85fe82771b14336413382760fc4099402588ee0624012460587a2106c07f858508c60f8213ac3d504e9180e03f838b018d006e1ea801a8bdf15342f6c6a50d45179e0b3847d11420d940c1449f883a127a0eec88303ba1b322c9c6c50caa1ac430382ef0b52076c09c43e987aa0fa22c3c2e302b711cc0ad45798a12169a2b7c24705f1158e1a584588abf184c3618175087a17122abc46301f204740d2454b87c6168a0adc15b02e914d621781548a63111422382ce807f05d401f82ee8a33018445b449588ee177424a450991661aca274c05d00b2006226dc53d09b1079e1e8845b113e16140f344d98b36167425844bf88ee0f1c218848e897b197432d44bb8d9612ce35286708943014c09c449f81f204da24ec42108be121224ac3cd0929126e29c85e687d304341f44499884a13b42d44481883e0e8c24043e387ee0cb21edc4690782123a1b5c45f03f50d9605181a082030f54080435f83f6047434681750613197430e42f588d20f0c24842ed88be108c0fd81370d0a0b3635b860a858f11f445042c588fa009215cc47b02fa115c2e74217842e184a158c5b70b6a12c2146c3d70b6a15f213dc47b0b72175213bc3d507d109d618583e484e721a4176885c84db0f541f2425981d6098212bc0b90c1109561668136844311ec29c85d2843f14ac2a6421b8a7a14fc25842198a6214d4258416588e6059210bc6c50d01059624286810d8a184c3618164834b10741e881a4840f1a04100c6c50d8507ee211848483cf22d41f041b18cee1b0433241a788c60f4420b83e1116a227a0d2c3e1026e19dc360860882cb05d41fd85c481ab025406440b98d821842025c6890d161aea01fc6130d8a1952012c1251141008e23b88c6803f05940be401b88d60c2c1f34007855610a409c400589d2139c20a400389d21902000c001100e00243fb8003039e2062001c5ed00121fdc0d28003096613140d38025102d000e2f681a50046203c00381b10fca000c025880b00121fdc00d8257000a069c25f84bd102e) (q (ReplayFast.packedGroup 6 0x11f420081b50962010c2c481570632022c0cd84b6844b11ec23b8225002606d427185df0fa207643ec42258366006427b80430ef907ae0f280d105121034226829301de06ac0d4814b08f611dc0f681eb044a06cc00c82f90962162417185de83fb06ac068829303ca100422083e703fa010c34481b483fb06ac0f2840108121df427184f709f20cec2b087d103ae1dfa0f2c0d1052606ac3c6827d03ca1e540fe8825045a137427b855509a909f60b6878083cb07940df81c10ee907963d581d70ee103460d5814b04d6112c20580d10e0215f4225844d115a0b9c224847b08ee0be42ef81e5096207b413e40d184d6052c0d481ab01a113563e881bf0f6112de3cc872303ae010c3b640d18896113445682e708f611dc17c82f70bbe079406882dd0f7e1f2c39981bf0aaa1eb4171c449081211042008043008e1df4117856109f207f419d8367063107962a284d50a6e079417182dd85ba1cb2171c7cb0e6606fc27187ac85bb11ec23e82dd0e89079623e87bf0f8e1f0c3e284b709fe145c34a86990c02079429782db05bb0b8c37f40d1836a03443ca87bd0f52071c3e040d188f21124204847d088210042aa856109f208ac11881eb03fa02cc1b380d10ff50a3e225844904fb14cc289414b829611dc23d88ce82970b743df827d05ba112c2058797119a052c46a877709c607340da87a5008e06ac140828f09ee15f425881ed0a6608ba3cbc27d05ba1eb40e087770296233213ec2dd04fa1efc3e581bf03ae235a13ec7330f7d094e13e82528f2b1e543d581c30f991e560df81d90f5d1cce3e581d90fa51c8e3ca8796836706cc00c46f989c606d216ec44d089622b416e847b08fa1be439982e30e4506e63cf87bd0f4206e43d4479f91b21e7c0e587aa91b306fc0db87a291af1eb43bb88d389c61f5e02181b48bf318cc2fc478d8f2206fc3c647cf8fae07643e748cf8bc61e72071c11d01c51e563ca81bf0f311df646988cf0ef923563bb81db0fa5234e0ed81d70f99234646887a90ee606ec3d048d191a206dc0e0876e91a31dc40e6879e919f07640ed8774919b11dc23e819c8f031e240df87808e0311042008287051209da16ec47d05ba0b8416f86f685bb11ec23e872f05ba1c02465c47708fa09040cf45e588f611dc2f2482588f211f403680cd0405154626e847908f614142a885429047148425847a782ba117c0b74783889a112c456445b882e116a101c041016507de0fb87b304061e0a0fbc1f703fa1e1a0e9c1d30f9a1ef40e787a2892710cc24941d38f4e1f040e987a08f4f072c0ec87a68a8f202441285471045207619a88e085eb10cc0c982f48ec7062c40e4757848a064417b4397872e1d5c1c687628ea70e743a9475587120e3c3aa475387220e8c3a94397870e0e5c3ad487b8a0a14a23fdc319067501d6074807500311fd621284ed0cc51fce217805d0216054a0dec1bd039e070c0ed87f2837b1fd40ea81bd0ff51fd643d87f4918f00a403248bf81d609a2089c00d002a044a45bc5510cc122d60a18062916317fc34648af830e05f2065c07f0195201e40385a890f7072443d462d884213bc31684849153119c215849289bf137c2cf48a788421212452c5d10ba6167415848a3806601b4047443980e2023a01cc03500720f9a1b7c43906dd133e2158467114615dc44c858f099e0f9a451c27704da03ac01b81109143111422382d0913b07a4106401b885a006a44dc02f00660f9a04cc12901311a8e16886a30595026604c8343825206040bf812b0685212626c85d28137026c04f8018907b0ac426dc5cf09b617421bdc18b103509e60b3817e84e3101c208833e81430c8c050837a84df0044132416382c609c41374163907a09e4424412982c604a40be489787960382333c1630ccd2236013808e90bb0d1c1b9484183d20b2a410c4530ba1207e2bd82648cdb04ac336462787320d1c18d8626903b028c0bf42b98bb60ae240dc0a303010ae640d8493080a101c15c481b888e111433f85ce90330b5c396449788620f2424b481786a61162137c26f106d20562cc874484ab047412a863e901f00dc18c44e189c2137c20a43d18836161423083d090170c0c1ef473f8b321cfa403c04b09051ba62cc86e8826f10a432d82cd0b520fec09b480383d2082a3ffc3a9090d161e2cc811d0b0d1fde45a86048fd70ab408cc0510265045608c801102291f961cf807f09391f8e07c82ec8fbf03dc15382ec8ad708942ea43b9877214ec2b54609855a18222c6c4d10b191dee2ec864d8a7219323bcc0550191116e22d84828e37104c0c146cd8b720b3a365c2ad09de16aa362c09502e51ade44683dd108112ce27684250b3211cc1a3831b0a5a0dbc33784b30d6e1b2c21b85c28d8705740ba46b78cb618cc1fe85a9065a046c14f86b68d571aac0b946c1864602bc19b43598c06151c1ac46bf895a163a35ec8af090915d62ba858e8d6f01340ac4379863a0de235ac12702a5198e32d86330cc51abe202841302a50c4e01983128cef060c2a5c0a9015a00621d7c3af069619da10fc05509e6152a10bc217090502ee04880bb043e0e02356c4b30d0d1aae1fc83708d530e1c32e46a78a561752352c3010afe09b22bcc40f07010f462bc83d0862b00cc18a46a38af6226225dc36f0976170a33fc41302f90ca6213857f07da) (ReplayFast.packedGroup 6 0x111c39e81e902ba106c169825b062621640ad811b02aa056414384e90106082a189c447088a07a4169828301de111c22281e905a60a0410580830d3210320f0c2d50e5903be0b480ee82b716640ba815b0c2e0c242d885af0cb61b3c0f085a70b52172431c84b509ae17ca0fcc10105c2170417385e310e1040616a82a903f21d1439686b50d7e19f42dc81e905a210cc3348491092621042eb874309de040442d886b048213ec19c860f02a215c4143864904250406219866909220e0c2dc81e905a2124c42085d70e860a0c140828502021cf41ae82410db20c4c30782bf05c61cdc39c85e9012a017c1e986af0c950c4e27d8877107e05b41ee882d10e60d6c189435d90c2082c106835d0ae11afe33e82330866175c175887110d2210433481e905021244105884b041a0d742b881cf10dd1ad639686b50bae0b9c33487430dce0adc42d84ef048221ac36c84fb00a210c43f4833909211ad611982e7056e079224dc3c3004507e63a0874505aa0aa439685b909360b9c204859708ea1a1432d86830172108433e82e70b521ad407887a700f607a44208283050e21b40f281f904251ad620286af09e61cd4171805f0bd203bc359c1f30031126e16a82a908420b9c23a86850cb61b9c396811d0fc60bb42dc873d01e2126c20285970b4e15fc334827680b3016420680dc826f03c409b46b188d20f0424846a59136023a01dc30f005a226c01c803a8b9f173c248469989d21ad234bc08b01c10eb61d684908a270f24011434d869a07d4289420587ce081413b469590ca1fc40e688508d1f07a4107432789da109432d832707ee1262344c413081119f616c87168cd307a445042a185420aac370466585c2166401f83f10cc918063348720849f093c3004319863a0edc18c46698b0a1da2071c5990402110407185c88c9b193422c43b388620ecc24746658ff2169a326c5b909aa0b44288c51106a5192e295827a8c8b0ecc1bc45d78bae193231fc42b020118ee0d5820c88c302cc11441b188c213b440581b111660fdc35984988b5710ac44d8320864f196c31985ab0d4a0c9a2f7c2ab0852166417085ee86ff0c741bf460d8bae0882071c0910a5622aa04ec0e3013a18321f9c3f30bd502861dd80a08c6322a401185cf879a178224dc5cf09361752304c0310a3d001600281b489571294255460180c2225a2fac035035d17be2d386b11186080434b863e8bcb014407145a589c219822c7c8e103a50c8621581010b2a072a0f5c32103d515f6075828304c90b3e07582ce8ae3130425580d08ac313340d7450b8a1614a22acc4c30d7e13da255c4ab0a51155625384af0b1d097e299825e80c701040314551823a1b12200c40108b115262bb84dc8a8b132426583ec8a6712a425785288a5f08fc17b451f89a206ba191c3230701145e0f4822e8a0707a4115437f81560dfc05780188a031cd402986d883ef07dc11044f98a3e12c21dac24705ed0d461da835089eb08f40de44dd89a2163a26ac47b0b7222f416844b784ee10b43324471805a054a226c869091a2242224c2e1007e0fc445d403f8b320b84177803f0caa10f43184441918608040bb843d0a19038e21480e2881b020c0448018881710bc082864481df096c09180ee86330d0419d84c5063110261f2849b04f50f4e42e85f50a990e5e2cc85ee86ef16941f785aa86a314ec1bc40ab81560d42171c12700b6054a16fc0a7076e19f216ec5990b6614b425d42c38b36099215fc4310766124215cc0a70a820dfa158c4290c110a3e21486ca84fb108433441b1883206c2139c753072d099e1c8875484a700a445a40e787a6039a11ec4dd116d08b609288ae83fb04940fe41cb8856072a112c18f057108662d982df0a19082612e828c83ff176417c41fd830e0b1a0fbc59d0b360ac410c85d083d70f54347407788b201dc1bb41e584e60ba4175885a83a710ac233826c837b06f40e9847110fa073440041e3847e0be20efc3fb02e9074e0de880910fe06ec44141d183d2083414482ca8397119c1f341b983d206ac10541658066132c133414b8a6e14cc25840e5898613e2034c06901ca1e72034c069047e090c2f240e580d208fc4654069829601a407282f30896113445682dd0f350396225844d115a0b743ea408789ca06d2034c06903a606e427187d7010d03462ac8660810f021c06887a103a21dca068c1d703961dba043c7bd0f4607343ba406982960b9c0d4808703fe082406880e50f6e1e2403481650f2a1df43e68043036a13943e785030a92078c464863b047a02d40318799028605b43c840e581a2021c10481ff0296076407281de82cb059417c41df85f205943c5816d0f2505962a8855909ea08aa072c0d1010e07fc225844d029622b414382ad01ca0be417b8165057e0af43da41658dca1d5c0a186d70efa08e42ac872a81cb112c226814b115a0b9c135847b08ee11f43dc87c905861cbc37b872908be05740b282db0b5e236c32540d1810e08240ff826b0f661e1c03480d1050e0a4c3dd87c70ae20b0c46e81de81a3021c104878702da1e3a043c26b01a20a2414980870f861eec3c780e502da07da072c0e50a020b0c12981e0810f0344144840d089a0a4c07781ab035207940fe81eb04220894147822d09c606cc272877d0ad2021c40e422d852606ac0d48477081a)))) (q (q (ReplayFast.packedGroup 6 0x966143825886a7059c2dc82d0867f057404a81b086670d1c1ac8370863f13042944183816217542298457070210440c1431989de182a05bc0b702690c3e078863e80df01bc047430b89de0ab42f241f38bd207ca162c18505890b8e23483ac833f067c0414219855212d203bc0770ba9081e210820704310a2e38d85d484e3119c016832082fb05f41b28182849f15141f6827706c210b418a41e7800606d40248414837b156c33041b782da20ec41b81b7107105b60de816d104d06f60b6882b036e20a20aac457030504161e48431091d040621384a0810b0654249406180c210d4235830b00360efc01d833b020a0cc4042836281d70a2c44c40e981d6210407440eb81d21d5c157830f0322018421a815501d6054c0918265095212b408084d309d103ae0c8830f0eae0abc0aa80e901d6045c0acc03509d10556044871f03cd03a63ab80e9055e1c5a074c1910eae05540f380f1049601841ad830f01d206f40ac82d70e4906f60c880e90379079e030843505c6054c091840c837b125c16b872882b30a7c3a085db0e7a20541e8415580c2064412580e107921d04074c19100c203a40938123081a049408d86ff0496036c048838a81d30644030824b086a054c0748089006a0854030819101d2092c044824f06b6055403084350322054c0748037001a056401a824b0379056600181b509c60cfa0aac4ab0cc103a60308191061e146421a8153055e09c4074811706f6092c2528015036a03c414f815502b20c640de84d3067a0e0c205807b01b6024437f845f07160fec31681e686330f2c2ec856c82b31294157843502a6045c00a81b507b21584291815882ab09c425281910a320abc030843502a60c3c08b8015036a117c074824b01e20a7c21083190c3601ec12780e10706055427781e6863306f4269833d07060f2c0aa84ef0e1609f437940e9832214641578061086a054c13884a9094e1294125835b061e0c6407884c7022e005400b81b506a623440748333063d055630c81550c3209f439f431f81c201ec04c831f0842156218fc099081503a621a815301d20f6420a84df07b211fc236867305f909c60c88519055e018421a8153061e092c1ad880f035e09c418f833f09c6121c46884e0890f0f6408b427183221464157806104960d6c21a8153061e203c08b827100f600540da81af063203c414f848707960cf427582fd0bb204a422f84210c36169440a86188ab3186c2d2448780c2092c27b81bc8817121c37f4271835e0644030824b06b6093c10a850b07ad04060308435082209c408084f6861f0644030851308160c3c03d840d05c603c408685590c2a121c39082d70e9a0644030840b061e103409380890a26092c04d81e90f06187411782fd03d617342ef46198842201a30ac0610322092c205830f01120e0c04d80de8ab301840c8840b061e103409385588b4b1c241c387068ab30dec37f448788be1e9c05c8683090d0c3e0c880610816092c12780db0b4a0abc04d8061086a0c3c3f9810b07d6156413845a580c2064412580db08160544085809a87171084338415991a216940de40c7871622c406341558b321c62025c42109da120402585a280eb05640aa8041005201d2238c42f021611c22fac12506f511ee14985f487e3059c2dc847b0c990cb61f883f90659180e21383f9025f04bc19643e9885e0fa221ec393087917f621482ab0b4d164e2ed88a887bb213c41b83dd1099119609d88c30c4d0e2e22e839f090d0d662c98602849303a40884173868e0e2c04a846500fe05740b982490c2a186432c85fd06b11726008800d04ca12b40da45c781f209522c6c11d0fbd0ec61d882988af3117c242432381e204c419440af815e0c8a259c2350ef10b8e21a82e2817b0e2425940bb817a02ea10fc425043d158e2128662887b0ea41d2875a86e715e42e94249812a09241b94177872605da0efc8c30402171c2e4843d03bd0f5e108856104150ede0f4824104210d2e1ec83d704c9029e2a080a686470d2c19141798bb218ba0bbc13b118602540bc817707f219aa15cc3b705710ec62c6829486fb016c45c40a7814e0ec41a5837c83cf108438a81e70e7511e61ec83d704d10f8623c856286230c441f341ff849a07fa09bc42109da0f841d18685026e197a31bc2ad0c590eae029867a86f315041a583ab06f118c61c9845d09061a04461813b068e189e04a86aa8c0b13bc3a145098b0a181428483768c37117c35e87a68c2f090444e45f38fee227a25dc4e109ed10de2f486b287fb0e64313852d068e0c6c33784bb086e0ff22e7c27707da10b447045af90a206dc42b459581160c521f0c3a307c115c6276863683770f9c2ca827682071fc442881bb10ad03be08180ee893b03c424e455f848207a4114403b886a042c01d44e98482200a25ac23709de11221e9c2b310d90db60d4820a85730c7415c435d8d4e1aa21adc3bf0d2d0ce60418730862716f43434309845e011c0da42d38996132413642498cea0c240b941f98482036a0d8c11d0c3605ca0adc399036104061e5833a81c704743734083855207e408082e10b32020c17784490caa13cc277820108821d0c39a85c9078e038c39c809506da092436c4083846a1b640fc82e70202157c37381e10866170431880830b9e124a041c2bb04660404170867d088a) (q (ReplayFast.packedGroup 6 0x19f442081e90482096c12e83a1045e086c169836480f3119c1ea847700f102060b3846707aa02041f8410f8a4a07a4420824303a20834143863e820f00940b3846708560f5423b85b906661164087834f0cda19dc08384b280ef059c03b44b384b6199a199c4cf0d99060e0c98332821f043c0c1407988b201e4168420f913600e4107448384860c22234c48309b50f8636085e907c10c260f483088833042c0c140db81b61d1214bc3d505a6141a14ac295052d0e8604f809b081a06a4274439b87360154065436983d206a4106432f806a0852181c3a10832015427883030196188419742958c0e0a521b3c3950832015425984f10bf217ea109c46904260da41b383bd11bd131e2d684b982ce22b2229c2790e21100e12081e902ce028c16285e70c8e08a4168822f0256114c27284028953149c41143098612140a19ec4cb0679129e09484b882ab174c2e8841302a9125e429886103921f9a108c20d0c120842246c1a110d911ce16c86d488a7090420681b888630f0c218443985b21bd2213c2d50e05103e16a86ea868315a42468566825f16cc239812e83af09040eb433b867613da186c341067a103c1868109843609ea047c43904190176084805c801b003404742a38bb60bf208cc2a30231031e03f80c68793157410a436f83d211f4348822f0452101c209853703cd0db6229845511590c8622f87fe8637166431b431180f6084a16ec23f0bbe0be2149c4b10a4e18ea057c0af0c8608ba136c08d06d909ae15883fb0c6d07b629081ed042103d62928566801703d400541d7811606e441183b6837f11fc2ef40bd832e144c2158467037e02f410b82dc817b09142338495037e10ac05e889b03a7085410582d30a1502f60cb8513037e0c840e980bd08ce008c1dd83d508ee09ac136855503ad09b60cb8513037e0c8421381d284d7065c01183bb0b26119c25381d30b1613242548513037e0c8405e826a83a718fc14981070856065c01183bb0b26119c24a81bf0a26074c25284a70a8612a4136803707aa11dc2cf81e7013608c2149c42b08ce06fc0cb851303a60b4c25484a704da18fc01b80bd00460eec2c9826b87aa11dc20d86170b7d085e470829283af15d420d40bd832e144c0df83c90e2e065c289842b08ce06fc13584950b26008c1c183bb042e02f412f81d685bb00e4188851f0b9d075e0cb851308ce06fc21583b70c2e0c440eb421788ce0aec0cb849509fa10ac0118593037e0e0c1dd82d7017904be24b834705b902f63a887470e9e1d2c3a48599084a13b41b780bd0636085c3198327025e1baa12fc42b04be0b4c0e943e188d20f82262c0df004e0372115c14b0455130e12d851c84af057408e82570651070626181c303821f82261c7db03b620c2260c7dd105e072441941178b5e219200ac015001a045a25cc54b0685106e20d8249102d126e29f859d04f50546086815088b716d42b985d486fb0b2c40f82d0860b12a40d7405d832201740a84127824e0df2062c0c508b506fe0cb849a804312e40df802083a7074c2fb863e804312e401083048977131c27b44b5907a150a250c58b04ed120e2da85b704362122191c3a3064604da19dc33b09f51176006869e8837003c34542a789ba163a07dc2a701f61614421440185a610042b340858bb60212200c4c5098609b21c9c73907261b621fec3fd0e2d0ffe3a183a90db10ff62dc8818840b10bc102433b898a0cea1d5c3ff08010c46470835904d90c1e32d82cd0c4509c6215827080f301e4288428b884a0eaa10bc47307f9056e20d815a83bb05ac26a41d98846187a0ebc4670b55071e22f8216818f0e7c06341c5824a1fcc04c41bf860e1a6c28d418388d60c420b7c6b7111d03f607e816f03ba07640eb880082df03f43fe888103b6221207ec0fd02de07040e1881082df03f440281c9111503f60df81c7038a2022079c43500be054a04bc4a90c8102062a080b106e6060c2e5828a80cf019c04b808080fb118c03e80fd02dd002e079800a884f0a4417b436f8cde1b241b743ef830e109a149c26d05260f9a1c3c38708ba0fbc1fb84830d5a1972062c68d0bfe031224fc35f023a0ba43f14499855e1d5a1f9c2ad07e5125e2d9869c89270b5c38b448f855e14ba213c5d9084d121e2ee849288f70614092881a881710a4156840a82c305842a84217842e1b0a225c44f0896105220fc41f0c7911b60058650886311a4247441d8a4613e21f9c45f0c5a0fec176438f821a14d213cc18d04f10dbe18d838f0a5a0dbc34942c780a613b41d384990d721aec2de8073058d05f60b3868902f90cce1e6802282e7025411d817307f20cca16ec2dd07e61b1a17fc2ab083903ae2bb80ea84a309440c582fe84af095c24f441d82ba10742e3442782f2088422b867e882302441e8440b80a205840d84101885e09b204ec11d08520aac27683a700a60274080432d83260ce2163c32d020105fe17081de81b70b841af402d8146026444d802d01b501de16385b9082601dc0bf43d98496062c17b43d18a820dce4108372811f004c047432988c603e40b74133865203c409981350b42180a1e5c1250d210f260ca8433055e04341388150877f08fc28b43ad85960b440b4827e86a707a41a943818a8217421b2c1ab0c2d09e6051827886c7091417e435b898e12ea1acc4d108f5) (ReplayFast.packedGroup 6 0x176429c8179044211a4222810880770e9c029865b0c660b3401d404b864604c41f1804a807701c401d412f8a8202c41b9412d82f2111425f40d582c223141ca80d480b3090404d805882271f9c43081d5108d0446051811101120d0a088c0a303f1043e08e84230ce104262028400820f09cc3ae8765070a1d9a03ac75300e9010e0218141029e001207ac14d027e1052076c2c90af609a2022c0450165037e0a488c681b7132c18a40938a520c7c19e408d835e0832041c53902a9018e013806280eb099c3ac83990ec101ae0888249059d00fe03a8180807b10342744039885e043c13b402584720e6a011c389025d002e0c782fc800f0b540038025025a008c005872d08ea1a1432d8025025a008c173817d081210142cb85fd0afe19a401c873d093e1bfa01cc4750d0a0b3401282ab04ee03c40ec86fe80170b9c394817d0071001e396809300460b9c2f1802503d2001c00580db0dfd002e01282ab025a008c17385e7080e046c42086690fc60bb439e80f104ee03b4201848c800f11d434282cd00460b9c2f18025055604b4159803f110e06840ce80a30bce20d408d806b11820bb40038635007a002a01cc2e7033a020a012c2d50e5a00e407a802505c2008c17387450812165c174809308ea1a1432d84210c0a16a201cc025011a00e437f82e10e89009606f80930842041c0ae80250e85041e04984750d1a12f404682a905de08dc38740df81ea090c04980df0072057423a8681118605d41fd86850cb6108401182e70bc60aa42d484eb0e8a13cc0bf87350a56184206fc08d0046037a07ac08d0dfd037e173819e804b08dc012408381061bf2046c6e7011a024c06f845f040e1cb206fc0df058a1b6206fc0230b820b9c2f180df0796024423a86850cb61a0410084210b3212e42d685c30a560ba417585a9018e13ac39b8605048603d206fc4750d0208040ab409380461d02046c1e106a61d1202dc4ef0a1100fe17382a107a500e624d8539090500961548612804700e401282e100460b9c01f832d0e7a0bfc373403f80720094011873d0db2016c154803e80b708d436c403f85c2057401f866508920bbc08f81210b02160c32a86570402077c22080b90a1a135c049807d0b62128a012c0250dfd016602c80de804b016c01281e080b71bfc02d827903c1016e15481e10cfa008c39e80390b820b9c15b84b9089e016c43686e70db203e402888451026044c129405b9082096c23b82e70bc2090c1b781e502f602b42a5848b000a0da42a9810880730784173808d00b60cb401c40a9848202a2046c03900b6041c16c87450bae126c38b86e70556095c2ab807b0afe08241db81d7048213a405484cd10f500e601c86d880b7016c13c86fe80b7016c2dc803909721b4a02dc03908a61b7201cc23503c204cc08387450bae1d0c16c8717093616e4011816701de07a442082d104ba115402d873700720c0c39c87350a82191202dc5b903d20b440b5845508a210cc2eb8743093612a4109808d086e0f8439c809506ce1cd41de805b061a0cc419d4167855218140b880b505ce066437382b703ca095c43581bd097607a418841338e8a07841a986fe820f008c39e4105830a071204ec5d904a102060ca848680bb0abc02e40798512152203bc42f083101c6212813280770e9c1454039871205ca011c02300720b9c01d8339084d00ee038847b007501c601c8467085600ec289807106561cd2038c40f0047008c01c82e706721bfa01dc03b0db1008e01d80391152008c233847707aa0b9c03880770bc20f3436c40719152008c1e080790bc100ee0f082d905ce00e445480710bc202043a1803b0e2d02060f08081020a01c401c80230706119c37387370e8605cc04e8739057e1cd2082c2e7007222a403885e100f21bfa040c2e7007222a403885e100f210ac30782e305521b9c21486ff016a140419f873880e302d401c88a90046119c21586b1078e15742b2867d042e119c2158215041a01c4352407988ce11dc1ea810700ed00e603c80810072060c36c40c3812202541d7874a80f30aa4061803900f2119c1f4857f02ce0412061c03903121bfa03cc0390102060c23982a9020a01e417080810072059c2bf863f028605141218893101a2224061844c82cf08d4332407980f200e2087c577040900e60f086e7055604140b380390dfd041608287448073063433e8081021e090c01c40a9908207a412d83a1045d00e6233842b07aa21040f4825b06de02a42a586a50072082a0b3c42902ba17bc170857f061e09520abc599098e1712084c2430a05041604085d703c102063a180810312041437f82190e89041604081930cfa1b640f0803b821a00ec2dc823b021a072c180846707d216242c5857f08561cd427683a70ac61a842a6854f0a56145408480d909b20d34138403b803600ea03cc189087100ee233803b021a072c1f485890b1603bc2dc842b01b2086c19a805b06fe17a403c40d989360424258841303ea055c14282ca81030b5439680d901021d0c373823b08ce0b9c2f0850f07060aac21487450b320b1c39a83b30c0a0e5c39c40d981021b6417385e10a1e119c2158431020a0eec06c80d702ce085c233842b03a5059e233825f08ce10ac23b83d503d21a3c10782a7037612bc2dd841a81030b9c0b38199020e02020b3c4670856))) (q (ReplayFast.packedGroup 6 0x1342d1873507460f8a010c3c500410076003801f003a012c381804f8262014c3a8404b803a001c01f80478c5600b602987448057014c02a401d8e5a00b42108007009615e434086830d0a02e431982cd0dce0d7c4618679023a057c21083550e861b640538739008e1cd400d80f10f4e04d415e801d0055011e4618679023a057c235835508be13b402380710f4e013c15e802a80b3066c297404b803e1b7c00f870f000e012c00d80f107e5012e00f845f03f61c12023c3a309da04dc210804a805b117c016874f0dd60c6c3a8402d80ce007c22f86df0e1e0c6c3884021832201dc157838f02460162004c31d02ba0ea422f84850d0e17b434685ff0d0611bc11c84ef0196031c02680bb11720d1408d85eb0582071a003c73d0be61c5c010802d0ef6011c39e803f02ba105c22f84850d0602e403e868d0bfe1a04010805d005a16e42e080ef055e0aec05a80070e860ffc04787390a8209ec20980090e6a0de439b87e501e222e4093805f086d00b602e8021005a0abc023873d082e117c2428683017200fc0ae807d0d02091c07782bb00f614ec052873506da0d42052c41708be121434286330cb60e94244821f0e6e15fc0f48157015d01ee0ae88c3016a001c39c839308ca1b141a48121023e17c432782da801308e41d4845f001201ec2958091077d02662e681e6811f230c0bb84650d8a0d241728121023e11b203dc2390ef1019e315874480ab18a43af40218e2e1cb401f805d055e18ac01081ff0e890086023873d082e117c242868300ba00fc11f862b02ba22cc15786870bda02d43a183ff0e8a123c02a80f1027a050c0a381a70c360f7c3f2857f00f61cdc0f680670c0a08e418c80fd0a9e13fc27d83250041019e0338295051a06ac001821b09b2112c2ea4067917e09642bd859b0ad6082a02ac0b507fe1d0c034845f090a1a1c2f6868d0bfe08e418c852b011e019c11880910ce2032408d804d00aa22e439a406788f2019c13184070246079c2568268811f0ec422d829880cf11e43a186050006098c11c831901ea153c29588b90a2a1cd427d80550a8d00b6016805d8e7a105c023805d113e1b9c34282cd0d0602e434088c302ba03e408e8679016e0ca202ec0470e7a105c00f845f090a1a14166805d0fd61b7a02ec01f0211011e09587170db2126439e803f0dce047415687e2807f007c37f4031803e1c0a016c2af08fe0b72015c0e700cd007e00280828033023c10a400982661202002c00500120fbc0164009803200b40fe8009003e00ac39e8187024a08b42238471094d00ae07f827d0e860ea436b401f803200b40fe8713001200640168187000a08b422b81fd055e0bdc119803f080a10d42ea852b0e9e1b6c3a38133064100260168187024a0604052801903fa1d0c3938009020a0e44389873d01fe09f200cc493005a061c2474009830e017404c4005800a00b40fe872c800b124c002802d030e0abc1da4005820e00b40028149055e07f40c381250252060400f8261008200ac00482f102c621c443382bd0e2500260168107000a061c0948125003e0604020802b08fa08b4228804308fe177c08b4005805a041c0c3812508fa08b40c08451000a0bc410e885702061fc40e4804710f100160168187024a08b40c080b10252007c056801901ee0014228847d08fe046405a81a3008e00c401a849702aa03cc05f80c1079e002208cc5df0d29011e27d843506b50016016822d08a2061c0928181016a11f423f804701621be40028435087a0f3c43a885f03b60002015c02b0031041e0168187037e0bea07bc02d03fa041c07b812c820f00b423f85df055e061c17d40f78bea00b6373810706d61a14166802d01ee046436c402d805a1c5a097c1ef06f904b636d82d70da904ae2f9873c820f020c0c5802d048a0ad417b402d805a020a062c07b093a093a041c0070e6100b601680a30dce041c09586d9014609343a2812d00a2014c09780830356148c39e83930122085403d80c4820f108c051824d08be041c25c81e90cd221042d6825b0b32229c15686810d061a1409d82010172196c2e185a70a5615fc11780910162152c1b481a902ae082c141807b049e1cf43f1832907f210ec1c983710e71041e211845f0db2166445382ad0d0a196c2d3857f08be229c34282cd0d0211bc0fd87eb05621cd439680f907ea139c0af85b30e7a10fc39c8275068e1cda051c24d0316028c083412d83ee1d12095c5d90e8904462a9863b0295028e25380a3011206a41e4814e81970e7c065402d805a1d0a06dc2cd04d500b601683210d0a0b3422f826b0dcd00b606d86d9047e0dec3b1818b029a0f64203811b088e15fc14f81a5005a1cf206dc6d1047e036c1bd87630316104c0958457094e175404481a9010e044401481b681b7036c3a1410783160d8a06dc47f028103362ed812c80eb01d40834063819a018a04ac36101b5019e04a806682ab0704260402186ae00820a6c76306f60f64223840702360a7c17687e301e209dc39e4141828205341b58685059a117c135414182821b740aa814c82af06a414e802f0415055622f831a829b0534378414f898a02620a6c5df08be08fc17c829f0dd218b20a0c245031604fe2ef82fc82671a1c2f68570826318ac396410981f21b7a01fc125007e1892038c38d083e0c4c3294053848e) (q (ReplayFast.packedGroup 6 0x143a040178016066c3a0823f0012001c0f48841002e2284018802101d600e200bc23f003600d2009c00103fd003e2ed81e2801714bc000c00b001e02f439e80010026065c1258019004a03e4157819704960a7c00b8023004e1d0c39a815b0e6d009e1e1808b01ba038402080df00ca06a41368223036d008e0af8463032e13f4307844305be1d0c3a2873700461ce2012c2af0dcd00662ee82fc800300043964017832e0a8a00ac5870ddd00460c5824b014604fa006c0090019002e11f8011001e0004009872d002a0abc3a286e70b0e002c37f40158002003c0088013055e1b6439685dd05e61d1414f88150dce014421485870c0a1bfc3a185a904721aec3f38861094e01cc4698027035205b43f540138002124c3964011801e089437f829f0002003c11285db05fa065400982b500221b6437380510e8608e406a840b08221ce2009c6db0dd61c0c028815d085206c419f809107a21d2a008c2fd019a05e429c860d0b6a2294202859d083a06ac1ed8341042a083400c80e5005e0044076829a801f1d040008008801b1d3416b872080071b8c02d86ec800307a416588a1047e0db40008003032e1254151800d04b60a041d080a9041608342af840d0a0a13940508542801b00040f488a1092a065c05e82cb047e11dc15a834b08660bd400b8491019e0edc1eb853304dd000e0f482cb047e00040078013002a096c12e828104160834001806d00c600a401285dd00160032014c22709e900960f483090a0612ac13681b2802b0ad4009c1fd0025003603685250a46003411580b30df20ee2001c22f0006148c0a54003845e08a427285050006021c2a183370019004e0f482cb114208fc0008477055e0654219808100260d2c2488035002e005417183750612140c25284ab0b92023200ac0b3008a080c00a8152802f0abc117822909ca010c04381e7002a1aba007c1e9114208fc00082250b72176c24d8381010a0f942e8800f056a166c29e821b0526012c0dc401382d6005c09740018e8200040038013004a0ad2009c02503d20b2c450823f002600e410681450afa0bf425685df0aa60c2200fc02900d5004e217803b006d003e009800f03e500062dc84b9003e1cf42dc877b03d208fc24d88ad059605a401685d107ca0e0417e803d0a7a166c16184b50afa0abc14082930372066c10680d701a6059411e809300ea00040b781db112900b60f482cb0b7222b40b4816b093608fc00f873d05e6011c12e828505060a04184821b041608342a08165047a12a4025802d0abe1f5c1ee8113039e07343f6404b801a021c23040478b7222b40b481e90596007c179849b047e1dec2c88265012e001c300886310ee076c0e187ef0fae215200fc5b90972007a016c09f013610340d684e8803f16e400f82af0ef607a411f8035007a228407480370202082c04a820c803f1dec00f4025847e00b200fc01f0336009415a401f803e0ad201ec1e9115a0b2c0b483168077134c1ac851f07ce004413f8530806f10bc269810107d614c40858305113100d6217878303d22284165802101d615dc13f84dd04220f9c0b4820b06c20a5a010c8a1085e040413b84d3006e1a8c1058021041900760f488a1003900ce22e806b006a00f200ec3ed09a60072018c24d055e0434217856f03d22104334849904ba0fa41f3811103a201e411785251146082a00dc2af021a10bc1ea884103c619a424c823f04ba0fa425085df03a201e406c849b03ba12a4446801a805b07a44208669050a0a0c140827707da0834105842d012900ae126856f0a5e07a4420819b04ba0444054402586da07a44208669047e0a14141828107da04fc13b820b041a00cc2dc83ab00430d84037401f908219a41428283050200761f6827709d2185c265842d0b29006e105821503e214a2004c01f0dfe1cb422f8629001200b40034009803e1bfc39684930036007424c82af000e1cb423a868d0bfe1cdc3a186d9047e002401287348013043423a87370e861b640af84210c621ce40338541063a02ac03f86870bda1a342ff842f0c0a08e400480cb0f0a031c35284430175007600e845f08ea1a14373874301b61b6200ec0e30e5a006c003845f084211d4342873700ce1b9c3a1865b059a0e7400e829f05da04e430280f100ae18641bb87350b2e15fc21682b904ee1ce422286a7070d007600d8743000e11d4342865b0d0204ec39b845f03f618dc14783f30e6a165c1fb857f01e20ae425b8739088a0d7200dc72d0926001c00e846b006210bc1f4810d07ce15fc00d8301004200ec3a34021808e001c018810d08d6006c1f4857f003a008422f84750d0a196c319802b074a087a023c00700620434235842f07ce0c0400d83e90afe007c00e8705007711d41d2868509e6158a018c01d004200fc01886eb023a030c1c54031808e001a010c01d000e008423583e90afe043400d842f07ce0c0405a84750d0a1d0c1ff87f50e69008600e800708d600c400d827505220082018c00708ea1a14373874300761cd2010c47f003e02d402c401d800e11ac210801d085e013401885790d0a1b6c030874700421c74152804b009e1d3a025c3a3064d00860038021009500c6018804d800e007436c804d0042124a026c4930097064421085790d0a18cc32d800708d60abc1f4810d02a215fc00d86050e86) (ReplayFast.packedGroup 4 0x8300120014001801d001a0004051800b000e1c343b5874d0eae0052003c007001d0026006801d000a000c0008009013a0042004c009001f00340008003003a006c015400d803a1d0400280010eae1b9c00c87168017004c0014007800a062c0054003800a00041ec800504960004006801f0006003c3a040038006008401180050496002423a86850b72130c00383d5002e01a4012842d09360e8405480990abd009618386fa80470024002824b002e001c210806902ba043c0488841093619a4054855f04ba06d42e68541043601240eb81eb04e606ac0dc858b018a185a010c001000a092c17b81910dcd007e00082dc800700040f18003003b00141258001001b065c17b40038006003200dc0050322002a001c5df07fa000c0f483ac8033163401f40038bbe000c39080050002092c17b81910bbe0ff4003801d0936117400f801b01a206d407e4003800a000412582f703220ff40108003003a01ac044815880071cf408a801901f6000a010c0050002092c17b819107fa22b40b480070066007200dc06b01120cba00cc2ad054a1b8200bc00105f1003e000800e800b001400081e30bba002c0c7823f002e006436c86ff0e8620541854019800a002c0ca86e6802f176c17c4005802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14994 : (runProg 6 (evenMask 217) (s14994,get4 s14994 0) p14994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h78 h84 h87 h91 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4505 u27 27) u62 62) u91 91) u126 126)
  have u81 := (R (R (R (R Z4506 u27 27) u62 62) u91 91) u126 126)
  have u33 := (R (R (R (R Z4507 u27 27) u62 62) u91 91) u126 126)
  have u97 := (R (R (R (R Z4508 u27 27) u62 62) u91 91) u126 126)
  have u14 := (R (R (R (R (R Z5136 u27 27) u62 62) u78 78) u91 91) u126 126)
  have u20 := (R (R (R (R (R Z5361 u27 27) u62 62) u84 84) u91 91) u126 126)
  have u86 := (R (R (R (R (R Z5452 u22 22) u27 27) u62 62) u91 91) u126 126)
  have good : Claims4 f s14994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6801,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u86 Z1131 86),(R u107 Z2227 107),Z3401⟩,⟨⟨(R Z270 u22 22),Z7502,(R Z270 u22 22),(R Z270 u22 22)⟩,Z1335,(R Z2456 u64 64),Z3758⟩,⟨Z483,Z1731,(R u49 Z2688 49),(R (R Z5257 u27 27) u91 91)⟩,⟨(R Z775 u95 95),Z2048,(R u60 Z2949 60),Z6048⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6873 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u87 Z1184 87),(R u60 (R u43 Z2248 43) 60),Z3489⟩,⟨Z333,(R u60 Z1426 60),(R u49 Z2499 49),Z3828⟩,⟨(R u43 Z530 43),(R u107 Z1819 107),(R u86 Z2770 86),(R (R Z5645 u62 62) u126 126)⟩,⟨(R Z829 u78 78),Z2065,(R u60 Z3067 60),Z6304⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7237 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 (R u86 Z1230 86) 87),(R u109 Z2313 109),Z3553⟩,⟨Z369,(R u30 Z1470 30),(R u113 Z2549 113),Z3875⟩,⟨Z599,Z1888,(R u87 Z2833 87),(R (R (R (R Z5700 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z995 20),Z2089,Z3211,Z6476⟩⟩,⟨⟨⟨Z185,(R Z7338 u16 16),Z185,Z185⟩,(R (R Z1301 u81 81) u91 91),(R u45 Z2334 45),Z3635⟩,⟨Z405,Z1582,(R u113 Z2604 113),(R (R Z4979 u27 27) u91 91)⟩,⟨(R u45 Z634 45),Z1988,Z2883,Z5818⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z2178,(R (R Z3312 u124 124) u126 126),Z6726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6824,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 Z1140 86),(R u107 Z2235 107),Z3433⟩,⟨⟨(R u86 Z285 86),(R Z7644 u95 95),(R u86 Z285 86),(R u86 Z285 86)⟩,Z1342,(R (R Z2460 u16 16) u64 64),Z3762⟩,⟨Z499,(R Z1756 u33 33),(R u113 Z2713 113),(R (R Z5296 u62 62) u126 126)⟩,⟨Z810,Z2052,Z2982,Z6064⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6918 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u87 Z1195 87) u95 95),(R u60 (R u43 Z2252 43) 60),Z3498⟩,⟨(R u87 Z340 87),(R u60 (R u20 Z1431 20) 60),(R u113 Z2508 113),Z3842⟩,⟨(R u107 Z551 107),Z1859,(R Z2781 u126 126),(R (R Z5658 u27 27) u91 91)⟩,⟨(R u86 Z926 86),Z2069,(R (R u60 Z3077 60) u64 64),Z6356⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7296 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1237 87),(R u109 Z2319 109),Z3598⟩,⟨(R Z378 u16 16),Z1510,(R u113 Z2553 113),Z3883⟩,⟨Z605,(R u45 Z1905 45),Z2847,(R (R Z5730 u62 62) u126 126)⟩,⟨(R u20 Z999 20),Z2093,(R Z3236 u64 64),(R Z6504 u95 95)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7354 u16 16) u95 95),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1306 u81 81) u91 91),(R u109 Z2357 109),Z3656⟩,⟨(R u65 Z437 65),(R u30 Z1626 30),(R u113 Z2617 113),(R (R Z5001 u27 27) u91 91)⟩,⟨(R u109 Z663 109),Z1994,Z2889,(R (R Z5855 u62 62) u126 126)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z2204,Z3318,(R Z6769 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6843,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u86 Z1145 86) u94 94),(R u107 Z2239 107),Z3452⟩,⟨⟨Z300,(R Z7742 u95 95),Z300,Z300⟩,Z1349,Z2483,Z3773⟩,⟨(R Z506 u78 78),Z1775,(R u113 Z2726 113),(R (R Z5312 u62 62) u126 126)⟩,⟨Z820,Z2057,(R (R Z2995 u124 124) u126 126),Z6196⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6954,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u87 Z1199 87) u95 95),(R u107 Z2273 107),Z3517⟩,⟨(R u87 Z346 87),(R (R (R Z1461 u84 84) u91 91) u124 124),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3858⟩,⟨Z579,Z1866,Z2815,(R (R (R (R Z5670 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z2079,(R u45 Z3119 45),(R Z6400 u64 64)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z7306 u16 16) u64 64),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1247,(R u109 Z2324 109),Z3609⟩,⟨Z384,(R (R Z1516 u94 94) u95 95),(R u113 Z2557 113),(R (R Z4739 u27 27) u91 91)⟩,⟨Z612,(R u109 Z1931 109),Z2867,(R (R Z5752 u62 62) u126 126)⟩,⟨(R u20 Z1003 20),(R u45 (R u43 Z2103 43) 45),(R Z3261 u95 95),(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1313 30),(R u45 (R u43 Z2393 43) 45),Z3684⟩,⟨Z459,Z1669,(R u20 Z2647 20),(R (R Z5052 u62 62) u126 126)⟩,⟨Z724,Z2018,(R u49 Z2902 49),Z5976⟩,⟨(R u86 Z1077 86),(R u43 Z2214 43),Z3325,(R (R Z6778 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6869,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u87 Z1177 87),(R u43 Z2244 43),Z3464⟩,⟨Z328,(R Z1356 u94 94),(R u49 Z2491 49),Z3814⟩,⟨(R Z511 u78 78),(R Z1782 u97 97),(R Z2757 u22 22),(R (R Z5597 u27 27) u91 91)⟩,⟨(R Z824 u78 78),Z2061,(R u60 (R u43 Z3005 43) 60),(R Z6256 u16 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7174 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1220 20),(R u45 Z2309 45),Z3525⟩,⟨Z356,(R (R Z1465 u84 84) u124 124),(R u49 Z2528 49),Z3862⟩,⟨(R Z590 u16 16),Z1882,(R u87 Z2822 87),(R (R (R (R Z5691 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z991 20),Z2083,(R u109 Z3147 109),(R Z6420 u95 95)⟩⟩,⟨⟨⟨Z172,(R Z7322 u16 16),Z172,Z172⟩,(R (R Z1280 u17 17) u27 27),(R u109 Z2328 109),Z3616⟩,⟨Z399,(R u30 (R u14 Z1531 14) 30),(R u49 Z2579 49),(R (R (R (R Z4847 u27 27) u62 62) u91 91) u126 126)⟩,⟨Z616,Z1967,Z2877,Z5797⟩,⟨(R u20 Z1007 20),(R u109 (R u107 Z2141 107) 109),Z3299,(R Z6688 u64 64)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7391 u16 16) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u30 Z1324 30),(R u109 (R u107 Z2419 107) 109),Z3719⟩,⟨(R u14 Z472 14),(R (R Z1673 u94 94) u95 95),(R (R Z2678 u84 84) u124 124),(R (R Z5248 u27 27) u91 91)⟩,⟨(R Z749 u16 16),Z2043,(R u113 Z2934 113),Z6006⟩,⟨(R u86 Z1124 86),(R u43 Z2223 43),Z3392,Z6788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6812,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u86 Z1133 86),(R u107 Z2228 107),Z3415⟩,⟨⟨(R u86 Z276 86),Z7507,(R u86 Z276 86),(R u86 Z276 86)⟩,Z1336,(R Z2457 u16 16),Z3759⟩,⟨Z488,Z1742,(R u49 Z2694 49),(R (R Z5266 u62 62) u126 126)⟩,⟨(R Z776 u95 95),Z2049,(R u60 Z2960 60),Z6052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6874,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u87 Z1186 87),(R u43 Z2249 43),Z3491⟩,⟨(R u87 Z334 87),(R u20 Z1427 20),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3829⟩,⟨(R u107 Z542 107),(R u107 Z1828 107),(R u86 Z2773 86),(R (R Z5653 u27 27) u91 91)⟩,⟨Z883,Z2066,(R (R u60 Z3073 60) u64 64),Z6312⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7255,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 (R u86 Z1231 86) 87),(R u109 Z2315 109),Z3555⟩,⟨Z372,(R u30 Z1471 30),(R u113 Z2550 113),Z3880⟩,⟨Z602,Z1889,Z2834,(R (R (R (R Z5703 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z996 20),Z2090,(R Z3232 u64 64),Z6480⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7341 u16 16),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R Z1302 u81 81) u91 91),(R u45 (R u14 Z2336 14) 45),Z3639⟩,⟨Z406,Z1588,(R u113 Z2605 113),Z4986⟩,⟨(R u109 Z657 109),Z1991,Z2884,Z5819⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z2201,(R (R Z3313 u124 124) u126 126),Z6742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6833,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R u86 Z1142 86) u94 94),(R u107 Z2236 107),Z3434⟩,⟨⟨(R u86 Z289 86),Z7647,(R u86 Z289 86),(R u86 Z289 86)⟩,Z1343,Z2480,Z3763⟩,⟨Z500,Z1768,(R u113 Z2714 113),Z5299⟩,⟨Z811,Z2053,Z2992,Z6084⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6920 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u87 Z1196 87) u95 95),(R u107 Z2269 107),Z3500⟩,⟨(R u87 Z342 87),(R u60 Z1432 60),(R u113 Z2511 113),Z3845⟩,⟨(R u107 Z556 107),Z1861,Z2787,(R (R Z5659 u27 27) u91 91)⟩,⟨(R u86 Z927 86),Z2076,(R (R u60 Z3078 60) u64 64),Z6364⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7299 u16 16) u95 95),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 Z1241 86),(R u109 Z2320 109),Z3601⟩,⟨(R Z379 u16 16),(R (R Z1513 u94 94) u95 95),(R u113 Z2554 113),Z3884⟩,⟨Z608,(R u109 Z1918 109),Z2853,(R (R Z5736 u62 62) u126 126)⟩,⟨(R u20 Z1000 20),Z2094,Z3238,(R Z6540 u95 95)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7357 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1307,(R u109 Z2360 109),Z3672⟩,⟨(R u65 Z440 65),(R u30 Z1627 30),Z2628,(R (R Z5010 u62 62) u126 126)⟩,⟨(R u109 Z664 109),Z1995,Z2891,(R (R Z5868 u62 62) u126 126)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z2205,Z3321,(R Z6773 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6847 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u86 Z1146 86) u94 94),(R u107 Z2240 107),Z3460⟩,⟨⟨Z302,(R (R Z7747 u64 64) u95 95),Z302,Z302⟩,Z1353,Z2484,Z3774⟩,⟨(R Z507 u78 78),(R Z1779 u97 97),Z2731,(R (R Z5587 u27 27) u91 91)⟩,⟨Z821,Z2058,(R Z2996 u124 124),Z6216⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6977,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,(R u107 Z2275 107),Z3519⟩,⟨Z348,(R (R Z1462 u91 91) u124 124),Z2522,Z3859⟩,⟨(R Z586 u16 16),Z1869,(R u87 Z2817 87),(R (R Z5671 u27 27) u91 91)⟩,⟨(R u87 Z981 87),Z2080,(R u45 Z3121 45),Z6404⟩⟩,⟨⟨⟨Z159,(R Z7308 u16 16),Z159,Z159⟩,(R (R Z1275 u17 17) u27 27),(R u109 Z2325 109),Z3613⟩,⟨Z390,(R Z1517 u94 94),(R u113 Z2558 113),(R (R Z4782 u62 62) u126 126)⟩,⟨Z613,(R Z1939 u97 97),Z2868,Z5789⟩,⟨(R u20 Z1004 20),(R u45 (R u43 Z2115 43) 45),(R Z3262 u95 95),(R Z6612 u95 95)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7378 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 Z1314 30),(R u45 (R u43 Z2394 43) 45),Z3686⟩,⟨(R u14 Z460 14),Z1670,(R u60 (R u20 Z2648 20) 60),Z5243⟩,⟨(R Z746 u16 16),Z2020,(R u113 Z2921 113),Z5984⟩,⟨(R u87 Z1082 87),(R u43 Z2216 43),Z3328,Z6779⟩⟩⟩,⟨⟨⟨⟨Z35,Z6870,Z35,Z35⟩,(R u87 Z1178 87),(R u60 (R u43 Z2245 43) 60),Z3465⟩,⟨(R u87 Z329 87),(R Z1358 u94 94),(R u49 Z2492 49),Z3816⟩,⟨Z512,(R u43 Z1789 43),(R (R Z2759 u22 22) u62 62),Z5600⟩,⟨(R Z825 u78 78),Z2062,(R u107 Z3037 107),(R (R Z6264 u16 16) u95 95)⟩⟩,⟨⟨⟨Z87,(R Z7176 u16 16),Z87,Z87⟩,Z1221,(R u45 Z2310 45),Z3545⟩,⟨Z359,Z1466,(R u49 Z2529 49),Z3863⟩,⟨(R Z591 u16 16),Z1885,(R u87 Z2823 87),(R (R Z5694 u27 27) u91 91)⟩,⟨(R u20 Z992 20),Z2084,(R u109 Z3150 109),Z6452⟩⟩,⟨⟨⟨Z176,(R Z7333 u16 16),Z176,Z176⟩,Z1286,(R u45 Z2330 45),Z3619⟩,⟨Z400,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R u49 Z2588 49),(R (R Z4857 u62 62) u126 126)⟩,⟨Z617,Z1982,Z2879,Z5798⟩,⟨(R u20 Z1008 20),Z2155,Z3300,Z6717⟩⟩,⟨⟨⟨Z247,Z7399,Z247,Z247⟩,(R u30 Z1325 30),(R u109 (R u107 Z2420 107) 109),Z3733⟩,⟨Z475,(R (R Z1674 u94 94) u95 95),(R (R Z2679 u84 84) u124 124),(R (R Z5249 u27 27) u91 91)⟩,⟨Z755,Z2044,(R u113 Z2937 113),Z6008⟩,⟨(R u86 Z1125 86),(R u43 Z2224 43),Z3394,Z6794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6819,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u86 Z1134 86),(R u107 Z2229 107),Z3417⟩,⟨⟨Z277,Z7526,Z277,Z277⟩,Z1337,(R (R Z2458 u16 16) u64 64),Z3760⟩,⟨Z489,(R Z1754 u33 33),(R u113 Z2708 113),(R (R Z5283 u62 62) u126 126)⟩,⟨Z808,Z2050,(R u60 Z2962 60),Z6053⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6875,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u87 Z1187 87),(R u60 (R u43 Z2250 43) 60),Z3493⟩,⟨Z335,(R u60 (R u20 Z1428 20) 60),(R u113 Z2506 113),Z3830⟩,⟨(R u107 Z545 107),Z1837,(R u86 Z2776 86),(R (R Z5655 u27 27) u91 91)⟩,⟨(R u20 Z898 20),Z2067,(R (R u60 Z3074 60) u64 64),(R Z6320 u95 95)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7256 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1235 87),(R u109 Z2316 109),Z3557⟩,⟨(R Z375 u16 16),Z1477,(R u113 Z2551 113),Z3881⟩,⟨Z603,Z1890,Z2840,(R (R (R (R Z5707 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z997 20),Z2091,(R Z3234 u64 64),Z6484⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7342 u16 16) u64 64),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R Z1304 u81 81) u91 91),(R u45 (R u14 Z2338 14) 45),Z3653⟩,⟨(R u1 Z414 1),(R (R Z1594 u23 23) u27 27),(R u113 Z2614 113),(R (R Z4991 u27 27) u91 91)⟩,⟨(R u109 Z659 109),Z1992,Z2886,Z5828⟩,⟨(R (R Z1067 u17 17) u22 22),Z2202,(R Z3315 u124 124),Z6758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6840 u95 95),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u86 Z1143 86) u94 94),(R u107 Z2237 107),Z3436⟩,⟨⟨(R u86 Z292 86),(R Z7672 u64 64),(R u86 Z292 86),(R u86 Z292 86)⟩,Z1347,Z2481,Z3764⟩,⟨Z501,Z1769,(R u113 Z2718 113),(R (R Z5305 u62 62) u126 126)⟩,⟨Z812,Z2054,(R (R Z2993 u124 124) u126 126),Z6180⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6927 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1197 87),(R u107 Z2270 107),Z3503⟩,⟨(R u87 Z343 87),(R u60 (R u20 Z1433 20) 60),(R u113 Z2512 113),Z3847⟩,⟨Z565,Z1862,Z2795,(R (R (R (R Z5661 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u86 Z928 86),Z2077,Z3105,(R Z6372 u95 95)⟩⟩,⟨⟨⟨Z141,(R Z7300 u16 16),Z141,Z141⟩,(R u86 Z1242 86),(R u109 Z2321 109),Z3602⟩,⟨Z380,(R (R Z1514 u94 94) u95 95),(R u113 Z2555 113),Z3885⟩,⟨Z609,(R u109 Z1924 109),(R Z2865 u64 64),(R (R Z5745 u62 62) u126 126)⟩,⟨(R u20 Z1001 20),Z2095,Z3242,Z6552⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7361 u16 16) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1309,(R (R Z2381 u78 78) u126 126),Z3680⟩,⟨(R u65 Z446 65),(R u30 Z1636 30),(R u60 Z2645 60),Z5047⟩,⟨(R u30 (R u14 Z688 14) 30),Z2006,Z2892,(R Z5968 u16 16)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z2206,Z3322,(R Z6774 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6857 u95 95),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u86 Z1147 86) u94 94),(R u107 Z2241 107),Z3462⟩,⟨⟨Z309,(R Z7836 u64 64),Z309,Z309⟩,(R Z1354 u94 94),Z2485,Z3810⟩,⟨(R Z508 u78 78),(R Z1780 u97 97),Z2734,(R (R Z5594 u27 27) u91 91)⟩,⟨Z822,Z2059,(R (R Z2998 u124 124) u126 126),(R Z6240 u16 16)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7136 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1218 20),(R u107 Z2277 107),Z3521⟩,⟨Z353,(R (R (R Z1463 u84 84) u91 91) u124 124),(R u49 Z2524 49),Z3860⟩,⟨(R Z587 u16 16),Z1876,Z2818,(R (R (R (R Z5678 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z2081,(R u109 Z3143 109),Z6408⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z7318 u16 16),(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1276 u17 17) u27 27),(R u109 Z2326 109),Z3614⟩,⟨Z393,(R u30 (R u14 Z1522 14) 30),Z2575,(R (R Z4836 u62 62) u126 126)⟩,⟨Z614,Z1943,Z2871,Z5791⟩,⟨(R u20 Z1005 20),(R u109 (R u107 Z2129 107) 109),(R Z3263 u95 95),(R (R Z6628 u64 64) u95 95)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7383 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1316,(R u45 (R u43 Z2395 43) 45),Z3688⟩,⟨(R u14 Z470 14),Z1671,(R Z2675 u124 124),(R (R Z5245 u62 62) u126 126)⟩,⟨(R Z747 u16 16),Z2032,(R u113 Z2924 113),Z5992⟩,⟨(R u87 Z1083 87),(R u43 Z2218 43),Z3337,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6871,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1180 87),(R u43 Z2246 43),Z3467⟩,⟨Z331,(R Z1359 u94 94),(R u49 Z2495 49),Z3818⟩,⟨(R u43 Z519 43),(R u107 Z1815 107),(R (R Z2760 u22 22) u62 62),(R (R Z5606 u62 62) u126 126)⟩,⟨(R Z826 u78 78),Z2063,(R u107 Z3042 107),(R (R Z6292 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7177 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1225 u22 22) u23 23),(R u45 Z2311 45),Z3546⟩,⟨Z360,(R u30 Z1467 30),(R u49 Z2531 49),Z3866⟩,⟨Z592,Z1886,(R u87 Z2828 87),(R (R (R (R Z5696 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z993 20),Z2086,(R u109 Z3151 109),Z6456⟩⟩,⟨⟨⟨Z178,(R (R Z7335 u16 16) u95 95),Z178,Z178⟩,Z1287,(R u45 Z2331 45),Z3620⟩,⟨Z403,Z1575,(R u113 Z2602 113),(R (R Z4903 u62 62) u126 126)⟩,⟨(R u45 (R u14 Z622 14) 45),Z1985,Z2880,Z5807⟩,⟨(R u20 Z1009 20),Z2175,Z3310,Z6719⟩⟩,⟨⟨⟨(R u14 Z258 14),Z7406,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u30 Z1326 30),(R u109 (R u107 Z2421 107) 109),Z3735⟩,⟨(R u14 Z477 14),(R (R Z1675 u94 94) u95 95),(R (R Z2680 u84 84) u124 124),(R (R Z5253 u27 27) u91 91)⟩,⟨(R Z773 u95 95),Z2046,Z2942,Z6012⟩,⟨(R u86 Z1127 86),(R u43 Z2225 43),Z3395,Z6796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6823,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 Z1137 86),(R u107 Z2230 107),Z3432⟩,⟨⟨(R u86 Z283 86),(R Z7596 u64 64),(R u86 Z283 86),(R u86 Z283 86)⟩,Z1341,(R (R Z2459 u16 16) u64 64),Z3761⟩,⟨Z495,(R Z1755 u33 33),(R u113 Z2712 113),(R (R Z5290 u62 62) u126 126)⟩,⟨Z809,Z2051,(R Z2971 u62 62),Z6056⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6917 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u87 Z1193 87),(R u43 Z2251 43),Z3495⟩,⟨(R u87 Z336 87),(R u60 Z1429 60),(R u113 Z2507 113),Z3831⟩,⟨(R u107 Z547 107),Z1858,(R u86 Z2779 86),(R (R Z5656 u27 27) u91 91)⟩,⟨(R (R Z908 u17 17) u22 22),Z2068,(R (R u60 Z3075 60) u64 64),Z6332⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7295 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1236 87),(R u109 Z2317 109),Z3559⟩,⟨(R Z377 u16 16),Z1509,(R u113 Z2552 113),Z3882⟩,⟨Z604,(R u45 Z1892 45),Z2844,(R (R Z5723 u62 62) u126 126)⟩,⟨(R u20 Z998 20),Z2092,(R Z3235 u64 64),Z6488⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7352 u16 16) u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1305 u81 81),(R u109 Z2356 109),Z3654⟩,⟨Z429,Z1625,(R u113 Z2616 113),(R (R (R (R Z5000 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u109 Z660 109),Z1993,Z2888,Z5843⟩,⟨(R (R Z1068 u17 17) u23 23),Z2203,(R (R Z3316 u124 124) u126 126),(R Z6767 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6842,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u86 Z1144 86),(R u107 Z2238 107),Z3437⟩,⟨⟨(R Z295 u78 78),(R Z7687 u64 64),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1348,Z2482,Z3765⟩,⟨Z505,Z1772,(R u113 Z2719 113),(R (R Z5308 u62 62) u126 126)⟩,⟨Z813,Z2055,(R (R Z2994 u124 124) u126 126),Z6188⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6947,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u87 Z1198 87) u95 95),(R u107 Z2272 107),Z3506⟩,⟨(R u87 Z345 87),Z1451,(R u113 Z2515 113),Z3854⟩,⟨Z573,Z1863,(R Z2809 u23 23),(R (R Z5662 u27 27) u91 91)⟩,⟨(R (R Z933 u81 81) u84 84),Z2078,(R u45 Z3117 45),Z6384⟩⟩,⟨⟨⟨Z156,(R Z7305 u16 16),Z156,Z156⟩,(R u86 Z1243 86),(R u109 Z2323 109),Z3603⟩,⟨Z383,(R (R Z1515 u94 94) u95 95),(R u113 Z2556 113),Z3886⟩,⟨Z611,(R u109 Z1925 109),(R Z2866 u64 64),(R (R Z5748 u62 62) u126 126)⟩,⟨(R u20 Z1002 20),Z2100,(R Z3260 u95 95),Z6560⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7372 u16 16) u95 95),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u30 Z1312 30),(R u45 (R u43 Z2383 43) 45),Z3683⟩,⟨Z455,(R (R Z1650 u16 16) u64 64),(R u60 (R u20 Z2646 20) 60),(R (R Z5049 u62 62) u126 126)⟩,⟨(R (R u14 Z693 14) u16 16),Z2017,Z2893,Z5972⟩,⟨(R u86 Z1076 86),(R u43 Z2213 43),Z3324,(R Z6777 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6863,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1175 87),(R u43 Z2243 43),Z3463⟩,⟨Z318,(R Z1355 u94 94),Z2486,Z3813⟩,⟨(R Z510 u78 78),(R Z1781 u97 97),(R (R Z2756 u22 22) u62 62),(R (R (R (R Z5596 u27 27) u62 62) u91 91) u126 126)⟩,⟨Z823,Z2060,Z2999,(R Z6248 u16 16)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7173 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1219 20),(R u45 Z2307 45),Z3522⟩,⟨Z354,(R (R (R Z1464 u84 84) u91 91) u124 124),(R u49 Z2527 49),Z3861⟩,⟨(R Z588 u16 16),Z1877,(R u87 Z2820 87),(R (R (R (R Z5685 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R u20 Z990 20),Z2082,(R u109 Z3145 109),Z6412⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z7319 u16 16) u64 64),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1279 u17 17),(R u109 Z2327 109),Z3615⟩,⟨Z394,(R u30 (R u14 Z1525 14) 30),(R u49 Z2576 49),(R (R Z4838 u27 27) u91 91)⟩,⟨Z615,Z1962,Z2873,Z5792⟩,⟨(R u20 Z1006 20),(R u109 (R u107 Z2140 107) 109),Z3298,Z6680⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7390 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u30 Z1318 30),(R u109 (R u107 Z2409 107) 109),Z3708⟩,⟨(R u14 Z471 14),(R (R Z1672 u94 94) u95 95),(R (R Z2676 u84 84) u124 124),(R (R Z5247 u27 27) u91 91)⟩,⟨(R Z748 u16 16),Z2038,(R u113 Z2928 113),(R Z6000 u95 95)⟩,⟨(R u86 Z1122 86),(R u43 Z2222 43),Z3375,Z6787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6872,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u87 Z1181 87),(R u43 Z2247 43),Z3488⟩,⟨(R u87 Z332 87),Z1413,(R u49 Z2496 49),Z3823⟩,⟨(R u43 Z525 43),(R u107 Z1818 107),(R u86 Z2764 86),(R (R Z5623 u62 62) u126 126)⟩,⟨(R Z827 u78 78),Z2064,(R (R Z3047 u91 91) u124 124),Z6296⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7183 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 (R u86 Z1229 86) 87),(R u45 Z2312 45),Z3547⟩,⟨Z365,(R u30 Z1468 30),(R u49 Z2532 49),Z3868⟩,⟨Z596,Z1887,(R u87 Z2831 87),(R (R Z5697 u27 27) u91 91)⟩,⟨(R u20 Z994 20),Z2088,(R Z3153 u126 126),(R Z6464 u95 95)⟩⟩,⟨⟨⟨Z182,(R Z7337 u16 16),Z182,Z182⟩,Z1290,(R u45 (R u14 Z2333 14) 45),Z3632⟩,⟨Z404,Z1576,(R u113 Z2603 113),(R (R Z4935 u62 62) u126 126)⟩,⟨(R u45 (R u14 Z628 14) 45),Z1987,Z2881,(R (R Z5816 u62 62) u126 126)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z2177,(R (R Z3311 u124 124) u126 126),Z6725⟩⟩,⟨⟨⟨(R u14 Z262 14),Z7429,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1327,Z2435,Z3756⟩,⟨(R u14 Z478 14),(R Z1676 u95 95),(R u49 Z2682 49),(R (R (R (R Z5256 u27 27) u62 62) u91 91) u126 126)⟩,⟨(R Z774 u95 95),Z2047,Z2946,(R Z6028 u64 64)⟩,⟨(R u86 Z1128 86),(R u107 Z2226 107),Z3399,Z6800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14994 ok14994)
