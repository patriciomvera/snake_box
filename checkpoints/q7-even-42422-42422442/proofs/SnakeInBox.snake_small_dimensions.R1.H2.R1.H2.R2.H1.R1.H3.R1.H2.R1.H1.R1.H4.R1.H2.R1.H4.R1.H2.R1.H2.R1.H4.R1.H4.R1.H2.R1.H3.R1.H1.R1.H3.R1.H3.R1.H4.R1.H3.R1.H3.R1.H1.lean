import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s27146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 106113677910161) (lf 116553870311452) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535523155985) (lf 1044957720103157796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943823) (lf 107762877497392) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143287027277830) (lf 139651063988252) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315234829) (lf 8265042159511796252716) (lf 7315234829) (lf 7315234829)) (node (lf 1827033) (lf 116011630624824) (lf 1827033) (lf 1827033)) (node (lf 13872496542763149099064) (lf 936853181466918960) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 113809185431687) (lf 774698303697944592) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362444829) (lf 927851479636213832) (lf 4362444829) (lf 4362444829)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 1677910035) (lf 1008908581313708056) (lf 1677910035) (lf 1677910035)) (node (lf 5302181895) (lf 140752454778892) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1098955282677366796) (lf 1892455) (lf 1892455)) (lf 3244351))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 7379472335485979164702) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 130856044576806) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 1044942876427747396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13490069641) (lf 1080971124496269356) (lf 13490069641) (lf 13490069641)) (node (lf 15973466254) (lf 927847088837476416) (lf 15973466254) (lf 15973466254)) (node (lf 8120901717) (lf 1062965523690389572) (lf 8120901717) (lf 8120901717)) (node (lf 16846332141) (lf 936846584397103154) (lf 16846332141) (lf 16846332141))) (node (node (lf 44531361898505) (lf 864793392700719120) (lf 44531361898505) (lf 44531361898505)) (node (lf 140200686117023) (lf 1080980466855444564) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 639588116121894924) (lf 123709622460577) (lf 123709622460577)) (lf 3375385)) (node (node (lf 31337759301653) (lf 927825094175735832) (lf 31337759301653) (lf 31337759301653)) (node (lf 99135754527527676485861384) (lf 1071979316391034894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 9003074034455920082956) (lf 132506789388489) (lf 132506789388489)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 900827137522073616) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 7379562407478526738462) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1080987069898621072) (lf 1098994318964588586) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011731837136) (lf 1044925280483147812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7453250302387237781643) (lf 131953878917232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1990835) (lf 131953878499404) (lf 1990835) (lf 1990835)) (node (lf 761883) (lf 1071984269629177960) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 1153055660998295662) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114909770817677) (lf 1080943082922934288) (lf 114909770817677) (lf 114909770817677)) (node (lf 141300197744801) (lf 950367282642059272) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925349) (lf 936836692819181580) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 1269787) (lf 954849988058529820) (lf 1269787) (lf 1269787)) (node (lf 5167996939) (lf 1062965520469164052) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 936836693356052500) (lf 16846250155) (lf 16846250155)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 107212987154460) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 927843789363068972) (lf 15772115115) (lf 15772115115)) (node (lf 9003002018649834406084) (lf 129757338239024) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 140748897255466) (lf 2007253) (lf 2007253))) (node (node (lf 94567664820362) (lf 1080971125838446656) (lf 94567664820362) (lf 94567664820362)) (node (lf 135252682358934) (lf 1144046259230720112) (lf 135252682358934) (lf 135252682358934)) (node (lf 2056403) (lf 720654014831771656) (lf 2056403) (lf 2056403)) (lf 141303419248833)) (node (node (lf 1220629) (lf 8855148807692109463576) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 122604942049292) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 76969035481100) (lf 7047258149) (lf 7047258149)) (lf 3326251)) (node (node (lf 10551960965571011592206) (lf 123157785346076) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100949364644900102929465414) (lf 127554087092307) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574827) (lf 1153052356423565332) (lf 69826572574827) (lf 69826572574827)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3195253) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 139646433067036) (lf 123705863905425) (lf 123705863905425)) (node (lf 62128917192783) (lf 1071979317867429924) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 17181179952) (lf 17114718415) (lf 17114718415))) (node (node (lf 110510650499207) (lf 107214867251230) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 1080958476085723180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728711) (lf 127557509644344) (lf 1728711) (lf 1728711)) (node (lf 1702429936633921642) (lf 1062957271447273520) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 10671480971) (lf 927820693310242832) (lf 10671480971) (lf 10671480971)) (node (lf 1564735) (lf 8855365006862502707272) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 936823494652854280) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 2080563207) (lf 7379562404179991855128) (lf 2080563207) (lf 2080563207)) (node (lf 15503843527) (lf 1004392886386851854) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1071933684510556172) (lf 16040927463) (lf 16040927463)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 1315075282931302404) (lf 8855211861385427648542) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 132506252353743) (lf 116009885630506) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 1071984265401319528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1006739467) (lf 107215270133824) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 105565599498304) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288921) (lf 1099000917779185732) (lf 6510288921) (lf 6510288921)) (node (lf 16443613405) (lf 1098986069003108408) (lf 16443613405) (lf 16443613405))) (node (node (lf 44533509398541) (lf 1008908580776837136) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819325087) (lf 950340894362599432) (lf 12819325087) (lf 12819325087)) (node (lf 8302034753247350751392) (lf 720657313635139596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490073)) (node (node (lf 10330573011789929414664) (lf 954846691940007960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128106595131529) (lf 116008409153556) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 87970460073998) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 878288798956634136) (lf 13221601413) (lf 13221601413)) (node (lf 15570600072) (lf 8265006123018195828766) (lf 15570600072) (lf 15570600072)) (node (lf 1745107) (lf 14160429104) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 936838887815708708) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 12483584120) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308986035) (lf 1008919578711687246) (lf 16308986035) (lf 16308986035)) (node (lf 1007691) (lf 1099008066416705644) (lf 1007691) (lf 1007691)) (lf 9445881521099733975230)) (node (node (lf 936828446616682632) (lf 1008885489422041104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140750441922720) (lf 1062965519663857672) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925351) (lf 1098966279404814348) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 2080595987) (lf 864785690750451740) (lf 2080595987) (lf 2080595987)) (node (lf 15772246155) (lf 140751649538068) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 81367618945044) (lf 62129722466349) (lf 62129722466349)) (lf 3424599))) (node (node (node (lf 891795199122014343) (lf 13087752220) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 3288703019) (lf 102266125090860) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 17181597744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 1153035865225297962) (lf 17114783987) (lf 17114783987))) (node (node (lf 17043571204107) (lf 1080973874818842696) (lf 17043571204107) (lf 17043571204107)) (node (lf 66524816023577) (lf 900825486644019264) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 7674512142180183867400) (lf 2056347) (lf 2056347)) (lf 3195139)) (node (node (lf 15944596496389) (lf 774702703892070424) (lf 15944596496389) (lf 15944596496389)) (node (lf 125908377215173) (lf 122604942131212) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 7674611223571009454092) (lf 7852564517) (lf 7852564517)) (lf 3309873)) (node (node (lf 88521357615255) (lf 105558217064476) (lf 88521357615255) (lf 88521357615255)) (node (lf 100949364644899552838074382) (lf 17181179987) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 936838893184614436) (lf 69826572574799) (lf 69826572574799)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 1008922871206674460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 62127843418185) (lf 14965669926) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 127554087092280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122371432581) (lf 102266125443116) (lf 84122371432581) (lf 84122371432581)) (node (lf 129753983254668) (lf 8855392013067104190508) (lf 129753983254668) (lf 129753983254668)) (node (lf 2023647) (lf 134154579509304) (lf 2023647) (lf 2023647)) (node (lf 2056379) (lf 1098992666072973360) (lf 2056379) (lf 2056379))) (node (node (lf 13892706439) (lf 837756401773428752) (lf 13892706439) (lf 13892706439)) (node (lf 12953575611) (lf 9371954905720602493000) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 936823494652919816) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 1253527) (lf 8855301930079440338968) (lf 1253527) (lf 1253527)) (node (lf 57729259986953) (lf 950357387439915022) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1153029266142167052) (lf 1908841) (lf 1908841)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 1417381) (lf 900822190659272734) (lf 1417381) (lf 1417381)) (node (lf 123709085524113) (lf 950367284923760682) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 140753461575790) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403029131) (lf 109964250529864) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333661712) (lf 954873084648259656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272277) (lf 1062972121565462608) (lf 15101272277) (lf 15101272277)) (node (lf 140754267504860) (lf 8560226106682844512324) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10035389090457605734408) (lf 7379562399781945344016) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 2089151) (lf 116007603847176) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 8707529812508821061644) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 88520954912905) (lf 9371954879332323426328) (lf 88520954912905) (lf 88520954912905)) (node (lf 7969930299079227113608) (lf 122605479002132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 78069084061710) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 107214867202072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342096881098178570) (lf 8265096195010743402526) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1744981) (lf 116011630624816) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 1153051257985663012) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 42334217805837) (lf 139650460311678) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443023509) (lf 1008922877246570580) (lf 16443023509) (lf 16443023509)) (node (lf 1827037) (lf 140753462091886) (lf 1827037) (lf 1827037)) (lf 17249067249)) (node (node (lf 1204243) (lf 102264782159896) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 738667308461096972) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 12550660251) (lf 1080958476085461020) (lf 12550660251) (lf 12550660251)) (node (lf 59928820162573) (lf 116009886548010) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148748914294828) (lf 140747420860436) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3391835))) (node (node (node (lf 40133852209159) (lf 13086851100) (lf 40133852209159) (lf 40133852209159)) (node (lf 3020251149) (lf 7600923344060025405484) (lf 3020251149) (lf 3020251149)) (node (lf 680007) (lf 1004410480989077554) (lf 680007) (lf 680007)) (node (lf 2023655) (lf 1153051258388316202) (lf 2023655) (lf 2023655))) (node (node (lf 43432789794827) (lf 1080987068958376032) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015911211163) (lf 1080969471202000960) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 882793497022201864) (lf 6510321741) (lf 6510321741)) (lf 3260675)) (node (node (lf 10268876947) (lf 8855211858086892765208) (lf 10268876947) (lf 10268876947)) (node (lf 1026930679425286276) (lf 950373879980359692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1153014972490792972) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 8191075032088930599054) (lf 1080969471201902620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8191291231262545068174) (lf 1004396186398179364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 10737877030) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 1080987063388209180) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 62127843418129) (lf 122608700391462) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1044939577892864062) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 110511187370117) (lf 864785690951942188) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583311) (lf 1080958476622889004) (lf 16040583311) (lf 16040583311)) (node (lf 2023575) (lf 1004417078864248894) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 1099008059235991600) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 7084324422609508073488) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581247) (lf 8265096221399022469198) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 8707800026287440527368) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457297)) (node (node (lf 1302679) (lf 927825091357147160) (lf 1302679) (lf 1302679)) (node (lf 57729796874249) (lf 1004417075643023374) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 9002947933666353479692) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 107212047613968) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 1008908581716361246) (lf 15369347237) (lf 15369347237)) (node (lf 1008921229322158224) (lf 1044957720505810986) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347153) (lf 1153014974101405732) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476787339) (lf 116561320296532) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161560985618) (lf 1144024268998164552) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272217) (lf 1098994321514725456) (lf 15101272217) (lf 15101272217)) (node (lf 69827243663423) (lf 1153049061915164752) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 88520417992841) (lf 8265042144118633463824) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362592313) (lf 116007603929096) (lf 4362592313) (lf 4362592313)) (node (lf 942183) (lf 765699906978791436) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 972865490711134356) (lf 102265184829468) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8560262142083443753096) (lf 1004410478975811604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 936826793187803150) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 12550774955) (lf 9372026940224896368670) (lf 12550774955) (lf 12550774955)) (node (lf 102762089264516544363790356) (lf 122609505796144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675405039932047444) (lf 936842186350526506) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 95117487743109) (lf 107215269232704) (lf 95117487743109) (lf 95117487743109)) (node (lf 134152365310100) (lf 1080987068354396256) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810587) (lf 630578717843881992) (lf 1810587) (lf 1810587)) (lf 141304358772929)) (node (node (lf 10403094675) (lf 954846689523630104) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 87970326241292) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195179)) (node (node (lf 1946329101) (lf 109963645616156) (lf 1946329101) (lf 1946329101)) (node (lf 100344827939109294114947084) (lf 122607493185586) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177901) (lf 8560226080294565445652) (lf 16175177901) (lf 16175177901)) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 123158389325852) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315267629) (lf 864785694508711980) (lf 7315267629) (lf 7315267629)) (node (lf 581655) (lf 1071972721737187378) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 129749620293680) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 684626313297985552) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998078618) (lf 8265096213702441074752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241755165) (lf 7674584199774221926408) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 14295441557) (lf 900822190256619544) (lf 14295441557) (lf 14295441557)) (node (lf 5302198343) (lf 1071979316256817164) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 936825693676109836) (lf 15906676901) (lf 15906676901)) (lf 3195197)) (node (node (lf 8191210140077751713934) (lf 1008916274136809500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1712209) (lf 950363985986175012) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 140748898172970) (lf 17114734831) (lf 17114734831)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 123705863954577) (lf 123151745384476) (lf 123705863954577) (lf 123705863954577)) (node (lf 53331750412361) (lf 1062965521542905892) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 114359947362352) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9740205143287027277828) (lf 774706000279396382) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 95119232770189) (lf 8855337969871575646252) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777863) (lf 114354779979832) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 1062953972912341040) (lf 2056315) (lf 2056315))) (node (node (lf 10671497359) (lf 102264245288976) (lf 10671497359) (lf 10671497359)) (node (lf 173727132516380) (lf 1008916274136842312) (lf 173727132516380) (lf 173727132516380)) (node (lf 778319) (lf 7231889363602151653384) (lf 778319) (lf 778319)) (lf 3260681)) (node (node (lf 2080579607) (lf 1080966175351767064) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 950340894765252622) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 140746883989516) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 774706002426953758) (lf 1351843) (lf 1351843)) (node (lf 123709085573321) (lf 130856849883174) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 140750643003460) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13490135177) (lf 107213927415852) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605713) (lf 954868686601748544) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385241) (lf 1062972120760156228) (lf 5973385241) (lf 5973385241)) (node (lf 17248985325) (lf 936856480001851448) (lf 17248985325) (lf 17248985325))) (node (node (lf 44533509398543) (lf 900822189719748624) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564859) (lf 9372026969911710318676) (lf 1564859) (lf 1564859)) (node (lf 141302345441441) (lf 639588116658765836) (lf 141302345441441) (lf 141302345441441)) (lf 3408153)) (node (node (lf 31337759301641) (lf 9371873814539030609944) (lf 31337759301641) (lf 31337759301641)) (node (lf 128107132035271) (lf 140752454795278) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 1153051256375050252) (lf 16175145189) (lf 16175145189)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 864777994974527518) (lf 15637717129) (lf 15637717129)) (node (lf 696403) (lf 1099000916034355242) (lf 696403) (lf 696403)) (node (lf 1153054011731804368) (lf 1062939679261065252) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1155085) (lf 131953878499395) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 12483231820) (lf 12550824083) (lf 12550824083)) (node (lf 680011) (lf 1099005867393450088) (lf 680011) (lf 680011)) (lf 115457101795695841518534718)) (node (node (lf 114909770817673) (lf 8265069165716397735952) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953567392) (lf 950373879711924232) (lf 12953567392) (lf 12953567392)) (node (lf 1990885) (lf 1044923083876270092) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 2080612379) (lf 1008893184392282140) (lf 2080612379) (lf 2080612379)) (node (lf 5302214667) (lf 1062972117538930708) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1071944682177413140) (lf 15772246187) (lf 15772246187)) (lf 3473749))) (node (node (node (lf 13355786375) (lf 94568939094044) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 954865387127341100) (lf 15771984011) (lf 15771984011)) (node (lf 8117540287063797563540) (lf 130856849883184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1062942977796014122) (lf 2023543) (lf 2023543))) (node (node (lf 94567463469188) (lf 107215269593152) (lf 94567463469188) (lf 94567463469188)) (node (lf 16510238870) (lf 139650460008568) (lf 16510238870) (lf 16510238870)) (node (lf 1728667) (lf 639585917098639368) (lf 1728667) (lf 1728667)) (lf 1157564758318907584)) (node (node (lf 15944596496403) (lf 837764098891808792) (lf 15944596496403) (lf 15944596496403)) (node (lf 46734412128261) (lf 950352989259120652) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 765688905688498188) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 10551960982613777399830) (lf 131953878499356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100948774286038799349235726) (lf 129757338665068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929871) (lf 765702107344224292) (lf 62129856929871) (lf 62129856929871)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 954876376337989660) (lf 123708011454617) (lf 123708011454617)) (node (lf 53331750412305) (lf 140751649669156) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 104464342564920) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268778631) (lf 878307491057238046) (lf 10268778631) (lf 10268778631)) (node (lf 95119165653132) (lf 94566053675052) (lf 95119165653132) (lf 95119165653132)) (node (lf 2023635) (lf 129756532932664) (lf 2023635) (lf 2023635)) (node (lf 2089211) (lf 140750642249776) (lf 2089211) (lf 2089211))) (node (node (lf 113810124955787) (lf 1080943082922541072) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823350956063) (lf 8265096218100487585864) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 1062924286098276360) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 10268893331) (lf 864774696439644184) (lf 10268893331) (lf 10268893331)) (node (lf 13893165191) (lf 950352989393338382) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 140746884055052) (lf 16577798375) (lf 16577798375)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666786) (lf 774706005379743774) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 123709085573265) (lf 122606955397162) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363565) (lf 1099005863165591656) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2885787659) (lf 109963645616163) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381414416) (lf 1144019870951653440) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8120901705) (lf 140751649931332) (lf 8120901705) (lf 8120901705)) (node (lf 1153058959936815324) (lf 140750642249784) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 44533509398537) (lf 1080966174814896144) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325179) (lf 1004384089891045384) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005191840) (lf 6272559594774731063308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522841)) (node (node (lf 10330573028832560988180) (lf 9371900836136794882072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128107668971721) (lf 950352989795991572) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 936836692953399310) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 102264782217240) (lf 11074183301) (lf 11074183301)) (node (lf 1900680) (lf 8855301933377975222302) (lf 1900680) (lf 1900680)) (node (lf 1728707) (lf 14965735472) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 8707745998485074772004) (lf 8255332403) (lf 8255332403))) (node (node (lf 24740957921293) (lf 12483231811) (lf 24740957921293) (lf 24740957921293)) (node (lf 12013838485) (lf 1080977172749746254) (lf 12013838485) (lf 12013838485)) (node (lf 614427) (lf 140753327775852) (lf 614427) (lf 614427)) (lf 9445881521099197104318)) (node (node (lf 936836693155233932) (lf 9371954874934276915216) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 140750441922720) (lf 1062972116733624328) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892547) (lf 140748226920460) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 2080595979) (lf 900814488306286620) (lf 2080595979) (lf 2080595979)) (node (lf 1053955576127045770) (lf 116009483894820) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429734148749317144620) (lf 855765297221992468) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473751))) (node (node (node (lf 1122313) (lf 107215269134364) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1144016571477245996) (lf 26941055131661) (lf 26941055131661)) (node (lf 729159) (lf 17181696048) (lf 729159) (lf 729159)) (node (lf 2023667) (lf 8707908131370195288106) (lf 2023667) (lf 2023667))) (node (node (lf 17043571204103) (lf 1144024269602144328) (lf 17043571204103) (lf 17043571204103)) (node (lf 171528109367320) (lf 927847081589702720) (lf 171528109367320) (lf 171528109367320)) (node (lf 9224371956932425629850) (lf 738678308946083848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3219847)) (node (node (lf 46731190542357) (lf 7600833261072361553944) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853765) (lf 116007872430092) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560054939110678544396) (lf 6778560549) (lf 6778560549)) (lf 3326257)) (node (node (lf 88521357615247) (lf 927847081589604380) (lf 88521357615247) (lf 88521357615247)) (node (lf 131405666967695) (lf 17181696160) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 1044925284241702948) (lf 69826438324303) (lf 69826438324303)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079192) (lf 1080980466318344220) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535388905489) (lf 116010422517798) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946225) (lf 129753110380600) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731907717) (lf 107214867365932) (lf 9731907717) (lf 9731907717)) (node (lf 12819193999) (lf 954857687056285740) (lf 12819193999) (lf 12819193999)) (node (lf 1826967) (lf 17181696056) (lf 1826967) (lf 1826967)) (node (lf 17114816755) (lf 140751447654448) (lf 17114816755) (lf 17114816755))) (node (node (lf 13892837519) (lf 7084261372214724771856) (lf 13892837519) (lf 13892837519)) (node (lf 12953575611) (lf 1008919572671742028) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 7674701293364533772296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)) (node (node (lf 10671546515) (lf 9371810764144247308312) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874309) (lf 116008006647822) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 8560226075896518934540) (lf 66528037642343) (lf 66528037642343)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 1351813) (lf 102265185206302) (lf 1351813) (lf 1351813)) (node (lf 132505178546321) (lf 1004410480452206634) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 765702099828031524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476770955) (lf 13087752268) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1008916280176803912) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1071972723750453328) (lf 14564368585) (lf 14564368585)) (node (lf 137455329968348) (lf 1153035866970128452) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 79724190736521) (lf 864770298393133072) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325151) (lf 122604673613832) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 1153002877862707212) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 119307817394325) (lf 1080947481506611224) (lf 119307817394325) (lf 119307817394325)) (node (lf 8560226109437932765320) (lf 950357387842568212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 936826793187737614) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 1342130966025822242) (lf 8855392005370522796062) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 64327403610181) (lf 122608700391472) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 107756703318054) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 80999653353768227677749252) (lf 139650460008515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11946721428) (lf 1080980471284629588) (lf 11946721428) (lf 11946721428)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (lf 17249067233)) (node (node (lf 3422724115) (lf 900803493189877784) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 1004380791624548364) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 7231862344203410636812) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 12550627475) (lf 94566053412892) (lf 12550627475) (lf 12550627475)) (node (lf 59928551661581) (lf 122606956314666) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177963) (lf 936830091722686484) (lf 16175177963) (lf 16175177963)) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 116559171977244) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315234859) (lf 7822284272944942678060) (lf 7315234859) (lf 7315234859)) (node (lf 778311) (lf 950373882530496562) (lf 778311) (lf 778311)) (node (lf 66528440393833) (lf 1062947375842476080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 43432789794823) (lf 684626310076760080) (lf 43432789794823) (lf 43432789794823)) (node (lf 138001528610987) (lf 7822347334334842257472) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321693) (lf 936836692550746120) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 14295408787) (lf 774702706844860440) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 1004417075508805644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 76969572433932) (lf 15638241445) (lf 15638241445)) (lf 3227961)) (node (node (lf 8191210140627843104918) (lf 109956263641116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8781650092566125297806) (lf 116009482977316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 114359947362342) (lf 16175194347) (lf 16175194347)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 1144046255204073500) (lf 303139) (lf 303139)) (node (lf 62128917192777) (lf 122609505796134) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1062953976402378814) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13490004101) (lf 878307491996762156) (lf 13490004101) (lf 13490004101)) (node (lf 12752076942) (lf 1144008871808794668) (lf 12752076942) (lf 12752076942)) (node (lf 9076798002143725928598) (lf 1098994320306765886) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 140753326932016) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854093) (lf 7379472327789397770256) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953575583) (lf 8855446074954330406990) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 8781587002582412951560) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522833)) (node (node (lf 1237127) (lf 1080947480969445400) (lf 1237127) (lf 1237127)) (node (lf 99135754527527676485877828) (lf 1044957718626762766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 1153035863212032012) (lf 132506789404873) (lf 132506789404873)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 102265521307664) (lf 4630814725) (lf 4630814725)) (node (lf 161630826807302) (lf 1080966175754420254) (lf 161630826807302) (lf 161630826807302)) (node (lf 1080978823360086160) (lf 1062965521945559082) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 90163711967268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624270987) (lf 123157785895008) (lf 13624270987) (lf 13624270987)) (node (lf 1378164161560985618) (lf 113262180548684) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 14564270233) (lf 140751447679056) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 1153052360450097232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 114909770817679) (lf 8855337954478412857360) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362592305) (lf 950357387037261832) (lf 4362592305) (lf 4362592305)) (node (lf 942187) (lf 87970325856268) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 972861642219094152) (lf 900806791724777500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663051) (lf 950373880517230612) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1153035863346249742) (lf 16846282987) (lf 16846282987)) (lf 3539279))) (node (node (node (lf 2617368583) (lf 107212585238552) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 864793394579767340) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632852) (lf 127557509644336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007283) (lf 1044928579018031146) (lf 2007283) (lf 2007283))) (node (node (lf 774698310208405636) (lf 954870336271843392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16375906452) (lf 123157785542752) (lf 16375906452) (lf 16375906452)) (node (lf 2056415) (lf 7674476113383164837896) (lf 2056415) (lf 2056415)) (lf 17248952545)) (node (node (lf 12013707411) (lf 1143997876691763224) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 122606285062156) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 10478164980977407000588) (lf 12482871324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114897932) (lf 14966587448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676909) (lf 8781587009179482718228) (lf 15906676909) (lf 15906676909)) (lf 3473761))) (node (node (node (lf 9739988966106397196292) (lf 131952334995484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 9371810775139363586092) (lf 3020201997) (lf 3020201997)) (node (lf 974871) (lf 140751649783858) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 130849266139184) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 113809185431691) (lf 8855121781696298680336) (lf 113809185431691) (lf 113809185431691)) (node (lf 1126004372998013082) (lf 8855392024062220468288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 8707601867903835865096) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 14295408773) (lf 102264782553112) (lf 14295408773) (lf 14295408773)) (node (lf 6912811079) (lf 1098994316951322636) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 1044912086343614476) (lf 16443547845) (lf 16443547845)) (lf 3244349)) (node (node (lf 88521357598865) (lf 109959216431132) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535523156041) (lf 1004407181514620964) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 97867272699952) (lf 16175194319) (lf 16175194319)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 131948912148508) (lf 123708011454623) (lf 123708011454623)) (node (lf 62127843434569) (lf 1062972118612672548) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 127554087092272) (lf 17114718439) (lf 17114718439))) (node (node (lf 84122371432583) (lf 102265184870430) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 900814491527741484) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023641) (lf 116012436029496) (lf 2023641) (lf 2023641)) (node (lf 8523833459) (lf 140750239547440) (lf 8523833459) (lf 8523833459))) (node (node (lf 113810124972175) (lf 900799095143366672) (lf 113810124972175) (lf 113810124972175)) (node (lf 21206925356) (lf 1080973869248512072) (lf 21206925356) (lf 21206925356)) (node (lf 1040479) (lf 7674611221371986198536) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 1677910023) (lf 102264782913560) (lf 1677910023) (lf 1677910023)) (node (lf 15503794375) (lf 116009215311886) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 936825693676175372) (lf 7047274535) (lf 7047274535)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3277179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7600833264370896437278) (lf 1400995) (lf 1400995)) (node (lf 132505178595529) (lf 17181597734) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 1044949473497514064) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7379382255801213173892) (lf 1144021519279570988) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446957) (lf 1008911882130292800) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 1071972722945146948) (lf 6510288969) (lf 6510288969)) (node (lf 17248985309) (lf 1062957271447273528) (lf 17248985309) (lf 17248985309))) (node (node (lf 26939175837705) (lf 102264245682192) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819325087) (lf 1144030862041350228) (lf 12819325087) (lf 12819325087)) (node (lf 141302345375905) (lf 7674485122781442850828) (lf 141302345375905) (lf 141302345375905)) (lf 3424537)) (node (node (lf 31337759285257) (lf 8265096191712208519192) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107132035269) (lf 116009215361044) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 1153052355886694412) (lf 15638241481) (lf 15638241481)) (lf 3539273))) (node (node (node (lf 10000375941) (lf 107212584484888) (lf 10000375941) (lf 10000375941)) (node (lf 1343624) (lf 7600923336363444011038) (lf 1343624) (lf 1343624)) (node (lf 942163) (lf 140751649718314) (lf 942163) (lf 942163)) (node (lf 1153054011597586640) (lf 1098968476816900132) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 15944059559947) (lf 131954483085424) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308986035) (lf 139650460008524) (lf 16308986035) (lf 16308986035)) (node (lf 1007699) (lf 1071986467847127148) (lf 1007699) (lf 1007699)) (lf 141304358953151)) (node (node (lf 720655664502898824) (lf 8855364976076177129488) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 17181450430) (lf 1004417075240370184) (lf 17181450430) (lf 17181450430)) (node (lf 1876163) (lf 1062937482385784844) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 1946378259) (lf 1080950779503951900) (lf 1946378259) (lf 1946378259)) (node (lf 15772278987) (lf 1071972719723921428) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 94562496643100) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 1008908582655885356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406036) (lf 134154579509296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 1153029268155433002) (lf 8523817079) (lf 8523817079))) (node (node (lf 94567664820356) (lf 1144021520621748288) (lf 94567664820356) (lf 94567664820356)) (node (lf 16510337174) (lf 900825483691229248) (lf 16510337174) (lf 16510337174)) (node (lf 2056395) (lf 7674485120582419595272) (lf 2056395) (lf 2056395)) (lf 3162371)) (node (node (lf 46730922074131) (lf 7084324427007554584600) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681079912863791333380) (lf 1004396184787566604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 765688906225369100) (lf 7315693605) (lf 7315693605)) (lf 3211569)) (node (node (lf 10551960982613777399822) (lf 12483231772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929465358) (lf 130856850292846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574823) (lf 90170691289124) (lf 69826572574823) (lf 69826572574823)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 1008919572671741980) (lf 123708011454609) (lf 123708011454609)) (node (lf 62127843434513) (lf 140752454975524) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 107762877497400) (lf 1974385) (lf 1974385))) (node (node (lf 110511187370119) (lf 89620801486878) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303844) (lf 1144008871808434220) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728663) (lf 130856044576824) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 1044949469739221040) (lf 2056435) (lf 2056435))) (node (node (lf 13892706443) (lf 79172890492944) (lf 13892706443) (lf 13892706443)) (node (lf 174826644299806) (lf 9371900862525073948744) (lf 174826644299806) (lf 174826644299806)) (node (lf 2089183) (lf 140746615554056) (lf 2089183) (lf 2089183)) (lf 3293453)) (node (node (lf 10671562903) (lf 7600923333064909127704) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 116008006582286) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7674728317161321299980) (lf 15638257863) (lf 15638257863)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9371720695450234617886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132505178595473) (lf 116009885696042) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 140753058922600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885804043) (lf 109963646361672) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154988) (lf 109963645648968) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5973286937) (lf 1044951125986181200) (lf 5973286937) (lf 5973286937)) (node (lf 140754267570412) (lf 140751447654456) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10035389073414974177288) (lf 102264246042640) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 140200551866527) (lf 116009215262728) (lf 140200551866527) (lf 140200551866527)) (node (lf 9445746397716005126304) (lf 666609713886167052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375389)) (node (node (lf 10330573028832560988168) (lf 8855446045267516456984) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107132035209) (lf 1004396185324437524) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 1044923084010487822) (lf 7315742763) (lf 7315742763)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 102265521373208) (lf 13221666949) (lf 13221666949)) (node (lf 15570600072) (lf 9371846796239801221150) (lf 15570600072) (lf 15570600072)) (node (lf 1990867) (lf 116011227922480) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 8707800041680603316260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 13087752312) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443138213) (lf 113262180892750) (lf 16443138213) (lf 16443138213)) (node (lf 1007643) (lf 140753327874156) (lf 1007643) (lf 1007643)) (lf 9445881518900173848766)) (node (node (lf 936836693155233928) (lf 711652306021744664) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 17181450400) (lf 1071972718918615048) (lf 17181450400) (lf 17181450400)) (node (lf 1892515) (lf 6272631652368769122316) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 10671579283) (lf 94563100622876) (lf 10671579283) (lf 10671579283)) (node (lf 42336231399437) (lf 122606553661476) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 936830091722620948) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 109955994902556) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416811) (lf 7379562415175108132908) (lf 59926672416811) (lf 59926672416811)) (node (lf 974937) (lf 116010422566962) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 1153049059365027882) (lf 17114783975) (lf 17114783975))) (node (node (lf 43431850270727) (lf 123158389325900) (lf 43431850270727) (lf 43431850270727)) (node (lf 171531867521081) (lf 954868679756578880) (lf 171531867521081) (lf 171531867521081)) (node (lf 1810525) (lf 87970057420808) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 46731190509573) (lf 7822194189957278826520) (lf 46731190509573) (lf 46731190509573)) (node (lf 1026937276696404162) (lf 950367282910494732) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 105014166282395) (lf 954868679756480540) (lf 105014166282395) (lf 105014166282395)) (node (lf 113813078204559) (lf 122606552662052) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438291535) (lf 1062939682751217700) (lf 69826438291535) (lf 69826438291535)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079184) (lf 116556286296092) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62128917192781) (lf 14160429094) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 17181179960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110510650499205) (lf 864785690750451747) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583339) (lf 8855446056262632734764) (lf 16040583339) (lf 16040583339)) (node (lf 2023623) (lf 950367286265937982) (lf 2023623) (lf 2023623)) (node (lf 17114816747) (lf 1062977062656868400) (lf 17114816747) (lf 17114816747))) (node (node (lf 7600770206283894702214) (lf 9371657637358869921808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115691405471) (lf 1080977167783411788) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 7674728314962298044424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408145)) (node (node (lf 1237139) (lf 7822320290746845429784) (lf 1237139) (lf 1237139)) (node (lf 44535120437257) (lf 122605076414478) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 8707800028486463782924) (lf 66527500738633) (lf 66527500738633)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 1876133) (lf 927843788423544862) (lf 1876133) (lf 1876133)) (node (lf 132506252353681) (lf 1004417077522071594) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 7674611236765148987428) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 113262785413198) (lf 13624254603) (lf 13624254603)) (node (lf 168228701880338) (lf 1080973874214862920) (lf 168228701880338) (lf 168228701880338)) (node (lf 14564368537) (lf 1071979320820219984) (lf 14564368537) (lf 14564368537)) (node (lf 140753864851676) (lf 1153049061109858372) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 88520417992845) (lf 8855301925681393827856) (lf 88520417992845) (lf 88520417992845)) (node (lf 17114325151) (lf 950352988990685192) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 738678309214519308) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 720660063086346376) (lf 9372026936926361485336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8560262138234951729288) (lf 116008409301012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1062927584633159694) (lf 16846266603) (lf 16846266603)) (lf 3440975))) (node (node (node (lf 1006706695) (lf 900827138058944536) (lf 1006706695) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 954849990474891294) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135043605) (lf 114354779979824) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675405039932162148) (lf 93462246850602) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 81000833945388945089052676) (lf 139651064479870) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16376021156) (lf 116560715776084) (lf 16376021156) (lf 16376021156)) (node (lf 1810635) (lf 720652915320127496) (lf 1810635) (lf 1810635)) (lf 17249067201)) (node (node (lf 3422740499) (lf 83567984214040) (lf 3422740499) (lf 3422740499)) (node (lf 1614019) (lf 950340894631034892) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 7674584201973245181964) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 12550627467) (lf 1144008871808172060) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114947140) (lf 14161281072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 1071938082557067284) (lf 15906726061) (lf 15906726061)) (lf 3375457))) (node (node (node (lf 40133315338245) (lf 116561319460892) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288703013) (lf 8265006130714777223212) (lf 3288703013) (lf 3288703013)) (node (lf 778263) (lf 1044951123972915250) (lf 778263) (lf 778263)) (node (lf 66528440393785) (lf 107756703383600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9961593089371192508422) (lf 6346364587667236257808) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855786745484361882) (lf 8265069192104676802624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 140748226887688) (lf 6241820749) (lf 6241820749)) (lf 3318163)) (node (node (lf 10268876933) (lf 9371720692151699734552) (lf 10268876933) (lf 10268876933)) (node (lf 1026937276495052932) (lf 1044957718492545036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 855760899175481356) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 8191210140627843104910) (lf 927851479636181020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8781650092566125265038) (lf 122606552743972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 93469226172458) (lf 16175194343) (lf 16175194343)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 837764099294461982) (lf 319523) (lf 319523)) (node (lf 53331750363153) (lf 127558314950694) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 140750240350270) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268844169) (lf 927848737165393964) (lf 10268844169) (lf 10268844169)) (node (lf 15973466282) (lf 900825491073204288) (lf 15973466282) (lf 15973466282)) (node (lf 6510288981) (lf 140752455188542) (lf 6510288981) (lf 6510288981)) (node (lf 17249034485) (lf 140753461166128) (lf 17249034485) (lf 17249034485))) (node (node (lf 44531361898509) (lf 774698305845559312) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114341567) (lf 1008922872817385556) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 9002947931467330224136) (lf 123709890896033) (lf 123709890896033)) (lf 3391763)) (node (node (lf 1253401) (lf 1143997876692156440) (lf 1253401) (lf 1253401)) (node (lf 99135164195684672269221896) (lf 1062965520066510862) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 8707908114877520871436) (lf 16175145191) (lf 16175145191)) (lf 3375433))) (node (node (node (lf 9463472261) (lf 107214867136528) (lf 9463472261) (lf 9463472261)) (node (lf 161635054706722) (lf 102265185566750) (lf 161635054706722) (lf 161635054706722)) (node (lf 1080987069898670224) (lf 1071972721200316458) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731837160) (lf 882795691481890852) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476885643) (lf 123158390063200) (lf 11476885643) (lf 11476885643)) (node (lf 1532083) (lf 116560715481164) (lf 1532083) (lf 1532083)) (node (lf 761931) (lf 140751650029648) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 1153055658985029712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520417976457) (lf 927820693310636048) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543153) (lf 116007603994632) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 801728703997820940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 972865490711134344) (lf 86866519113756) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5302231115) (lf 1044951121959649300) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 87970862727188) (lf 16040943819) (lf 16040943819)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 1144003925751349272) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 900822191598796844) (lf 15772000427) (lf 15772000427)) (node (lf 119311307415701) (lf 127558314950704) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547861) (lf 1062942977795948586) (lf 16443547861) (lf 16443547861))) (node (node (lf 79174300680324) (lf 1008911880586788928) (lf 79174300680324) (lf 79174300680324)) (node (lf 12752142486) (lf 1144037463137697888) (lf 12752142486) (lf 12752142486)) (node (lf 1826971) (lf 8707493781512778776584) (lf 1826971) (lf 1826971)) (lf 17248952513)) (node (node (lf 12013756563) (lf 6346391613663047041048) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 950349690724188172) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1153011673955860492) (lf 7315726437) (lf 7315726437)) (lf 3260715)) (node (node (lf 1302559) (lf 113262180548636) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 114359947386960) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152620) (lf 1153035863748902932) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 131954482479132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 900814488574951468) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038938879508502) (lf 116011227922488) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466033208) (lf 17180327984) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87420906365063) (lf 9371630615761105649680) (lf 87420906365063) (lf 87420906365063)) (node (lf 1126002723126591642) (lf 954868682172563520) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 74770012225544) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 927843788020891672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4899528711) (lf 1099000914021089292) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 1062926485121531916) (lf 16443547813) (lf 16443547813)) (lf 3277117)) (node (node (lf 106113677910169) (lf 1144024264971190300) (lf 106113677910169) (lf 106113677910169)) (node (lf 53331750412365) (lf 950373881590972452) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 10737877040) (lf 140203773485263) (lf 140203773485263)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 8053686300) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535523123217) (lf 1071972720797663268) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 129753110380592) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907719) (lf 102265521422366) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 9371846803936382615596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777815) (lf 122609505796152) (lf 1777815) (lf 1777815)) (node (lf 8523833451) (lf 936856480001851440) (lf 8523833451) (lf 8523833451))) (node (node (lf 13892722831) (lf 79169937702928) (lf 13892722831) (lf 13892722831)) (node (lf 173727132516380) (lf 8265069196502723313736) (lf 173727132516380) (lf 173727132516380)) (node (lf 778271) (lf 1153014972222357512) (lf 778271) (lf 778271)) (lf 3326217)) (node (node (lf 2080563219) (lf 1144016570135068696) (lf 2080563219) (lf 2080563219)) (node (lf 13490512007) (lf 122606285078542) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 1062926485121597452) (lf 7449927719) (lf 7449927719)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7822194193255813709854) (lf 1466531) (lf 1466531)) (node (lf 114912858284177) (lf 17181696038) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312604388730732592) (lf 140751448309840) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1138699) (lf 105565599850560) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 1080969476168351808) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120967257) (lf 1098994320709419076) (lf 8120967257) (lf 8120967257)) (node (lf 17248919773) (lf 1071964470836232248) (lf 17248919773) (lf 17248919773))) (node (node (lf 44531361882121) (lf 954865385248292880) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325179) (lf 1004380791356112904) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005191888) (lf 1152999579327774732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473689)) (node (node (lf 10330428896601853558792) (lf 8855392002071987912728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 114912455598217) (lf 950349691261059092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 1153055654421626892) (lf 16175145161) (lf 16175145161)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 734173610880778264) (lf 11074117765) (lf 11074117765)) (node (lf 1900708) (lf 7822284265248361283614) (lf 1900708) (lf 1900708)) (node (lf 679955) (lf 116010422517808) (lf 679955) (lf 679955)) (node (lf 8255348851) (lf 140748494602276) (lf 8255348851) (lf 8255348851))) (node (node (lf 42333143932939) (lf 12483231779) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550824083) (lf 954876383183142990) (lf 12550824083) (lf 12550824083)) (node (lf 679963) (lf 1071986468652433516) (lf 679963) (lf 679963)) (lf 9445881521099734106334)) (node (node (lf 7674566190327676371080) (lf 8855446040869469945872) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 140750441922720) (lf 1044957718224109576) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876131) (lf 1071944681640542220) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 1946378251) (lf 102266124468252) (lf 1946378251) (lf 1946378251)) (node (lf 13893197963) (lf 1098994317488193556) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 765693303735009300) (lf 62129722712141) (lf 62129722712141)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 12483584028) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1080966176693944364) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 134155384815664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800691) (lf 8707800044979138199594) (lf 8523800691) (lf 8523800691))) (node (node (lf 1171471) (lf 954873085252239432) (lf 1171471) (lf 1171471)) (node (lf 135252682358934) (lf 8265042170506912530496) (lf 135252682358934) (lf 135252682358934)) (node (lf 1663131) (lf 1152999579059339272) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 46731190509587) (lf 7379472332187444281368) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681115941660810297348) (lf 116007872364556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 7231889365801174908940) (lf 7852564549) (lf 7852564549)) (lf 3244337)) (node (node (lf 10551960982613777367054) (lf 139650460008476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100949364644900102929432590) (lf 134155385176180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856897103) (lf 882795697656070180) (lf 62129856897103) (lf 62129856897103)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 113257751363612) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 53331750395977) (lf 116009885581350) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 114359947362360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004103) (lf 102266124468259) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303820) (lf 8265096202707324796972) (lf 129753983303820) (lf 129753983303820)) (node (lf 1827015) (lf 130856849883192) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 1062963868517138480) (lf 2056427) (lf 2056427))) (node (node (lf 10671480967) (lf 1143993478645252112) (lf 10671480967) (lf 10671480967)) (node (lf 174830805057599) (lf 8855446071655795523656) (lf 174830805057599) (lf 174830805057599)) (node (lf 1826975) (lf 7674647250169005228040) (lf 1826975) (lf 1826975)) (lf 3162383)) (node (node (lf 10268893319) (lf 7822284261949826400280) (lf 10268893319) (lf 10268893319)) (node (lf 40136939708425) (lf 122605076348942) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365787996358) (lf 8707745985290935238668) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 864793393640243230) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 132506252353737) (lf 122606955462698) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 140753327358060) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722763) (lf 109963645616195) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660481040) (lf 927851486883987528) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8120901657) (lf 1062965524495695952) (lf 8120901657) (lf 8120901657)) (node (lf 140754267570396) (lf 1153029269497610302) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 10035389090457605750796) (lf 1144016569598197776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564831) (lf 1004392885984198664) (lf 1564831) (lf 1564831)) (node (lf 9445746397715736690848) (lf 7674512144379207122956) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391773)) (node (node (lf 10330573028832560971784) (lf 1008889887468552216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8560262142083443769540) (lf 116008409235476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 140748226936846) (lf 8255299691) (lf 8255299691)) (lf 3539277))) (node (node (node (lf 13221798021) (lf 102264782479384) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9371873817837565493278) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 122608297689136) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 1153035864822644772) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 139650460008483) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443138197) (lf 1144027567533047886) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608356753915930) (lf 140753461993582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 936836693155217544) (lf 774702701744455704) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1597507) (lf 1071979315988381704) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 738667307924226060) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 10671579275) (lf 954857684640038940) (lf 10671579275) (lf 10671579275)) (node (lf 44535388872717) (lf 14966587430) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1062930883168043028) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359067))) (node (node (node (lf 40133315338247) (lf 109964249595932) (lf 40133315338247) (lf 40133315338247)) (node (lf 3020251173) (lf 864785691555921964) (lf 3020251173) (lf 3020251173)) (node (lf 729111) (lf 950363986925699122) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 9003074050948594499626) (lf 2089207) (lf 2089207))) (node (node (lf 43432789811215) (lf 131954482479180) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911276715) (lf 1008911876090331200) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 87970057486344) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 10182981046450943836164) (lf 8264916047727113371672) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 954873085387358340) (lf 936825693877698572) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 9002776796880513089548) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 105014166282383) (lf 1008911876090232860) (lf 105014166282383) (lf 105014166282383)) (node (lf 8781650092566125297862) (lf 950352990869733412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 10737811494) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624741008) (lf 1144030862041055260) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 53331750395921) (lf 14965735462) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 936853186835775550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268778629) (lf 864785697394393132) (lf 10268778629) (lf 10268778629)) (node (lf 16040419471) (lf 1008900882584829996) (lf 16040419471) (lf 16040419471)) (node (lf 1630359) (lf 950373883335802942) (lf 1630359) (lf 1630359)) (node (lf 17114816699) (lf 140753058463792) (lf 17114816699) (lf 17114816699))) (node (node (lf 1187857) (lf 837764098354937872) (lf 1187857) (lf 1187857)) (node (lf 140200686117051) (lf 1080987063388209228) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 8707745983091911983112) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440913)) (node (node (lf 10671546503) (lf 8265042148516679974936) (lf 10671546503) (lf 10671546503)) (node (lf 57729259970569) (lf 1004407180038225934) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 8781587004781436207116) (lf 66528037642313) (lf 66528037642313)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 13087752227) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 954865386187816990) (lf 11611185285) (lf 11611185285)) (node (lf 1080987069898670280) (lf 1044951123436044330) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 8707628904894762926116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403045515) (lf 116560716128340) (lf 10403045515) (lf 10403045515)) (node (lf 168232929878050) (lf 109963646009416) (lf 168232929878050) (lf 168232929878050)) (node (lf 15101272265) (lf 1098992666072997968) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 1153052359644790852) (lf 2089087) (lf 2089087))) (node (node (lf 114908697059469) (lf 900799095412162576) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581121) (lf 1004396184519131144) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 87970325774348) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 7969714099905612644488) (lf 774706000279355420) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262142083443769480) (lf 950367283447365652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 140747018207246) (lf 15906726091) (lf 15906726091)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 1080953530968047640) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 8855446048566051340318) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726248130400632900) (lf 116012436029488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675403390463279188) (lf 882798990016774186) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 95117487743115) (lf 900827140743299136) (lf 95117487743115) (lf 95117487743115)) (node (lf 16376021140) (lf 1144030866067931220) (lf 16376021140) (lf 16376021140)) (node (lf 2056413) (lf 6272523563778688778248) (lf 2056413) (lf 2056413)) (lf 141304358904033)) (node (node (lf 82814444134824463330082835) (lf 927825091356753944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1630403) (lf 116009215295500) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8560027917512914272268) (lf 1597603) (lf 1597603)) (lf 3162411)) (node (node (lf 837756402512576650) (lf 105565599039516) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100344237589254090412032012) (lf 14966587440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 1153029266679037972) (lf 16175177957) (lf 16175177957)) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 123156241842204) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288702989) (lf 8855301941074556616748) (lf 3288702989) (lf 3288702989)) (node (lf 974919) (lf 1062965522482430002) (lf 974919) (lf 974919)) (node (lf 66528440295481) (lf 114354578456624) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87420906365067) (lf 837753103238496272) (lf 87420906365067) (lf 87420906365067)) (node (lf 1126004372998078634) (lf 8855365002464456196160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 738665108900970504) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 117108257235077) (lf 864793393237590040) (lf 117108257235077) (lf 117108257235077)) (node (lf 1630279) (lf 1062965519932293132) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 882782497342357516) (lf 15906676933) (lf 15906676933)) (lf 3178813)) (node (node (lf 8191210140627843072142) (lf 954873077803057180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8781650092016033906830) (lf 122606552809508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 1062942981286101034) (lf 140203907735759) (lf 140203907735759)) (lf 3260783)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 7084324430306089467934) (lf 352291) (lf 352291)) (node (lf 62127843385361) (lf 129757338239014) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 936856485370658884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 110511187435657) (lf 1008913530458210348) (lf 110511187435657) (lf 110511187435657)) (node (lf 15973302414) (lf 105565599137856) (lf 15973302414) (lf 15973302414)) (node (lf 5973385289) (lf 950373883738456132) (lf 5973385289) (lf 5973385289)) (node (lf 17249034477) (lf 140753863868464) (lf 17249034477) (lf 17249034477))) (node (node (lf 26939175854089) (lf 8855211853688846254096) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953575583) (lf 9371954912317672259668) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 720654015100207116) (lf 141302345474209) (lf 141302345474209)) (lf 3293461)) (node (node (lf 13745439023113) (lf 8855364980474223640600) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135754527527676485877768) (lf 1062972117136277518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 1153049057351761932) (lf 15638257865) (lf 15638257865)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 878307490117713936) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368157466630) (lf 1144016570537721886) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8855446076609906933904) (lf 1071979318270083114) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 936838887815643172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624500363) (lf 131953878499363) (lf 13624500363) (lf 13624500363)) (node (lf 1466515) (lf 123157785346124) (lf 1466515) (lf 1466515)) (node (lf 1007709) (lf 1062977070374420584) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 1153052362060709992) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 114908697043081) (lf 1008885487811264528) (lf 114908697043081) (lf 114908697043081)) (node (lf 1441187619047669808) (lf 1004407179635572744) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 87970325921804) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 972865490711117960) (lf 927828389891653660) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7181279307) (lf 1044957719029415956) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 882793497827508244) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 1144021517937393688) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 102266124730412) (lf 12550758539) (lf 12550758539)) (node (lf 134704470204565) (lf 129756532932656) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007269) (lf 1098971775351783466) (lf 2007269) (lf 2007269))) (node (node (lf 774698310208405636) (lf 1008913531800387648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16510337202) (lf 131953878564976) (lf 16510337202) (lf 16510337202)) (node (lf 1728715) (lf 1152998479547695112) (lf 1728715) (lf 1728715)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 837756402310299672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734143692805) (lf 1004392886252634124) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 765688905285812236) (lf 7047258181) (lf 7047258181)) (lf 3309867)) (node (node (lf 34636696838159) (lf 116560715481116) (lf 34636696838159) (lf 34636696838159)) (node (lf 61028197523471) (lf 116012436684880) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1153049057888632852) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 13087211548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 7600959372857044434988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777875) (lf 122608297689144) (lf 1777875) (lf 1777875)) (node (lf 13872496543862660726840) (lf 882809985133166640) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956871) (lf 711647907975233552) (lf 9731956871) (lf 9731956871)) (node (lf 9224227823600260169882) (lf 8855446067257749012544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 936823494652772360) (lf 1810645) (lf 1810645)) (lf 3178761)) (node (node (lf 1237015) (lf 954865385785163800) (lf 1237015) (lf 1237015)) (node (lf 6912860231) (lf 140751649472524) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 1071933684510490636) (lf 15369543845) (lf 15369543845)) (lf 3211583)) (node (node (lf 123705863954585) (lf 113254932774940) (lf 123705863954585) (lf 123705863954585)) (node (lf 62127843434573) (lf 1004417077119418404) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718443) (lf 104464342564912) (lf 17114718443) (lf 17114718443)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p27146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a3e0c8190f813dbe27b8f6d8886127422d8ef51d9d3dae22d81ab1ed31efc41387229ecf078c23d86bc9ecb1efc41387389ec706440dc473f8fbe1cfa397c8270e5d3d863ee87df10393d7e39b882b0f093d760c8866f05c13d3639b882b0e593d2e0c68ed2879307541e484ea9e33142478c422d807608b27a4c2e9095e06b279dc3c71dc91d3e3a788210dfd342634b8d058cde1b2267fc04501c533e612e855899cb2074394c7df0e511d5e05980da847b15b42ee422999fe3424114874310421d5c3a782b919f2086c7a4823d0476341429b8ce49a13342415c827519f134662dc80b3050e09923acc2ab1e761d123a3c5871e95039605e84ea81c3038400780e48a633d343a343758b620952114c2b919f2086c114423f80b6086c1ba823f0a6214dc1158f4504a90dd610d874f0ea2208441187430eb208ac2998254845308ac68982290aca34741ba8d188efb1fe43be4f5b8d161aba12ac0ad04a93d5e27d84649e97086c11e4f479d8e038a7a2cf250e851e663e987989e873ce43a14f31870a0eda795c58b0ab13bee3078d0e9a2b183c7a24ce9870e00921b3c35108aa0d9a1bac575057233e4013803b006e3454674835508be0dd2689c21b0ad208aa687c5ab0b95203e054811b01a51dde2b682488edf12cc24d476d843608a237cc5611d891bbe0268efa8dd71be440746e783aa074c012453b843e0cec795430380a6009215ccf4b19fe341410f8f4706060ae4687823d0ea21bac3ac876f1ea614ec12942b99a22342419e823106060ae47a58cff1a0a3d1c6848233059633a43b68d190b5a344c37387630eee0aac37783068edb092c2b9876d0b6618a468dc2310bb91db611883031a220ae47a58cff1a0a3d1c6848d1b0b621db468986e70ec61ddc155811704660b2c67480db1e85344e10f874f0eae08fc672c00704a91db619e8d088607344429b83028ddf045c0ec80db19b50c0e684833d1e96341410f8f4704a61d5c373877706090ae615c8d0f1e62003c67f8f471a1234441658ce9067a1db43ab86e70ec61ddc15581170dde161c68d830319ca046c0728cda86073d1c68480af0532336c68981d906051bbe6848d110572343c19e8f4b1e8e1db43ab86e70eee0b2c67486ef19fe341478b8ce5015e3d0a3b6c0a71e96341410f8f4704a11bbe15c8d0f014e003c7a58d05043e3d1c3a787510dce1bac403875904aa14cc29d85ad1a3215e416582cd19d234743b686568573029c7a58d05043e3d1c15c87510dd61d6412842b9814e0ae47a58f5685733d2c67f8d05043e3d1c29b853904aa1d643ad86eb0dde1d443b882b904753d5e67f8d05043e08f2798cf571e9633fc682821f047a3d2c682821f0ea21bac3ac8f309eaf029c7a58cff1a0a087c7a38d090a6e16042c382551a361d5c3ac86e70dd634443b1877f067a0ab4155860d1eae346414485b319b6046c672810d0532182c68986b7061d3d5e7a58d05043e3d1c053853704aa33fc3ac86eb0ea2171414780af19ca016c11d46e58dca002a7a5cd091a220cf47a58f569eb3046c1554f578eee3d1c1824f5583a60be27a9c21d056d3d463a788210ec60aaa374c6e900153d3e19d83049e9b20443bd4f4784ce34241348d0504ee3d1c66d4f4b8dce1d3c67f8f49843a08f411d858700b6346c14b8ce49e8f02cc406c04701c51db622884551e823452395c4b308c91bf6410876c86070cec18146f58dfa1caa0b7c65702de1bd44064f458b56160c2e5853d0fde20843f146ad8d5a135c35a4f4399b60764183406780ce126a7a0c35506e93cfe3cb880b8ff2202a79ec5cb055a1fc479dc8230ec91fd637c87f49e7320843a747538dde1d4a3f4c53d0df21fa22dac5b50b6e13aa798c2671e62342279bc74f10421d8a79ac559004a19c4799c19b05c93cc6798825319b616b41448d189e6302ac13582509e5f1d44796c8230eb13cae0ec80ab04e20c0c1288f250eed3ca61aa804f0afe0dc2793c355009e15fc1b9471f843a08f237ac6f50e3d3c9641087569e471d44790c8230edd0ae600482b89e3f121c172470d8fa61c323cac70b10221e5278ec8110e8d3c6e2e180bf04c91f9637787e50a793c6627d84b10a513c5e10f805b047d3c563898f1390561cda788c5890b513c3e12582450ae616a2786c0bf09d53c2e240847f016e02ec2754f09867e205c40c87889e0f206c782c8030f453c0e28484b7086214a2780c509089212c424d4ee78a163b9a0d9c045036612cc0be4c5398a6314424d4eff8b7a182a77ec69b0d3215621dccedd03f2073c01243b38772120c1d94efb86aa117c2bd83748d8b1b1437145bd8b7a16ec2754ef9897606ea77bc4bb03793bd63eb8ef3904e1efa778c4f708b2076c3e088190e613bbe27981db0a2a3bb639788270fad3bae1de83d68f730f1c1fb46fb8df61ee223ac47b08ea1af2774c69104b20bea773c38307e93b961c1850908460fc2771c6970d953b8634886b29dbf0a5c17d42f78e6e20ac39041bf8d7a1cfc3ef8832836b06fc24381b485eb0bdc27482f49dbb064c0e681f89db715bc2d44ed993c20c045324ed785521064066812e9dab17542ed85589da707440f94ed181460ed2767c501093a13bc28b4ecd89e2105c1eb4ecb8a021084254851a9d9312a42894ec7816202d42754ec5843608b2761c04501b9) (q (ReplayFast.packedGroup 6 0x1c163e987048d131fe434447758ff21dd229ec8210a791b9641086e48e1f20843874689904a1a2229ec7e30a791f2e3f3853c899f1f3c26747c98fa2133a23ec7cb08f91c763e6847c8def1f2423e41578e3a055a005c6f700151bc6378800a8ddb1bb4005507b8b0a090610e82408a27140428941e38a0e078a803c4a90a2b140428a46c18a0a1b021b4c4ff06d13f6e36d8fda9fef08347fb4fd58a1a3f527ecc5091fb10dd610f83749dc7143477147b98a161ee21b6c35506d90dce1aa83728c9b1134326415f889e057a296c5090a5914ae284852a8a53142429445278a12149a234c44908d1118e224846288cf112423343cb86b20f2a1b7c35506dd3b0e0588ec286e30d541b843f18a160fc2297c5090a5d0996112826487e7142c1f943ef8a160fba1fac50b07e90fde28583f68d9f143436746c78a1a1b1a365c50d0d9507de28781f683e3143c0f841f38a1e07ca0fac50f03e91b2628686c88d9b14343664fa5864a401a18ec31d1fd119a63348fa49a33089468c4f1b844a3c6a76ec50f1db941e681b8a76a0ef003c08a507583320cbc0fcc50f03f141ce1849062a0e30e1424d506f83c2132c1f1506d8706109c1db4ec9895214040d68fb11d910da6224865d06d141ae3328a7b20d31a2c68250678ba619b235ac5d70cbe1ad27c2c50f1f0941961ad83b0a033115463247df8a12177c2f48a710706108c1f784d50a511e7e3cf8723035211e40c1839f143e107c80c47ad8fbe1eb27b8c3791dd60e747b887a88f7f1efc1cd4f798a023de23d1c80308ee1e8c1cf45178a02145a672c1ad19ca19fa7a5c50903fe3d2a7fec1791ff9418e283818303c541864b8816b1521417e20190428c4b106c312505d8d1e1a342ac47a190321e8282dcfb1034d1e3e2eb905a8e6b1e3c39a501789fa405a7dac4d91f693f6e27e8fdaa0b7174c2ac50218d16408282cc6d11f0f1a2c7c350138d160cd480950578a1213f436d852aa0ab19fc40988299056141441486bc9fa714247e94f8f8a1a17e482a4f878a1a3e3a3b8c8110ee111b67c3846f08da06fa811d02312313f6e28482031fb517de28685f70d8e12540838fca9f43143c1c184271f413f4625a8fd09a0b143c1998d04a0ab0cd436550538f621e7222cc44308b1414628784fd097207fc295504f877a0f62826c5090a56149c825c435041d412627b816b1ed53d7e2838f5e8e6f141c19f87850f1220ac40c8737102e078c823c47b0cfd41163d088190e2d410e1bc839ea0831ec4389500389f2400a81fc2091e0540f6025817ca07713fc537903986ba29ca81bc41514dd1bce00587d30de511861938460a0571a44815503589e6070c7dbc5071f6d40ce15e832305b93f463308fd0a063060c0d5502f8646382a816c0c3029140ae19590129a13143468450298cf6409e32786b2a04b110c0b0845aa04729bc07080cd082e3502810c3092025407e331901d8322126a7aec67f0bd23d7440d47a5819a1e94098871b8f1e1c6a3d8c82b0f61406e3488f8c835f00f406d41a7835e11bc0d350198406246280bc6db1fd93ea628481ff1f51404e2869012a02b0334200812ea0271b442fc86ca9ebb1894400c8031001118615e8f5c86d30da4230472b889213fc330872a9da70c940cc81d10a1e3b4c7de81f89fc3128c7f04fd1889213fc7e850118bd21892807c4251dcd06fe28281bea01b3fd433e500b857a0b72804c17b02e60092803c50f033207440fc500589fe1aca801c0cd03b5400636e83449fff11e40d542df8c9e1ab216ec2dd09320b7a7e4cfc90cf506fe0df81e29fd319bc7f44ffd832212d40dc4fe98a1a1b547f44465889219842324f7b8a1e3dea684c3271a113d7e0f18f5f067d3fee2fc850d0cde1a2c3674ff981ce3e6a7c4c4d909a23e227fbc5090dc23f6a7facef310293fce36e834c9fe3110c1ae84569fdf17fc33647c790561f1c23e466d8cd219b42ac4fed8a1210bc25b85268f1b1e3c3c64feb90621ede40187b69fd31a2c3644fe780f206b27f2c6611fc713fc3574fe182d606aa7efc0e1019a352a7eec4a709e6145a7edc4350a593b7e76f8fa29fb31b7c7e94fd78a1e0cb47694fd58da63f4e27e852a9fa305e42324fcf8956165c33f4fcd857a0b5a289c4a50836144a7e5c42d07e93f2623b839e9f8f0c241a24fc588f206a27e1c07903513f061ae8e1e9f7f143c18a8ed29ef313cc7bc4fbd820608627ddc4d909d21aca7dcc17100493d5e2248f569f6f3de40c187e103c61d063c787409f6b13a43574fb389e612a47bc81ab1f631f64392c8190e493d9e4158f669f5f13f47d6c6910d5d3eae23e872110561f1a7d4c3291e953e9e286832103e613a43644f8b9f161cda7d2c44d0d2619327d1c50d0d2e0cb43674fa1820a0fc27cfc44908c93e76705833d1bfd3e6e06181449f33112423047dd8fbe1f7211ec5b30c5208f27cbc72f0e450bde17b81aa9f2b0e1c24d4f938a1a0cd43644f918bfe18142ac4f8f8bf21b1a7c6c2bd05f13e1e2828f869f1720ac3ea4f678a0a3d9a7c4c19903e53e1e28b87d510563d9e39b88291ecd3e160e780f703e13dae25184431ed51e2e3ee87df0f153e0e41588289f030af41704f7f8232076a7bec7d51d9d3dee19281991da53de625485169eef0e0c1db4f75819a01e466a4f7387421efe3df8f71904e) (ReplayFast.packedGroup 6 0x29c42168a7680ef01dc4e4896514f212bc3c9851d040610c421a842b0a42287c5378a6d14ee29c40e1859706f21114831873b0f420e6c641c35b06ba29cc62ac6611f3120ae2348f2905b511960b08464904f3c743b6479380ee04ec1098fa514b501c67e587d90e4a1e843eb87a90faa1ec427984af113222547f081ab14e605840b481630f2613fc53b8661086610b42348a6d14e229bc1ad807106f23bac1de80c707360f541f086f30fe6146a16cc6f30f9501de4e4896514f212bc03b82d9040613f450f81c303061114831873b0e4a06a40b086eb82d629cc258846485b301dc4e4896514f212bc53a821309e63f2c3ea87d70fb21ec477987a10e4a1bac16c81a908f22024539844909fe320a404c45b0cf20e7c53680a104510b664b28a7914ea1bac4e48fcb0fb21e841098077095e225c44d816102d629cc27f86611f3e11a424184b306b629b41ce83a106f219e45388f291a3a04141f882d9010e024c1e3871d857e0092375c96513923f2c3ec87250f4213cc03b8a79095e3b240d3847902c205ac539866109fe11a4688835b01420e7453640779392259453c84af00ee080c50f85070386060c22e8a730962204436d86d314ee29ec332844520c606fc39d873f098a1bdc41983770d82177c2f48a71020e0fd222ec9650306070c283806b095e110c27b816b03663f8422e8a6d088a418c39c87411de6116422d838f0cea1c7232bc6d32109117622189650306141c27e84af096e149c3698a7b0cca111483187390e763bcc37b845906ee4192222c309212106ce0e1882a81ef1b4c684407780d627244b28a79095e045c44b889b14ea084c28084f31f961f543eb87d90f621ea43d081b314e613fc65d860d0dd6068c330807702f603dc53d8665101229b46e2848308ba11141c8838f06f23ac47598a710c5e04141fa44458f8e209c2228c55196e159c32b4dc59f323ca47d985a30499209e3e3839b0cf232da404c4b30b4e202203bc965034a18340358117104e37342348a6d056201dc3b38f1d0eda3ca46e246eb836629cc27f844912ca272453a8fcb0faa1ec410986eb08f2320e52d850f03a21a447d284eb01ce04141dd83e314e11bae65d81b314e625944e48a751f961f643e787d509e614040358a79095e209c5368c831d5a1b4453d86650cfe0e443e346578cae0ac4375876a997706cc5398965139229d47e587d50a02084c0358a79095e225c44d8a771c9206940d186611d4229b42cb8dd902f603dc371906b19763ae43e3838f1d6637762b883709bb313fc6ee8f9f08d2376437184850ae216a434583330b121b3a750c66114f213fc44b889b09660da47cc8f9f06d603dc3718ebd0cf23ae42cf905d1fc503de0cc83330cde3ccc1dc80f7201139267e587d90e4a1f3c3eb87a90faa1ec427984af0f2606ac23c847b0cfe16442cb909314da0d6c259906d14de29c41de83d51ba7183c1f0479389fe12bc0b0907d14da19842598f9e836725944e48a751f961f6439287d71de61f54279850100d629e42578117088605ac22c845b06b600bc32881b30c1a1e4c0d186750f8e0e3c53685a707651e4e4b2816b1fc206046e98e7705621d9c78e87710eda0aec72482cb1d4106ce53c896514ea3f2c3eb8ef309e605ac257845b0ca61164017835b08861f6c40087d90faa1404109806b112e226c53b9093212a068c33a87c703320ddc02c838f14da01f41d983b10e0216942cf84850e8a1e4c82e876d06ca42640d986e31fba393a0d9c48503320ccc36782e10bbe0afc165862103660f4c6aa50998332377484bc6e306660b9284ac7250f9e12bc8238fe0a12716442cb83b314d942468058a5aa11f3da40d4508d8166038a840d0810cf520ae39087231e261cbc41548278fae1ea43ea87b10966169c83683b7076629c4537837706b60ef41f1882707ad422e2cb83a0a0fb1f3c83e868106b6193c23450898b7e0992843c7e90ed5421633790838d161b22840c47707351a062cb8680a0ff1f5415b507d8f421f3c2cb839b08ee19fa837c4af056d40b634586c6a00f0ef41f04fdd85960b8a7e5c4f3200d3ece7cc8f9f02f60dc27b6c04d06e13bee0818fa49de30d740d48f6908b13bbe18482dc905707840ed882781ce40b2412c5e907c1208e2b8836c904308d41198f40903300ac0b2807d0dd31ba43804817807e010c231481189f6149a404c3b7076641b41bb835b14e229bc1de83fd07aa0f842e285df0c7d200e281906e8ff714047d943b98a1e0ee23fcc4431de11fc62808eee8fdb13bc7b647e78a163f2a116c56b04591f8e2808fdc8a37157477d4255843a09520f2c50703c908ee10e823a856f140428d422184420ada15dc22105750ad611082b484a3087c1284257843e095a129c21f04a50d961a883648457086c11543e38a060f8a22dc44308b5115e22184568a33140428c46bd8a0a1af20f0c50703c1079e28381e68d7f141435f46bb8a0a1aea361c5050d850fa628183e887cf140c1f343e18a060f821f2c50307c908be10d822e8ddb2044376477390221dca374c8230dd11f4e41188088f27208c3c9477990461de23a2c8230e891f4641187f08f57200c3d5471990061c6237bc8190ded1f3e40c88168f93209c3e44157904e055a3d4c8270f51133e41584ce8f071e0c3fd47cd8f061fb23cdc7830f35))) (q (q (ReplayFast.packedGroup 6 0x1bc21b5c071123225941b583f908fa1e7c5368079095a272410c851d0a4210a45378a71019a13e46418f709d930d6c0b084629b4b12b4327846906b60e84764839c8f8311e40d6479f88fa0dac038842f04311cc633783330d9d11f61b583f900e224644b28a771de2142428e85250a4229bc53c84af08fa29cc22489c909f203342328ff90e661cbc3d5873114e2108c53680790b2e1e7a398ceeb06b6315223ec96514f212bc537836b1de2149428e850900e2246427a847d09162724066816b1ff21cc43e0845908b60d743278a6d14de0dac7788423139201c448c80cd01c229e4292851d1eb6369223ec96514f212bc5378ef114ee0dac1fc807112322724066816b08fa29b403c835d0b2e41e223ec9651de211f44e4816b00e2246453780cd01c20dac2928a7920d613d4257851d14ee108c5388f9314f617a46d2864f08b6421e3de87c51f061cd435d84cd03b5369653b8a7b14e217a46d28897113642142d2859f20ba182c2d986aa9f271a2c7c950859b4e367c33c8d8a9ff3076c0e08ff90d22296a83ccb6f0f3d40e602f80a496e319945b850258f6e1cf27cac0651f293fe635886af09d615d42db85dc9b2f193c8124cdb88f619f25b8c5e90d7516f6073812c86d701c448c89651de20dac80b86db102229cc53789c901c205ac0668cda88fb01c4107436b80e2083c0cc836b090a41921b5c071041e24641b58a6d1de213f453c8a770b2e066420f89c914de03840668d93065e0b943388edb0b5215c47cc90391b190dae77884fd14f201c41078ff914f6272453b85091232225c44d84b714de0384066841916e211f42328369033241bc1b58f010cd619c42ac905d20f229c42f48d970b7a0cbc0f583b9011e01a283cc3c509d607ac1f84b6f89f21cbc3d48b6ea0df2dc427c8a7b14ee0ddc1c1838514e20ef42f483e11b2e1ecc305872f0b7a07040ed4b6f83b6132c1eb447d94ee01c448c8a6f0832272406680e114f62594539816b1a5e11f4114809b02fa0afc19782dc88fb01c448c8a6f083203344b28a7302d634bc035847d07620edc02685a51e8111f60388919083203345b7866512ca12bc23e81a31b0941b602280daa0cb0cbc172503b8cd60b04326447d8a0a0ddc1c1847d0dee29c43db882f0bd20f84804c4c90d753fe627e86d30d16149c2428f929fc7133435e4fc984be0bea1b5c09b06d60ec27e0c6d30d163eae33783310d91336e5398a6f00e224644b28a6d00f2104c1ae8cdb1a5e363401f836e902312c44084f4d9f5606a23f5c7d10fd53cee33286ba9deb07440fc4d11807e02920cac1951a21200e39d87b510053bc603882189d9311e433c81ac9d7b00f406f801701493ab633286bc9d430e0c1f84d0986ee0e0c6844e4986f20f8a684cd0914e133be021836e8367165c7e4407180e20fe46778a6f036613f4781852d14da1b6c2088a769c1f02842d3814f029a0ecc024845d815e038a0d9ca6f19de01c41fc89650406287c4e4818309f206cc27e90170db629b453c8527095a12c4539816b08ba3bc20d9ca6f19de01c444b889b14ee10441ff8a6d14e212dc050838314f2383c27e81b314e619847cf9009033604040344e0f81f63cea6f9c10707e506ce4b284af19de080c50f8183139201c41fc84f708ba05ac0d981a899df01c41fc8a7514de103c1fe8a6d14e202846778107029933be0388a7514de103c53683f9014233bc2d383b307fa29c41098fa1020a0f1c0a4804901c537660c181c303c1371677a84569a3b13cc28b81c30faa3c4c0f04cef94ea41e40384cb783b63d340f047bf9de61f5c28b46fba10e0aaa375c35d08b20f540cfc7ab0f85051e22c8ef300ef1f5c28a4071828e01c421a8a77086229b453c8597085629c41bc8965095a29bc03b819f09fa111453984b10cc23f547d98f9914f614fc2a085710bd2182c714444589ea0d743df845885630f8431086fb1009067e0b084fd0dd62722038c07712ca29d42548a7920de1f643928071034206a4035819e8343060c158419f80e2259453a8a7920de1f5478984a900ee272465b82b080e329e40a3896500e201ac53a906f0fb21e8422289c880e301dc4b280710342067c677407192ca272453c8a75028e41bc3ec87a1088a06940384cf38326009265bc1c303c23fe43f8480989520ada0a3c077028e3c64539880919e6024c0508d1d14d9202603b81471e3229cc53c89c908ba0ac64048a1e828f0ac44b28a75095201dc4e48fcb0faa1f6478987251012287c0c1814717bb01ac0d448099ef6296a158c80914e6259453a84a90a0232dc03b8161034a068467980a114da29e44e48fcb02d21f543ec87a117ba1d9c1588a770b2e0e841ad903b0cc211a2158c1170c1a0ac47014bdd97ba3c743a9876d1bd2090c7128df30cee41ec1be87c69a230afc0af480992ca32dc53c8d1114ea13bc25485150fae1f6477987a10e4a37140d484791011371603b8a7512ca12a46888a79196e110c27785150faa1f5c779845908b619d433c8e251392389c1ad8f130a0201ac0d187c7028e0ddc1c78a1f14da06641d885a7090a425a0a3c1c30fe2078406180e7028d3476537836f1f8134464b2816b139134261de83e29977132c1f14cb780ee383a3c9c19302bd1116257816102d629cc27f866108ca11a4259835b14da0e741d083790b2e) (ReplayFast.packedGroup 6 0x1ccc3d887190f5629e425087f906ba29b42118a7101de0ef41f28895a02a184c1ec46e98fbe29dc539844300e200ac4e48209123229bc07080cd1a6605b40b38a7909421ba4536835d0b2e36444118d9e8dd300ac27e80710972149c1fc81ff143e082448c819d113222541c680a31df2108c66f818f14e203bc6978d2700b2045403f80a70dd134be038802b03fe287c104891901de141c25c8509037634fc0bf88028fbf29dc539802b09fa01c44e481ff143e070c10489190972142429286d314f2128453780e1019a10643ef816103621fe41ad835d14da41bc1d847df805601c41048919139229bc06680e114e634bc32f87df14da0db41ae8d8c9a5f00ac038820901c224644e48a6f019a29cc6978d9908aa363441082daa06f13dc0e184590ff21ef408c8f1303c9408e3f2877a9ddb3bb428b501f81de36aa7ffc57104993d362eb83709e7b06440dd4eef815e036a753c6970d9d3a9624a83b69d47064473ac06b037938362c68eda805700ac7e880709b271a2c3594d8987060fba6a4c4c907b129d62eb906694b70ef426747bf80920dba326c379200d1656277849d081e0d740a343db82020092076c7bf08b500ae015816101da29b453a8a7309de127452d8ece821307e403ac109021e0092015c0ed14da29d453984ef093a01c40158a6f081e0d7428a87d70fb23bcc3d0845714f206d403583a10cf2025c1b78e0c80df0274124402b81da29b4539864d14e629d424e84ef01da29b40158ecf0fae3bcc3ec87a10b2a246420e8a790f52226444a845908ae194c32883db07420e6c03a806f06f629bc4e48167019a3b341dfc3c1077e0b621edca7314ea127427780ed14da00ac76787d71de6165448c841d14f2115c32886530f52226444a867914de272407080cd07b6362c6c28d150c66362269fc071018e06ec0bf848d203e1bda2caca6d00e207ec4e48a1f013a29e40638595081e29ba2caca731d9e070c3ec87a10faa3c4c53684ef093a1654537835d073611e41bc81e114e2039c53dc5fb0fcd1656038809d0fae3bcc3068a6d14e616442ca824d046608d41b98a6f06ba115c33c8eab1d4639d4368842d0c7218cc53d8a711d4a3a9c2f58f3c9a7b03f40344a5b8fae3bcc52d4d09813a06d25b7c09d0379296e22c864d86ba29ba1d1c2c90c9900ae4e48a7501da29b453b841b14e600ac08b8a790b2e29bc22080e106ba03346c988231b1900ae20d849d09de14543ec87a10fae3bcc3d48071033a226444a8a79005629ba063c483092e06ea015c59706ba0e8422c8457073600ac0b386530ca20df41bd807b0dfe1b9429e80c707820d8e2e383d881db29d453984ef093a0e8c4e485a701da0d8c0b08a7914de296c1fc84330a2a246407087d7019a350c779845b0cf234fa52dc9c91c1e408a1b1c071014606d2076c3a31392169c03880a3097629d453984ef093a226444a8a5b1a7a05845378d491232033420b87f10a2a07140e387d50fae1ec45b7835b06c60c141d983b50ef6109468486ed01da29c26a4c5a708660ecc126804d0afe3d0269ec07116b3028c77c4a5b8976125c0c683b7086608524b2c7b70fb51bee0c681bc8bcf11e41f145e387fa401a1d1c071097629cc4e480a3074611860c881bc874701c453a8a77093a13bc28b87d71de61ea405183a3022e108410a818d1df2058422d864f14de03343f884cb07b2296c2e286ad08c21b8a1d1ca77206e01c448c81fb143e070c53c849d09de145c3eb8ef30fb620043ea87b1014612ec44c88950fbe058422d84590fe2194c328835b018629bc1e98965084e29c41d183b50b22189c31085e70bc61bea1d1c07101460e8c125496580e212ec1d88d0901ce05223efc07108cb028c0c88ef886d717a41f383e508f2068626581e082a316cc2ee407192ca01c448c836b13923bbc0a8909309fa405c36d8a6d0a5614b403c84b107f210a45398a6f14e213dc066835d1ee10546038891914ee054420c8a6e82a329dc777896500e224641b5909309fa29e40a884b11faa119453d86650fbe29b403c8597034206a439387291e0a20741d0867b06b6193c7cc47df86d63bbc53c84b11faa29ec27e89651392119478c909300e2246421187df14de03845388661019a3e646a4835b16b242743914b59877a03343278f9906b60e9484e8d430f6619e47ff83e082a329dc539815114da424c4e4896502d601c448c807914f2165c7b98a6e834325941b581a087031b4c8344151939229cc27b896502d6110c1b58eef14f213f48498a7700e2246425b8a6f01c23f5429480cd14f6108c5ac86650fbe29c4843845b02a201b40c283811e9934de39781da82a301c448c89c914de0334070836b1a6e08ec3a887451e422594038891913920384539816b06d629bc0668d290ca619441158d3504660b2c0be8d3d02a20aea777ca75213225944e48a751f961f547898a5b12ca27241b58f7b057a287c0e18eef20c542760668b6e9f571a2c3688faaa1370ccc0f9509980e2246420b8a6ea12f0c240f1509392ca12bc53c509186b60f5a7b9c35d09ea3dcc22c500da01a116a847c04906e141e62fd83eea0d70f847f586ba9ff3060c07781a91f8b1c944014f5b893207ca778c19919070cbc0f946f186f203bc37888028f3f423c22d46f18f420e7a28ec3a1073e11547e2447d8efa)) (q (ReplayFast.packedGroup 6 0x2bc06e50df8446092286ec04b08d1436e74981411b0543661849034a1af20043115073a0e61f5a86ac59d0bea190a261c73d0f6e1cec28380ef06f21bdc26183e29a6f1ce406684f91a6d06ae25781aa87c313241f0489b877a17a41ec889b0d753b7676e90d503f20ee4273838b07e1435624b819707e2434e1e38024a1a30fd41f98497219f139c0fc50cd8b6e0f2a865c4b3076d43262a485a88d9b19b43664fef81f203fc01246cb8126021c01246c98d923fbc36550c78952145a862c5990f9a1d3203bc35d09de3bac3d48076a187169c32150c183a207d285fc0a10761428e05090a2a17b07340c981f281db13bc0764793839a1e4a1f5c3eb087942ee1fe90b9877a0f9285bc5d90d6142d612c82f4a1671a4417c4cf3832e33ca6e9c079034d209620883bd06f22092375c411077a374c3754f5b885614b21a4c31306911b6636c8f5aa1633efc2438fd89f4f12dc7ec4f5b9eb614ac24284871f4d42be25b8431076d3d6e26c84d706423d6c19086c885bf176416f50ad8b2e38b27fbc4fd1fed42ae0e19062a1531764356454f8a9e17727fcc3791ff1429e78e870aa14b0a5c36750a38b4e10cc1d950a18bb20a426a6cd4d04ea09bc13d8d629a9b35346a782711c65353613482771a99427e6c082711cbd269625389a4a13b176414642f783060bdc8315099809a3d027fcc0791ff1269625084af1349162e2c6858b093541de83b83f0a12710447b95087935212a458e507785320fba839c7a907b13eb613782751cc114c62988306945b28b428a4f7f86ba1162796cf610a293c1e25787cf0e4a19fc23d81aa9ceb10a42964ce1896e14aa65bc3971c452a56796876494ef347c67081251b5128ae21085188dc3028c0c88ef68d6b0b74062c2cb0489016601580590189180e78383ae8b7b197c356405980b232dc01585bd041a180c4b886e109fa405c4b388f50d6a25a4070836d019a28a61ae8d90923f12dc21785a7075d180e01585bd196e01647c08205041a247c51483c10c9e13f436f8fad14cd16f601585bd0c0628aa516c8290fa928ae73a89628c0716f465b802b0c060d141888a648c071f2c1a283110c062872512d03b0ab1223e20b80cd0fe1220e0b587fa8f970c6c1a2479f9e261cd683983448c073f1c81a45bd8c0632dc27b805900560d0436e9061152a3b3c3eb8ef308b6193c53b8a6680b300ac02c847d8dbe24621e0c1830386128c0b584f70f3e116c3de87c51e261cd47bf81e08303127c375405980560164062ca7914c50166015805914f2258a02cc02b078201648338a6480b300ac65b8603063a0f04100888320ce13dc0b58ecf0fae3bcc22d84590ace1944512867506a21f8438d872f0faa3e0c0cc802b063629ac02c8181030a068c48b888f084211f40ed83050192031223ec1c10f9607e406485bc80b313dc0b58ecf0fae3bcc22d84590ace0d443ec87250faa3e0c280844303521f1c0178059122e1cbc44782dd05661f2c0ed815708f91f2e26681c50f96179435d4a259d9e1f5c3ec87250e5e1f540b5802b0ff6069c84a847b03020614017859320ce0d447c184f714d6245c44787cb03b611f618280c5818a11f23e5c4cd038e1aec37987ca910700ac1e0906714d11c0602380da878332dc015860304220f0453c8a648783045c0b5802b063a13dc2218ecf0faa1f5c3ec8ef30e4a116c22c864f0ace28ac32883c10cea1c040c18a1d062229da380c50103521f1c017838f00b201f4380877906090f061ad83511d9e1f6439287d50f62045c0b587fb034e425423c8181030a060c035802f0b22165c2c98883145a288403e83b30dfe0fe421386e50a7a289451183c10bc20f82515c64f145640d41848a7714d141be05c8024a0d3044c1fb406d8fd201b400550678636402a3e5c5e10f95406e21485fb0c853fd626a85269f0b0c6c8004f8186324002783c0431e813a8e1ac84ea8bf317e43664e7586260d126ccc4ef0a293636243848506223e0265bccb7005534fe0e8901a996f271c53cc311201529de15e901b05ae0b540ac903c94e7199433e4a718b3e16942ac4a6f8b661562536c2bd0d2e0be20d0c0ef03420f9250fc26105f5272607781e092330c641a246038c0625b42548a8e8c07128c24e896e8bfb180c2fe8558821715dc1b84071804a073c08581f0805701c401581791a7d225e2cb84ab0cca14141de83790bd20f843da87b7112e20c426286ba8fbf070c0f146e99e0e19ea015c6e900e200ac25c8fd30dd200ac53784fd0db629e453b89c91a7e058453984a100e200ac25c852907f213d43ef8a1f123229b42cb8ea31ee524660e18071005612e429480a3207e108c0de891914e205fc06680ef196d34fe01586e900e212e47b147df80e2063453984f5005612e43ef81bd1f0a073c03580a3123207c453680cd0826042c24f835d1ee229c2697c0ef1c91067e27a8eeb033e115a44dc7ad1065226622b8ff50cf5225e3d086f7073e05fc73a47df80e200ac25c8897113605c40ba8025011606f2399c6f7105d179e2f381e08dd301c47e8802b09fa01c44e481ff143e082448c84b914e61ba480b86db14da149c53780e1085203341ae8a711b2203bc1b78d27001a41da374c0710056272453984f709fa07fc50f81c30412246425c8a770fbe149c1fc86e902c229bc06681db0e5a) (ReplayFast.packedGroup 6 0x8ac3a28765014e086c156422d8a161424316813f0879029e2b0822b0e8a1d9405382af0437187c61a8b99047e306a002c0030fa2099c002828716f241ec5ba856104561d0c79c803b96c21614120805b052e2d4a002c00317621f4411882670522086c3a2876504ce001408b82af04361d0c79c8007169e04f45f2400584ce142c2848005055a183410d87431e72001c5a78cc70c3618746608cb5075a10fa003c60d0a1614342df860b052e16042c480070c362e7c5c48c1e800f30745c48b9a800b0cec133821b067a1d0c60b8c7f1e720a4c14a8c531741000e3e88bb10c961d8c1338003050e0014003803b055a08b419e8c168077184c01d8b4a845b08b47a1821a800f045c00382af0c262d2a116c5870e3d086e10d822d0eda08ac68980370ac215945b940a7867a321c0918b94800f045c09f8007055d00ee28585090c1a184c30b8007087e0eb465f4005850e1d8c1338005000e0ab4157811f02562e6419d82931931001e30c861319610016133802d0eda1d2c38282870ec600141c68569000e045c09b82af00fa184c02a8b9e800f00b43b6874d0fea142c284843d0c1a001c2b28d0e800f32fc31d8ccc800b099c1ba40038fa22ec432587630462099c14680030e861d2c79c8f250f321c1400282cf0076029c1298535072a0dd461a85b104ae001c37745358a16143c1ba8535022e047c0958b99015e045402986ef9802306a29ac2af00fa18640038c350a6716c412b43758a16142421b85350c1a045c157425380d6142c247850909020e341d883b50c6e10f408b8141026e01f402a8b86814f099c167803b0ad61d8c053838d0ad2094a053c26706ea0d94299826706ea142c28482af022e14d40538407083a2c4a29ac50b0a1210e2053c50b0a1e029a1bac50b0a12143c29982af022e10e429a80a7986a2d142d8837504ae2e6405391208a6b142c28484170802104c58345338a161424287860d0c3210dc61a8b450b620dd412b8b99014e117e099912084a7117c2d8825288bf2cdc61c83ad186a1864156833d185d0b3e22f85b11865001600180490aee0dc41c685330ad20012001c76d000608aa002c57700920dc400285b10e863c941674533871a15a400285b1005a14cc7a2876c800b30e429a80048ad3158430b8583218a08aa299c38d005a1db43a5874d0e0a1f3429985610c2e160c2cc45338a6630e429ac3a5186a186409582ae8a670e340248257014e001c03e811701b9117e6198257000e300460c42cf80920dc41298005966e0ea461c40038ad215842b585350a66156c0138003000a00b401b845f04ae1d6c3b886ef177232a416782bb18e11bbe1b887670dde330c8828b508ecf2cac1d48bbe8ec7086c13387670ec63c74792822d0eda08ac001802d006e156c29985610ad215945b9828704ae117e6198bad1886117c84c4b73978632fa325cbb10fa208c4133829121421434284864b04561d143b28b8116e60cdc3714b738a16142415682ab0c32045c21e8b728c9715a45be86a31701072602d8c0082ab192c0aa81c9037d314e02d823a97632ec43e8826716d20a1c630856504561d0c79c8c0998221c7c11d858700b6318c14b8b8e97631f441338c2b17621d0c79c8f2504a6094429b8007048230425d8c21b091e12442498481045a1db46898c53006e319c3778bb097872d2c5e18cc91946117c8854b8980b609023e8c2310fa22fb45c48c09051a41ee2c4850b0a1a16cc314860a971341ec88c8bfb17122f3288cc5df06120a7283dc28d0a1a142460686350dc530062c38240952b16c454a4bed8462091a5c4c34118192cbe2ec86e28fa308c45af8267050e30145fa825d165e1f4419e8bf68fa30a1c6028c0117ea186c13382ad0ece1d943a987d11712146c6044b89852e2e245f68bff80b641ea597cbed0a1614345978b8917fe30242c4860b0c5e30325ffc6130b0e2ffa597c0b30a16143c149829717f6302419d86130b0e0ab43b387530482014c02b811502662cba5ffc50b0a12016c88c8117023e048c5978bff075a10fc31d8c0ca257070c27981daa25306ec109512789ba136c8934d99893a3662893c2bd05f94496284850f0429448e16682e0a243017c08a4a95952a0aaa3cac0330ed914ae25c852a81ab00d41b2879501a9447e79483710086093288ec3a71e512a5654a8256a237016c2c29119855e3cdc12051178f361c1a88ac0ab04ad444e1bc840307c544460898fa4a21f081c1a150e1807a04cc8704b0996122c142018b1496031054580510d87fe10145814b018812106c5804b0987fa103c584510b875215c40218372a213056405b8024a20f129415b4d158aba34527c5c46b08f214547c581e2a20b010c2b883a906e1440e2dc8579050a1772406c2831019440643e859710dd435e25390d7056d43fe40087daa1af435c3ed50fd89fe3d0287dc38d0b5143e62bb857b0d5901de20780769abb3574723827b1b053906722827b1b01357613a82771ab9355e7208d7b04ea355a720c27b04ee390287bc021002a038a87ac917138e033452f50f38e361f82878c1fd03e543be0668130a1db082c7ec50e9a1d243ae06880cb124943a648180cf13b53cb6796867e933713ec258852a91f323e420b8421133523e647d841511f1439e1f284bd0a2943962788514a1c713c420a8514a1c3)))) (q (q (q (ReplayFast.packedGroup 6 0x30641d68246983b1b4c8414c1b9c8609bc72e4c198462091260bce630cf239ba608c5c90c45303660683fd13e9035e06b80d9004930361fd840f141930261c5843682bf0b0c0af4c059b021154696415f8316057a600ce3d04fa3a225fdc47f091a06e25fbc18f00d12fd607f8be697e306445a981bc97cf0e1c0344943883210541ff8942810721cc43a8024810319947ae4001810200040414b9f8822165c5cf4be58bf636225f1c5e90d823fac85c4bdb83222dba5ecc3310cde064417247b9821a1ee25ebc32921812f4e7e984851f252f3e0838bcd884e3a825e1c5fb1dcd2efe25b84230a512ee60cc832f03ed2ec621585290906121c1f884e703e12eb627a8f7e974743a487a4ba1893e424a5cfc49f1ee5111624f84448d0312943404b9b84d64452584cb0116112e66204910c94db26948434447864e29b20abc44702ad2e5e0c690f0901b02cc4064b958332426a192c3251a7d2de60c68b788ecb12c43b24b8f897243b236cc2050db10da62598368970f1a447f24b8187ea0fcc1c590d296fb144c20d87db1002189a5bcc1fd1f7d1dbe224876e96eb07440f84b73877a444a5b0cf9d16bf0ce419d8dfc96b7399c1348e8e96a71214171489b87fe226a5a8c4b109f63e625a7c35906ae10ac08383f0914b0d541ab84b7086242fa44ec89d114a17a44504b4b81ce01ac0a24b4789d21ac242ac85b0b2e2152595c43316552d1623d81e285e30bc42754b3f8d221ac259bc4bb06aa0d5c2d38ed0966719bc80e4b2f89e20ff41de90731b312cae1aa8357013e12ec1d84b27846209323e8c8d906ba236a3e6c23105a90f1e07d83c707e11bae1bc84f9095a0d740b58459088a1ef43d886ea8ecf177c2c8863c8ecb13ec231476386460b922ddc5890b7615623a2c4b91fa9124e108834286eb124c1ba470580d60912325c591048d17d625f84cd1f6d1616265846c89270c640014491892209a413a8bf089232fd41378c2a845b012401dc5771e81000e0018053005600ec3ac849117ea09bc13e8c2b045a3182248c00300a600ac01d8759092209a413c8bf1045a3012248c00300a609d4015422d9a320c8c1164087810e0912240c5f50be6156201dc49100761c1424044918006014c0158bd704d22f4c24982cb05a22f642488be7052a0a4c3248bcf17ca2e1c7a98f230391124e5eb800300a600ac13c8be3091e09a45e98d1909260b3419184908927014c001802b17ae09a45e9848f04f22f8c7e68d188923124424982e0891f2f5c13b8b5a859f01ac098425385960be2029c053224e0b3c029849109260bbc17140ad844a09942a880248027004c0714053866e02b489280ad04a6123c19b8053026a04f414f85850495123e167849309220b8c15f822700a6000c24780b30526099405685510e8a04f40348245008e0092167c2cf0c95172e185898680a702b402983370ec6172c240876500770b2c01d47658b9609123b1cb95067a2e3a15dc64905751d663ac8b6904ea2d7a3acc27b04ee2fd2029c05304a51d1619b91248c3702741254077895601da029c0ad01ce0cdc02991250a12143c30d91250a1a14243a244818a12124c287848122511d160a484d18c721b8a029c0530922124c26886ef859a0b8a029c33700a644943778705a24a1424287861a8ddf052431d824c8c97313c19e8c7e8c370274109454987a2273226dc5490bb9134626d84d10d650ab61568ec48b9704e489245858c5e014a2b4c25d051915863578b2f0d6514d6523835d148113763d0904288bf060c67243eb8e9a1fd42e5419582e206521bac49109260b92116c4dd09b63e32053c05500f9000e00180c3014e086e118828a814f029c19b800304ce096c10d823106ea0a4c14a822d17ea2e3c60883eb18c50dd622f8c4e845b08b41ba445f8a16143c5fd87950e8a1d947ac82ab172e045c092811500be2cfa116c33705260a541a0822c86eb0d0c5e68293052a1e545c38bcf06ea2f92116ccd11746309c0e48f371eb1086e184825b014e000c061823105220d0c10d850b0a1e091409c91208437091c83d82a0814f08b4167822d0462000c06182670516086c14a8293014e117c19e8bf518123d0c3ca445f97ee2e5460b83eb8f2a0dd67a181c8843708c400180c304363272167c33b0672312a116c003018608c41169125022e099c10d8c6b181a1d643ca42ada14e034a129cc93067a31aa116c2310006030c5f5821b8a1a142485086e2815b2f5c19e8bda814f318c19e8c8e8077124424982e2800f015c6004005815a095a001c7d10462099c0018005005a1db43a18f39014e001c1488b7920f600ec5ba400784621f445d88003000a099c016876d0e863ce43a28765014e0a1c059800680a7143428486e2800f1434284805305560abc19b860d000e1b8c66840538a16143c08b811f0256086c08a829700a608ec611421b8a1a14245d08b99000e0ab419b8ba30c661b8a053c06b051a029c83d8248814f308c02b823a800b000c5d887d104620014146828b04ce029c61f8b4f04ce086c5d0823f1845086e285850f0435029e285850f20f6029c61c8b47045a086c5cd422da0f608fc60e40a78ac208ac3a28765014e2cdc1168b27047e2cca116c509045a183430f8229026e0faa116c2ad06760a6459f40a78a16143c11680a7043702bc22f40a78ac2) (ReplayFast.packedGroup 6 0x27e42e5847b1f06261c61186c10142039c2ef8145048a2a06406829e8bff1a2c428884d06623e1c05085ff05ba092c512c2c114e127f625387e30a2e13c44aa43db8d160f6c7c349f99f063c4c4c3830b1d5a13340f1419b8112066c5fa49978646265670e833b1c1117de113822505e905a60b1903302d1156e2ec8e0e835b43a45634169a1ea0ba40c184a7035a1f64392903102c21cac0b489e711062b5a0d6cc4b0fc6276a0b4c16905d2060c25387d90fb61c944009031035a0584035855b18321cac17481830bee276c441830114c522b633090048bef105434581830bee220c1808a630de713fc63345f7938e3e1c15285df1821156e34588c513c623044418f8715a60f6e2ff86050cc20da45124169886605a487a82e9094e279c0e187e30faa1f64789872507b505a6368868b0bee389c81089dd07fa276a0b1c16320662aca0b1c9952286451481982e90306058c44189d882c743d417481831562276445888af115622b455c866109fe070c3f187fb0d161f543ec816102c605a4789872508d207840d6903b1f0e01543048f9122622abc2ad857f01e210dc6f486f30e9608ba4cad143132a27f44cb89f905d2060c0e18fe102d61c8417b8c3306123fec58849fda28a3b3c3ec872503060ba487a8fe113b240ac4fe4995932a2c2c33084ff13f22acc77085d906022a024cacc0d132a43d458689f72043408481a4c0d981a451c4ec897921ea40d48108ab8a28f13fc3308ee10c722e1a606c661228630343f187d50fb23c4c392914705d225e415e87cd22930c044b3514783860f6c8a2d03312f10f6e0c183daa287129c2578996981b27cc4a990f513fa1b4434585f7181a389a53dc10714f545060358161036944fe07c814ca27b0de41fd839ca27712ec5ed4045808a05f289cc0a118311eee3dd874103c144de27c81c30e421c8c789872f03c2076c07380c3029544d606b828aa267193c2335091877a4242898d1310836100c5655131955e102455a512f9fde05127bfc4111efd44b602f8024a25303341ae87f882bf074c0af4155856a05541104e0b8662382a893c09702ea06d229ec53d100d3f267e480249c3f387c0f243db83c206b407383daa24b1c847a4512182c23c1a88cc231129d445619190b4a21b0c9c805464d87f61932882c66f06620b92223c2bd088e0bd411286e6a1eb129c1858665030630cc2fa90ed8faa43b40df50f185d20bda876c4c10a2d336e2378cdaa1d318247c350d385d240c2862c30b0646387283dc41120f53396337832719c941ee27a835d0b2e41ea806c3bd201942fe25084f508ad42e66c18d0d023236da838c67120e1420607783bd210142de3378ea7864e3a9a853c57706d941ee255907aa137197c32d8558a1330d747554d2f90621edc6974fbf8db610a4408457b8706108c25b8603075e15ec7df86b29133128444c5093854a3042843c5910c9e19ea80ed01d131d1ebe20c80cf0f5e3c52841c16105b542060f39025201917e633783310bf141ee22b87c31de63c1440a90809e133c2433e4f5986123d62839c2fb0b87170c1e55027857a1f3280ec35d0f45403620083e29a5f104c1de8d2e9eaf12c47ab4ce986ae33a27ffc6db216d3f8e1c886f68f5f04bc38d87ae9eff13d42cb8f7f088a3bcc23b88151f9d3f4e4098fce8c07108c1c184b70c0630e27dfc5770ada0eba7dbc231048e0a3412e8a709f3b05843278df29f0f19bc19886ce9ccf19bc7c34ca385d212bc332830b1ccd1b5e1c18ca28bf31b5c2fc4f158832033c712c5c907b1387e78a812e8f47387c4118e2488bf117c3d187269f2716445f64f8d97da441460c4f7781423dce2b685a89ebf08c40434f5d8d6640ec76a4e3985d22b743328e389eb30af485a4f538cbe196c7c84f4586460a82617cf131f0630ba7a1c65d0bae1aca7a0c68b0da242da79bcaa506162b7279ac5450a9616a22a6c6a30521151e2a3854d04463c8e2d482469e3f1284806436f86de0db479480431ffd3c761ae897e9da301e467a4ea1a1f20db2737c5c90c4d399e33e88131e263e0c7f190629c7308c460c8e39048d398e11982da9c7301ac2c8845e8fcb17943f24dfd8142092a6f9c23105b53776338866b1da9154e2a385530bb937162e482a7019e35f22a7c6a31b01150e2a1854e9a9309d47284d3f8b72099268cc223044a0a2a633c66118cd344e11882909a1f0e946ee4ce58c123a9a5a9c48716a5334607783e2999b15d42bb8468999312842558b0a998f0e1c1db43db80d6053207dc0fb07b5330e73082751c71330634586b0997f192c33d4cb5885a17ec6f94cb18bf60fd2654c0b90541328e3dc83f5022304440124c9d89ce0fc25e1c425178532662428f1e982f305c7354c9386320d0a647c5a717d92f962128be495ef0ff457b4c8787060f1a63fc40f06ba371428a4c718c121b3c2728c6b87e60fdc1c1844098cf3e7c259882a98c7088c169493b881e24ea04dc09b18c308cc1224c5384c2097c79a4c4f846a0b6a625c4f1218d310e2e29026987f12142438762836f205c0db4c39896e108c7bb4c27984e37f2619cf131f0630ca414c4bf1a911e16332830b067e3d7c3c284cd105130ce1858c2f9d5a13348314c279cee149473e4c239e263e0c0f284cd1d59201625782e90cfd117e257845e8f5b1eb44024c1f8462)) (q (ReplayFast.packedGroup 6 0x43608681108343205420581a0904b03bc412495b854e39ba415c2a7182106ce03c81b2904b068440ac47907cd1fe61de85e781de179a3d1c73d1e261edc3ea90e68f3b13cc776912a8f071a2c7c346c78d8e34223a8c4611ec61cce035816117411b1e1bc816108891aae20a8af6818b055404e80c502a9156e3738fc8864f05ac22d415582aa0c9c27e8b0d1e06156c4c58991131210442cb86ab13261b1c4c6842b1e324072363c6650956165c20883bd06f217a441282b120d61ed42e286830f9e40a2355c4fd1e06262458689910b2e104434586d31faa266c2968485131e10ac363907b131a177c32783bd06f21aac2e282b08ab705542ad9033153d156e39983270ab640cc0aa8b0d09fa3c0c1ed8aa3154e0d7420885970f461bac2158aa08ab7156c19384b109fa3c0c3a8866116a23b842bb8fb28ea33c642158155154205545868183154e165c28384af06f23c641fc8c0d0cc205ec5a8835b1a1e0e6c5f08e2b1c221e7433a87c68ab70c9c27e8f0302aa0f6e8198a9c864f0554193903312ed0c9e3998155064e0f6c3a887332066156a3a8d0331549156e0e181831ef21f5478981e101ce1f6439287d70e5e12bc0aa87830ea10f6e257815507b60e3440a8aef154a1a4427f81830cc22e1c77086e31e8618e42ec855b00d6024c7a6846902c244dc0d4455b9f6605340a78f0b211e038c0bd846887b705541ed8ae7154a13fc3308b871dc21b8c31c855a87b7070c0c18f790faa3c4c0f080e709fe112433083db0d222e1c77086e3000618e42ec8737829a052c0498f4687b7070c0c18f790faa3c4c0f080e70fb21c943eb872f095e055454e87370ea10c9e25781830e66070c0aa83db064e20ac5778af902d60d745d687f90f7a1f140618f130dea07845a581a890570554257868b0386060c7bc87d51e26078407387d90e4a1f5c397875102d62bb42078f870bbe182471c8af2864f055440a88df09fe0e34330895b064e20aa4adc155154a20560e181831ef21f5478981e101ce1f6439287d70e5e12bc2238751830606a40358750888f13fc0b08c6687b71ccc88683da864f05ec33783271e66111a1edc15507b62a940c181c31ef21f543eb8f130e5e07840738a9d01421d443c1c16b15450f6e0aa878315ce237446f83da8f0705540c181c31ef240d43ea83091e2607840738a9d01420a6c0a2880d04891d467cd912a8e6f0584395473382aa40cc4eb43eb81ce0a8211fc41b082a2b92115cdf904e638ba0aacbf102a9058e8198a6682ab1e0c39982e90672058c3328301067a40cc426885112c63d7c1188dff1bca30646f78093045636a411f805b1bea08ec12d8751004a3c8415f81551bf508ae14981330515058e0b187831eb20fac399822b05d20c044c38975057a08c43e682d30cc209140b089ab00d62e7c4ce422b85d20ce458689b50cca0c0419e898312e20af411887cd1bf627f46f286a302aa381c37e85650e8608aa2e5c0e70b951cce3c181630956070c7ac83eb16be27e42cb87370e6634543328e0f1f9e204c40a881b1e263e0c4ad87a91e0a078c36080e708f217a430c8613073e01ac0a681450856030c41489989a2b40cc4c34733838612ac39982f702c205ac606903315ad27e65af8b0d13f240bc4c149f9838612ac39982f702c205ac6068b2287d73d641f5860d0dc6411a1f5c9f905d20fac70e45cb8bbe3d121f5c7831eb227e417485cb20660ba427981c3130e260c236868706020cf44b185d90462381c6f2856507d608aa2e5d0330b9527e67ac878302c627e468a8e131c3b40cc4c04e13838612ac39982f715ba05840b58b1f0cc23f3268ad0331e6d27e60e184ab0fc61f547898f8313f240d470e81e3060211ec81989871306258c425884f1d5a1b042ec86851a2a384a4fcc30b20aa27e44c350558616060c44187fb02c240cc3798ad6a08f382419e8e148f072fc43c14fd38dc627f2619c5891e1d1e0e81987828e67060c25585070cca0c2c61984c510261c8426384cd0e6619fa3c1c78305d225423c1cf590f06058c4a889e31fa6279a810c06b18313f4e3328c331fa5401620d84ab09fe41f27f1c41b056d3d661988b608f072fc43c14f1d9fba0912399cf491d5a0e443994783a0663c723aac7830ea93c767d58b0d12a2278487a89e68c4b165c312435f86be0b6271cc379220e1f543d885e29c3b1f543ec8f130f9e411c0f14e0f8cca4152705c30b13cd131617481830956141c3328c33061606fc409872120c6131433f8f491fc61cea6f4cf1d12f5312e0b8815e983b0f4c31042e7844e0b9a0b1c16317e30274062cd09018a2fc2586c4fd0db610d4296416382c62c3427e8f03183a254c5fa9148983b13f47818978961b40cc5864c0d8cc23d5a5fac2bd22292c461958fd5090a3072586c2e9095e058c27e8f03161a2c444ec81c305ee2ae40b0816b19462ac43278f5696233f040b14b0d86163f0455c4b0b8b4e1b8a559c1611f9925be0b682d8913f0c044b74163a066058a0b4c301113d058e0b4816313022acc71c8ed895670ba470581831e6e22f445d89e10d163e1c1ed81c315a213dc7f0904902d61c8c327872f2076076c7c88ed9018608e42ed829082d340cc0b4495b9e26308c0f281c312b527f619e8e0893f30c2c7ac895b0bff0c044ba416982d2058c4fe87d50bfe) (ReplayFast.packedGroup 6 0x2dba0f0c1e10faa11bc28a516186ba334217bc1c309460bda8afc0210046075c54e4c0d840a30327adc20d1eb514be104852ea097266c8258810a2bb01247a34eff89d61a2c77f515b896a3e6215dc27305750d9e01c8366900f3ce440342bb84f237d20a9c1530575280650080cf124d45668ab915904ee09a469c5159a2ae37d41388d3aa2af099c0705155871a02920b7c4550072054c324816e88bf060c25782e90b2e107c03c845f1e99454e5048301151a2fd456250dd84120312817c2031de920d603c82e9083e165c19f87890f421c943dbce131e991d8e03a83b880e30634893902f037a06e421d808b02e201c23a0c2031ef51cf60c8876287cf0c2c35f40738e8220d439e87b701de17a41f3406d80e601b23dec7bd17593ece02790dc972b2e5427487309deb040c5dc4a2d843208540c68ef490633ecc6cc44bd894e100c25e91130f621edc3ea88310a2a12fc75644bd894e199426484bd14594546346903aa29f13cc06582a321c945360b5845882ab084c0aa514b861640d20c2c055030a06a23dec7bd0f6219328a4c18303860c2c0df514584020d0a193c4f7064d450e3308b50a16308148585137807a0294898c01701b9445e27b816b03b5445636f852c9fb308147ec4da59b4a05840d381a90cf2068a886c4ff09d543ce0c683291de943b604b81baa1cf0c2488750e59c72146285fc7f90e59422e04e81baa1030d74743458587b220a42c2507d83060ba43c2505b82062f5a82ac49507611cd60e187349b6706346d94f17844e0b7234bc1d10d2e0cb417d42559e723c9478b853704a9411e185818321011eee1de87bb07c5410633286c0866b0cd408986cf09ca13a41fb849703f140be0518ef6a0533534145802a9fdb416c28b4c0d94f22872072cf1b0b7203941324b33820e0a820bdc66109fe1b7c6068b510d5a1abc0bd85770d1e0dc47f685dc8103103404042ff844e089417f450d9a76046467642ad8a1a2cca13fc27f0aca0ab2812c225053d2f6e25c820917b540760e781f08b7b175c2de5015881a1e8a5bac18d03fe2dd27f4c6651c550c5e18b8fe8924f40cc4935009882a14627f5c6df06992e5e0cc831903fa2e5c0fb8e1d1fcf12141724fbd83a23ef27e4c64f19753ef61948ee89b6707fc25c8db31c3a07ca7d9cdfb0fa902360c7808d1ded3ec6246847f03753e6e0cc8f70912b0ff487288950fa93dc60f98fbd03f10c4e1898264999b33342348f9f0966423a79fc5671e7d00162d68004874b0e941b6452f897214ba7b3c2670bb93cfe22a83671e7e19627b0c5ad04ad3d7e08e8d3a9ebb38246d7811b1a953d6621884b70a4d14ae104852a9e9b12b47f34f45839a07c2799c11304322ee23fcc7b11e26070c3fc46c388561b0a5f1c3ff17c50f161e283f69e5b027c60c4f218bd237ea78cc22304893c2e2538f2c9ddb13cc895872f0fae146276fc4a71a393a8e103809f03693a7e1018f029cdf105c0678e4f94b638e6879812e8abf157c1cb8001222e0d92717cf2f0e3d0c861908fe89c57129c2cb85131ec219ea70ec1bd0372017c01f91088c2b3a5c33c8e9e836f06dc74b86151d2506de30c86171d7105de25a8177036d356602a8029023201f26a7cd591a9d384e2378479073d32a665482649c23074434b8ede834712b423c81a3073d17062e082649c1f129c15b4dfb8f623e0c1f3467d895e0ba433e434786360d1a6fcc03103b2034a6acc27504fa09ec6be4d4f9ab209e41408d4e9ab3390c13b8d5899771a2c27e86d30d5d321e240863c97631ec478985e694b713c420b8518912b140c2788a5a8f77410480a4471866e03121eec47107ba1f221f3c3e707ca11dc80446c3820a2ec410184d509b20fc424b81f087d3102c3d187d5190e32ea0f2c1e703ca11e423d84cb099a0fa47f586c28e330ef420080ef09f203340e181e10f761ce439e87a90e3222526d9c18d03fe07da17bc16b05ed34961038bda9a3713cc28b447586163e0c78984748f471ec4789882488d71cf43d187b708d60f9a65dc519056e12f465d4d1588162d165f887d516892f4e3698bd29763080c5d84457893a115a664c4a719912eb624f8bac912f0ffc44b451d895a1472261c407098533461fd8f708dd70ffc3754cbf861617a435f4b4581de102c5a282b7098212f423581e5204a334265dc46f0f75321e26085188f7703bc3dd83e4834303bc2058b450a320c243ea86cf1e261ec42ef81a098cf0c2c7b34c6388162fc223ac1e503ce133423a4c53883a441a5a2c40b0a322fc43ea46bf9e263e0c35f86c1099a2d121c4c3890f71310e7d881a8986734940928db28a7b14f432a4b7d872e2df25f8c7b11e2603bc0f381e508f232ea5f0c18303cd2e8613a8e4e8beb17d40c184a70cca30bc8764b5f8d163e1c7a986051eb92d2e2bc8d1a87ab42fc62183d48b43109c643459b8b42166a57bc35d21152bce3488ee10c721aba576c3231fde091416e824b05360b242b98c5295cb08c4169476b8ed60aba2cdc59b0ab120561748814953b112c75149f98cc60b924dac2a3025d26ae2bf846506e5267621082b693330644171499381163cf24c8c22718c5026604c8ef8931b023477c445789de115a4c5c2dd0c9e0b3465f436b81de0daa4c4c24b18660a8240ac4a70b2e3f8c20d87d9224241f2088c04b0489))) (q (q (ReplayFast.packedGroup 6 0x22e482488689c7313cc4344e3590d20ba4253835509e61f8c7f687d902c205ac3e7872511723d24259913319b511a645888a910a238e42c882e910d2100c88387d90f9e0d5471a806b072e11a433e86630cca23540cc8333049a448c754446990d213cc2018851220e1f5c77984a71c6a0e5c8a688b900d60d543278e871f3211a424284871e393a1e2798403220e1f5c77984a7072e453427f88b89c730ba420191070fb21f3c253867f0cca1eec46a4e358806441c3ec87250f9e1e8417484a71e92069c66d816b117213fc6d24b379b7e0c9445a87a311522cdc5b9cbd911a92cde43487e30fb21f3c2538665166e19fc2c8830117da224a59bcde10c9e21a43f187d50fb620043d88551004219e41978e351126099471c88c5166e0a6c45888b301ce2dca71cc409054a404271ac23116c238c616d8e29836230626f0c8690fc61f5c7e888b91de6115c7b7816108ca362a6efc4551bc1376e205914e9b7f40cc4444db386022fd402646d98c161b626c5c8b106ba22ca69bc301009934a615d8e0690ab21546f04cf190d203344594cd584262d8265bc09f1df131fe88383e70fa93156316862b1b36046c7494c398fc21c6c0964a2d945a2f5a606c16b10d12f8e81a81830672220a420c16b0bd237823d1d033119911ae06e884083c313cc0e1840b01de11ac3d181e0951b0584232499b89760d541ab80a3076123ae18f834290ab14946ed46d99e6a1b640b5885f10aa2a3236ccddf1bc2165c2f488ea896b13f428486d90969239e18c910e9083005400d80a506aa008c010899b02fa2104437808310720d7403c8cf0908321044938f7511cd21061aa816b1b7e34a41ae80cd10812dd672c82751c692d1e154833e962312cc54ec35509fe3152546c5e91d7d2a2e1aa9142896b1a2c8af42ad88960d5c25a82ac950f07ec77a4a858a22084a48fc35506ae247a541c49d18fd29fe03c8ce694fb32dc7164a618d22143c0e88a9c916b40cc45a4a5f863628a60fe83429447080477a4a21838634dc3ef49b7894a417a48ece390a29246e26c8b468de3060c378452789fa149a44ec66f0dc522461dd85df18d520c608d8cd48f6f0de41ae83bd227a414c1f147ab8f560f5a399c5e91c61087610e85870fd11ca620485e910611b5e17481b8869713f436d834a87c31b4c660434ba09a121482c404d809a3f040bdd03314d5058e7f7829e809b1ccc0b1817b114601344489033143a246c52e434786f210142f483e11e7505ee448832f205e0d1c0bd8325122d0d1e174802b0dbe08141a5417b82f600ac36f82051c2905ee81788a3009a22441a383250cca29740dc8a6702f6104c52f417b94ba01e4257817b0b22406c53083790e5219f432787b7034e1c9c782839d06b62d4436b47b782c205ac7ab8a628e53206c40e8f050e520e740d3835b02c205ac3b28a6282f701e40bd8804868f224402686650db60c9452e8a67037301e42cb841f1f9e05ee40d881d1e0a1ca43db416388fa00aa026c38d02c61994448804d205e0834015903301422874125830b0b2230bc4098804809b0e340b19017096e2244026817b064a06e47ec802b05d2299c48b80e114be2e8c20c8d8483730e340b1817b064a0774292834700560ba40dc417b841e05ec8234891809a40cc4b1404d809a1cce8198a68809b24740268fd12066299c08b90170db60dbc36bc0e114ba297c5d18a2914c506e60708ba31b15013644e8b8f0056247408b8073009a12e427e85271fa240cc5308a630846038452f8ba314ba0d747508d90809b2e3c015891d113a228c039830b206629844498891037211941c18171009a06f632d915083733f445c7903314c6128401582a90c1a064425c84fd0a12297420f8597037214a40de8f3d0452058481b835d14bd06f60d88dcd1d1a442c7438c5708aa162c76d8e90837312e429281b9037a1ccc52f404d897211940518423076230e40268a710c021b5a451d033138d227635b889d114340cc50e489d832241440ff832f0db6058c3708bb91e2e0b940898db30ce215444518f351142227430589698b2e38a24b3c32f1b6524765ed9168868f30341a3491b8386131229ec5670a791eee0cc910483cb0f9c7be4073881a01ca0b1c1e50dc2058a37bc0ef05521c6423c87ba80e70c2c03943498f4e0f620f2ca5d14fa246c54381e515060d2454281630dee199486e8a211e962dd4361830901ce2f8c53f46f794fa2a0c37b89ca92371d140b141e582c612e482b40738bd201cc07781e482c7058c53e891d1506272c58686db1fbe246a48ec16312ce0d24015891d12360aa44b48a21136e2a1c83e8a84936f058c5888a5c92d3058c7bd8a5c923b058c1a48a85018a28840b1905b14b91bde015891b01c21bda0b1c3490056058c48e8969129e13f478180e10dee23d248ec163096e0d2427e8f031faa038401589b7123a2a2c54682a920fa297c7bd8a22936f00ac7d3890113a62754154907d138e3dec4db4fa79f4e45a681989169f4f00ac37bc0cd055234ea0b1d01702c50bde18582f686933e9c36f834914b9131e0c187188987130c37b84c71391459e26386f6a2cb070c85fd0bf2005411e107833700b13f0e2568fc29f8b0de48234f4d81de101c1bc81831f8a3d32378c4ad00f21bc28b1c2e905ed384e70987de9f2f3e5c7f04b6f840e) (ReplayFast.packedGroup 6 0x4be153812e8a6314c4762451b8aba160c28d87eb0b3122c60d891311a2111ce01c8f3e84ff00cc13f43dd88e60f7242ac32d1c21157e017855e8fe710443f940ed893a03b20b7c56702dd21060458bf6906f128c8a6426d89e22a0a002c26d00090c9e251832686cf159c1b3482b969e02922e1c0bf0b850f5627a83d4836712ac0d9457b89fa15ea3f9c4a115ed1ebe25790f086d710341b5479f854e1eba3ccc4a11efd1dbe02789aa8e6b106441547338832256a0c0c4f503011b662528fe28c1712a481845cf89fa3ffa2e5c4ff1e8514b620b8e4e8a3f377417244b5807a3bba235c7990fe6173a085c049045a432c085446987fa2512201c2330137026c79143159fae12647d14105862a041486043358c120cd2064c4f7019205b40ed435f9a6e0d3e27e86911ffd082e27e852d0a4e12e410741e187ce172c23a40a5a0660292097c0cb025d05a66c68a9c814b1e8c0f088d502d2029445a85510a961b7c36e88bd118a182c25384090bd20adc3ea8dfb06320faa0f0c0a50daa05a6052816903ba1e8c45a88a903c203141a7850921ba147c428886922be1a0c105866522910d3e06288a9106e07741a788bd150a21a40e187e30faa3c4c5ec88d50dc60c2c63384751bc20f9c7e88b2b03c616bc34280f301e217b445c88b31162061c329896f0b29078645480a502d222d441e81e1117a102c5a283e90616177c3c188d483c320f445481e104171b4c46a41e180e61b6c46240a590d2078445e80a502d21e8c105816903ba22d4010801b022a20f4077883d002a008406e8cf11a4d082e45490dd10a2070c45288b1098a3f0446a41e1814a22a40b481dd0f4622d40f080c5150a21a43f187d50416231465f8b72841721a43f187d51e261f643d081c3094e20dc1a78b2b11620de4201809d1cce2354125830b18fe3f4463384750d0a1a1c6f085ed0b221f7c45c80f301e2194c1cd818706bd078605281690a22077410a846a814b05a40ee87a3116a008400d80a5117a082c08a883d10d2102c25384f303c214542ef87d518c60f9618482a08417029445e820b02d222d41f2820710d221440e184691162100c7e5879f0fa90f9610583e5116211a61aa90a287cb1e8c05288bd094e05a445a840303ba140c1aa82b717d22fac71187d511660ef4278835d117221a40e184cf0d0613fc8af40a584163fdc105891f02d2077445a8021003604545c788b1107a03bc00a801b10a2029453f420b82d207743d188b50042006c46283e502c212d44588f35095610142cb86d908d2045441e80ef1ff2082c6d64469841a11a236cc7a3118a12d44588597116a10142558f3502d222f475c843f10d2346c23487d5040e3c4c36c44b590d20f940b08169116a070c25a88a5116620f420090be896b05a43d188bd094e346c3ea8f13096a1b6639a8850896b22f40b488c507ca058445a84091dda12d42358f2d1166034444944b5918a1024103883d1f8e2d121f2c1690f4622d41f288bd096a129c4348d1b0faa3c4c462840911661fe441e820710a21cd443444b5918a154445a854b063a2354305873288d311a4462446b82d2077445a80210036045441e80ef1b5d0f961f2886888d322c479a90ac8417082c42843e58042008c0b481dd03ae0d543b288b90a12231445a83590896152c27e8b8f096a3bfc428884111a905a63d188b5002a1544011854b1b7e0f940b4876f117a21a41c084fd151622e40be885508d222a41028ce108d61b64462446b89fa338400a885100422c3423588b288d321540b4876f10a221a41f288bd151622e40b58015004605f41aa8dd708d2405c6c544698f461dbc45a8dbf02d20f9445e838111aa19944288869151622e40b584f705d23c7c3278855002a008c0be83550aa2152c462860b0bd211a242ac1690ede214443483e5117a2a2c45c816b002a008c0be88b51b7e0e0446a85510a961b6c462860b0bd2370c1018855081a20f23b7c3251b7d134600a801b014a008406e885311b221ac41f8f7511ad11a67608ddf1d6d05a66df84691f520f946df846916f2237c43c8fbd02d111a66df83e5117a12e40ff8fd5097207fc82b84fd116a235446285e90aa2152c30587a3097207fc26884691ec513460c681ff190511a6462846911623cd44b443478f6a20bc1a344699d3e20f47618cf11a8d0f966df846914be22d41f2906710a222c420188691f961f643d080150036288c41e80a5049601e42c889b688c73e64168846287cb419c3d183e509a103b60b580ec89a321442688b11117113462538c0d01d90f964288b111172303445c8ecf116a0054011817d07ca102c204883d118a08047f943e58fb620043ea8f830f620c8446a864f0f4622d42a8854b07ca134427486b30d5e171436e88c50c1617a431086791ba9134618d832111aa143c3d188b506b2112c275868316e2400446243e58636066419088d5116a13640fc88b301ce0ef41f290010bd22312234cdbf0f46129c45a835506ae0c944548b3710a20ba42348e3500d638e428b87d90ede193c26888b909660ed423385912241134619288a910a222d43d184690ede193c25382e91c72145c3ec87251c6a01ac1aa88691fc242540bf859107664414288832f1ee2136427486b309a21aba3b7c7a3094e0ba471c85170fb21f3c28783570cfa336c33181990ede)) (q (ReplayFast.packedGroup 6 0xdc19e80b900560164189834280b711240ec89cf13a6446411d81a505d202ba021c6130b560f4c2e6403b844a113422585b90af2156201bcb83067a046c7a88b8880130014013848b091a0022018cbc107a62eda004c29505c9001601b803b0012001410e8043059a08c4113826b14de18b402d8031178e2ef433c8a988087030c01b8009043a09ac1278449091a0b6c14582470b1218c44e8804320c22d6476d40378c1a00ec0048005044e0874135844d089600dc19e8043059a29bc2d9805b0af215645e482310892123401586df0496181c5d2805902862d6421f404384d602ac5d382db0f2a1d0c5e48f250d463d845e04037807609ac01b80430f2a1d243be826b03b208ba01bc231000a0b3401d821d006309ac26982270156093c10f84e1089214ec0ec833d139e00ac01b80310d5d00de015844919360d0c22a80590ede3252018c44903b2273c43280310186138c26f844b089e0d0414c803717f603046fc8901129e1c2c0a2816500820c0c37640438186093c29d833d17f240a46058341179500ee5da8031176a0874135853b03b231f460a82991726203c12a8708806700cc0188ba680130014113821d0012034c02d8bbb04d6093c0618449091211fc0b183cf176e00ec8538043076d058e5dd822700b62ef430f821b151218ac5e440d39776030c13580ab049e0a3c5e085ad07a218745e48a890c5e2ef42ae85cd0fde3c947b0400983b209ac061824f00120a3c4e680050892034c12082cd104209446568cb902c6327a128c3cf12d10906018826b0156090409483d11bf2300c413870a848311246568caf17fa09fc1e98125193e442c5a140d384d6030c1278009051e00143258591139a11244e7848908fe0b3441083af0476274c4e5867906ba329a004c005044e087413580ab049e016c0048cad0a76076464b80d3059a321465c86790462274a069c1d90062030c1458bfd0df232f43a5862b0e1a27446fc82a917be0d048144009800a08740ec80ab006204a413580d30e1a1da4113805b04ae322419e82aa800b0874004826b0156093c0618bb303b2001463981291bf21c343b4824104a20a2c111805b18ea095e30f82ae84a3218c63d805b0c5631d430f89d0848331cc0618c77051e1522002c0091766087429d8c6f04d602ac06182511bf21c2c3848f2504ae31dc002824084af18b4127825718ea016c111828b0aa5095e3a98c1317fe0902128c11b04830a645c8421d801209ac055821d18f22ecc29981d90eba1df4636822f867a0c1a10ec22f046209ac11782cd015609045e2821d17510906224826b03b2273c127829d104208ec19e8319005508ee6488455190108be13580ab049e08ec5d38c07181614ec2998bf90ebe0a7c3868df91796045c094834103de08bc10a423b84d600cc11d87430ed908ee13580ab1e723c942998c21173614dc38f400989c6138412782b305fa08ec0048ba8847709ac12780c303b2086c4e3400984d602ac128875b0ee21d4c15a8221001214e4120422f8a4a2ff20b1c1630c9e29ba0b1c02704d6090c2b383510156088c224848d08fe016c118822f02c6058422a81bb12da06942f78b4d043b161c717853282c7009c13580ab047616c4299876102c62ca459882cb043a192459d416384d602ac09281628477122c2468fdd178908be59e8c8d04ae30520b1c33d152902be02c8b2c806f046c5c24027804e2fbc4db80371852009c5f780af187609e411d40af845e30a4616833d05c611241168c31006e2eac246847f18820b8422a8567131e02bc0dd40379756009c5f782e3008e30a411184e108961124227848d09a611fc6168037059a31041708755186211542b38a7f051202bc0dd896d0d5e26a436e8679134e30dc153805b02c6249a057c2e3004e2fbc11180af04862e2c61b8c0f0cf22ffc403865894ff009c5f78037059a29be27084d30d651d560138bef08e7112441042e1985a0b8c270844909a60b84618822d0d650b8662084e109a61acc0138bef05c6069459a8bd1027a067414482431d7a30dc1c6867908e500de01b848b091a0b82171c75518522d8c13b802717de08c41218c2d186e29bc5d581d905c60b34620867913a50b8e245848d05c529be0138bef136f122c2468fdc8eab1d546148b6304ee009c5f784e309c2123423f8b35024a08c411989b705960bf45378b6f122d29be224844f02f926de59a8c29185a2d8c13b802717de123423f8bab037607644d5c1a522311d565b1802717de30a413b823b985a0cf4118802a806f00dc5e8405b8b12016a117c6a31889009e0138c0e80b71134225856d14dd00de1a08c44804f009c3a18f39006e1c7c11d858700b630f414c8b8a805b00fc2cc4027804e1124016403789161234172402d8ad615946188c3b045a2d8c13d8794804f08bc013802d006e2cd45d5875517a102be01e844b089e02bc89647558892113c0d8817c8bdf2cc40d28ba88393161c0e487550bdd25be4b789ab04f209a46b649ab84ee25be4b7828104e6358a4b7cd7d04e239724b4c3d119410fb61f683ee92b710742108b04928b127c7f8491f923e106420a8938923f24dc2108b0287db142c24483ed09d522d610582149167125417142578b62095a179c5b10156095e0038f2f04ad0bc617982f08fd719ac795459982b605f22c1cc051aed) (ReplayFast.packedGroup 6 0x158c117892704320aa47bd8a5120fa131c58f8ce516311b364bf8ad50b56158c27c82e90d9a2b4420a830114c62b5c3328f931e151b363dd8ad5060e06b60d68ad08d2f0c04547422f9df608ba196c7350f5a3c5218ac32d0d2e0c5414b8a2c8b5740cc18bc30715450c46199819916be13647b8422f860e2be458e8213045d0c1e3a1830706221b344e043119f021d2c1888343060e06443a18b8f1422158c2788a13082a1d2c18b8a17142a129c28a87db10021f5c3d487d50f623c4c4398875040e249c1b58a0b0b56273c1538e6f0e6a3c5407388908e971d0c4ef45ab862216aa3a1ca790e8516ae77490b504b2136428f85ab1dc109ae0ba826a8e873e041838a5f15a6158c3a68927019a1d2c27c8307083228dc5c78ad11dda296c0b087d70fb21f843ed87a90f9e1c6c400831903221194558834305ca129456a86630e861864531474d91ce0c1a3a5c31d15ad1d266c18d270246366a1a4c0cd09f20ef43fc8348860f11f4183420d841a3faa3a3c1c3146d1c26635843c860f29e418346f98b9220a236ec231010e44d2183c9df15a225fc18386dd0df10c1e56a8ad113be25fc18e8ad70cca3de43ed88010fc21c6c3eb87a9117222dc2b184f115a610541838199063645143a18a63037a1c223a1c563124e033456985c91e2a1cd4097882911360eec2ef80e718d62b1a183cad112fe2b544ef831d15ae19942b184f1082a3de43eb87a90faa3e0c45c88b7146e0c1c0c18edf0612039c1a182a10422177c38686bb14c6132438fc0d11c491c3614d82dd1832096c15f86ca8e17044c5dc47098a3e30647db91371a251be63e5834521b228da26ec4dd068d15ae253856a8d9b21d44398b9683ef42f403a81f68d2b193c715469389e628aa32cc09d183118f61a18619832227e430c46318632124a30ec2dd18320afc04b808b0ec518664c582311c6117d65fa85f4822330fc16e809d058e2bb40888f3c8c2b08cc2f74613854e43922fac301144d17be04b82448ba30c0454945cd87ee02922d8c591164d06b655187e30faa3c4c2888213146e452c0c181c3018a2b5c493868b139206b22d6c4091bf516ae166828c8b0f2fd42c0c30112d9041610081048ae30a9c0658d728ad726743c58b468acb40e47ae4563a0662af22aec4fd2229156e2e182f08a930c6416e4217842e382229fc3290bf6434229dc53b04ea390229dce4504ee356a26fcb7504de137a006c00d002e038a29ccd2d19b206946b945378c2a39f2159c359056514ce6bb82711cad0b8629982e11cc114ce13482771ae114c61b6829c89bf2dd41348e3e89b7136c13782751be9136e6f282691bc512066618fad04d2391a1f7c35706b20fbc052447388e6120413482791c6d120672182731c6511ce13a827d183511ae2358d7304f2361a235c28104ee39e222bc2c31ea90abe05982ae889702cc132443f873a426a1e8c4f512890e9e1b6863c874b37a44bc430795a225fc1838ad4873b19042c4864485670d5c15980a486db17ec0528480803f070c0c18f97222d004e00f801286272b544f2832713090c1e56b85f5146d0c0e1938f6521550b8e84f827704d235ba170c2711b050aee15d8b6904e230aa15dc26904ee2d92008c01d0022038a15ac44922190ace21683f0855f00f407142ab857637da14cc245053204f401e87568533091414d813d096909fe095811f186509ae10380910369095e0c7898c84ab1a442ad42518fb21f3c3eb8ef3094a115c1cb867a849f30e46cc4241837606d40c68214847745043f940c18ac611ac060422f88e2294210fc59905a908767638cfe82cb0664197810882c72d447b68f5681a712b43d087250f820e72060c563006a0d9203dc07b0e9e001a057c53f09b502ae27e8bbe80b729b44d2849d094626ba02cc6930d2a3e4436640518ae215bc7cc403b840e44ea01bcf59041d00ce0cc810303f100c61048d08801307bc09d8214800b001405586a3006e0b6a002c0ab006e00cc13b803b0eda1d343fa874b0e1a00240028027044a030c14880af00a2016c02c80c107a20f4c0188c9f03b218ec4e84059889215c406083d100b20db45dd85a703b22742060c5650ba1016e309861d178a32cc0ec805b139901460618291006611245e08cc503b2203c5ce80c113a2186465780590892273c225844f194227342b5835d139614c41d682a900a23fbc48040c1889218ec2d185a7195e0db412889cc815f00dc12340ab801200dc019827700761db43a18f39199e1d1c612405b88920f4c65280598ae20e92021c3a719dd00ee01b8247006e09dc01d8009180e300c3098c03174e030c14881d91816274431d854917f900ee01b8c0b0d460b6a01bc03709c2122c24684d30dde1aca01bc0370012001401384890916163c01d4037806e11cc004805b04ee010c01881d900b202ac1218b491f6226ac64540ab87a6184c652405984622742021c009006e09dc02c824303b22f145948bc10c26010a02dc243006e11cc13b805b16522d045a481d907a6016202dc60d006e11cc021825100b6327c31d8caa80b711cc12883d3195e18ec665404384ee00dc239800900b207645e28bc100b62edc2b1804280b704943fa876a80b308c44e64037891612343778005004e00ec2c08243050a16e4112844d0896112413b8a711f623c9c02d8ba9176a))))) (q (q (q (ReplayFast.packedGroup 6 0x794185845117ea2614181864f0eb507965fa8053205e28f20cac0a51fdd026604e86fa812316040298d3717ea2b8a029d0330f2a17b476787d70f521f5478984f700a61df43c28a3d0b0e11b40f284750fbe261426486870d0a177c073817f0312061c04c809118c62b348078ab715860d743b64091925a024415f817115860b5c65b86968123039c2ef88c711962334464892d15860d845668711085a1f9c0b08b810122031a04cd0330bda1e542c389850f0a3b3c3ea8f13147a1f7c0bf847501ce07942ef84f70efa11b434286870d06132446388cb0fae1ea42c083370dc62b7c65f85e515862b3429e841502c207642c283d70b8a0d743588ab709aa32dc6354053a0660c0453488cd11921e542f68ecf0fae3bcc3ea8f830f62014c2c084f708a2110c19b809903320cbc1898a870a3e24b43c5856116c21e7c2ef87af1d0a31343aa832f0332147c22f87ad03f206540848113046e170c14647af8bbe0cbc0cc850500a60ce435c8e7d18921f241dd87ad0eab13a434e81950eaa04223d6c32f0332117c0ca87ac88bf0cbc22f47ad89d6042435287548f3f0cbc543892d0f1606643cf83390d82198c832479f9cfa39ec2fd8633159a102c73b4561833240cc3ca849d0b0213dc19b86e315be1ab448d84210c9e07e47b780e703b22472189c3130e8e193c16ac4d909d21582169c2d305a91e561808a9717ea2b6a3c5c8cd11920aa40d68ade81332334464832f03320704265874703f20654073811300ea2b340ba911301322ada3c2c30b14791df60e18a3c8bdb16041808ae317ea2a6a1b0cecf0fae1ea427b83fd0bda03c429e816d03b20b641b08eea8ee30db41ac906901491db60668ecc8ed7138c0fc47698602258a2f5c5eb0bda1fa23b0c8fd1346376c4ba475f860229aa3aec18d20c91d560ba87548e233b3c3eb8ef3093a13dc3ce87ed08b202a42b380f50caa1f4c38846dd813a3c6436e475b846230646f98093043d1d5e28f8fba8eab08dc16d47538352049c88b41f3833207ca3a7d04507410b4e6cb82d28a7b3b3c3eb8ef3093a1fb429e84588e9b044c879474b958a2eb455c4747865e3e6a3a1c1d106523dc22c0cbd90b011b861808b5f14d116ae2d58cba8d9f197c32d82c1073901be24f9128806300c411885450a9622942d4806e8d9b121424c908a8d2f193c1368ab6888b0de41fd84448ba305d487645819f8216022d5c65f1ea60e74358458b860225ca2c3ca3d17c62b6a2c0c33706621eec66a452189ee3f847b48836898b1a2c367439da05a1754336434f832e2f9a1a4c40106910b0630480a51f21035e1a7804c80b7021c02d85f90b56016c04380d715aa0d3c2e840d78b56016c04380d712fe0d3c2c040d781ae0b0456b85ab00b60d7c04342c180b6021c80b85ab06be28dc3a384c5156106b65f682dd0b3a168c160855904ba14c206bc5ab00b60cb42d5805b010e1b6c45b88b9060201342ec832f033214240de85cf123616f427081f320ba321c1ce85210b15016e02d80d7060e0cbc7cd81d115a9016e06b830700b63b4c4bf405b81ae0c1c769869705d2035c0d685870fc61f643e7805b010e0c1c1978f9b09b213a41808ad714c629cc32785d90d651a5e06b830703320cbc7b881d11545117e0f582a0835b035c809808681af0c1c06b845f035a26a458e8a5522962c920d6d033060e06b44bf40d79f56021e04083070d9a2bea040c30701021a5a018c231041200c404e8087224e05c406b469795fa08be180822f15a90cae19586d31dc63d4c7d74081a066020210bc09d041212e437d40d781ae44ba040c2170b5602045ed8697116e22e44b38a368d2f2f6449382a90ac6106456b830b0602013460c8bed00d6028c2c890ef156217d638987171e261e84709452da10e093210bc5ab0102158c10b86e1124e033415487430a5a039c34b8fa50be91a5e3f182a908321f8438d90ef00d60c0434b474389f2294456891111f4a2c6407383bd0f3e2fd454746e1950e17d45438a36842f158c3a18927019a0c1c0ee821501021b845ec86e3042d1b8604085630e86249c20c85ab060e077410a874b0dc6389c37084408e97249c20c86f7019a0aa4337833115a214b40738c71158d1d0e04085ab20660c0404e86979832298a2c3c69715a1117e8198aa2842f352c5fa80e081ef164430d408181ee16ac0408217065a2b4a07bc5ab0102269c590821701ee294a01bc03719c103de0e18ad301ee2c8c651830b0c9e2acc3d740818b5602042c3897e810302042d582171b662b52196cfbd1a6d020604085ab1b66085a040c5ab042e117c817892703320e0415484af05d20cbc56b866503722ac42b184f9065a020456344c79b7a37442928dcc865b044c8678ee4810317a404083bd0b220cb45f6804c88bf16ac10b83070ac61d0c493820f146e117c26380ab158d1d0e3a382e91f8228dc56b81830f0a13141528ab10e6b44e4026445f946e117c55842178b56085c366cad306022fd454846979f7a1a5a10bc5ab0d9a161c36685ab042e15ae180822f97ea2a4a10bc5ab0d9a0c1c2b182e9045e3de43f0871b0e6a249c10c82a90ad63b5c18480e7145a085c3718f790fc21c6c4938ed701ce0aa420a82e90ad60c243378c71087a380a39ac6cd1df616ac18383010d9a084c0628bf5144d08be2d586cd060e) (q (ReplayFast.packedGroup 6 0x1ba036cdb3033e085c036892a842f067c0e2cdb3125d067e7e08db3006e077429e802d066e34dc5708ad70bb21b6c80b84a10d5a082c55c91530c9e0fe421480cd06ba067c5674037806e00b40e28217046e12e46d984fd064e40fc1048529085628c43b68a32864f36cc01b81c5122200b46d98237042e183429e8081006e07141548d37183201ac0518a31083e28cc3d287f2846f00dc0e28db3005a08dc174895e846f00dc0e28db3046e0c9c37d8a30864f085c306853d010200dc0e28db312be05ac0168799146508de10b8037038a13f419b820f1b66244411b8a31096e14a460f8d36846f00b433286d712bd085e01b81c5206628ec8198037038a405c5188037038a40cc10b84b90db6014c29384290a7a28dc1fc8d370db600dc0e285cf122242a432785bd014a08dc446905d0b3a2fb211bc02d095603341ae819f1469085e01b81c5046e28ec01b81c50db614f402d821712bd08de29e805b006e07141af89610ee2193c36e41c5812240bc193832d03320cbc0e289231a6e06f441d883d06c5071669b81c506560cbc016853d00b605ac15482e9046d0cae69b832d037a0cbc0cc832712f221444268362838b0c9c0e284fd06563a7c1018f7b15690cae1958327038a0cb44958ab5118223140cc81bd065e0d2c151804d06c7147c7db434b865e14f402d802d05d205ac11b8d36865707143644327a05e071429e805b005a0c9c0b582e906560cb4495879912490cae29e805b005a0c9c174816b0cca1bda193c32d11ee0cb41c681c50a7a260c154841f1bd20c9c19c836f065e39fa193c2a9184d07160e286db0a7a016c10b901706be25e20e2c6db1fb614f402d81c5042f085c3b841c5a02e1b6c29e805b005a12841af88f712f637a40668413038a10a44be819f042f193c34c41c59d661efc6cd403789fa14f40168037038a021c19384b9207e082429585290e8a0fe42159153042e1d545268a4f0b2e1b1a193c1c5064e0d2c29e808706563f243b8432b9092257c423832a86970c9c6d98a3e864f00dc1018bd3006e1b0c27e8e9f0a7a0714043832715c2261c55c8acf0dd62b12193c741006d071601b86db086a149c2429059006e3f6c1af8a3e80db13f47a08d36806f01b43458db309fa1424369803720a2457c44385ab1a6d00de01b868b0da634144884037838a00b436984fd066e195c1c0830912be00dc51d85cd1461071634586d3066e3e3c1a5406d80da36cc0e241c7814630620e2c8d111aa259c51f406d9b6624bc69b8db3064e14f402d84f7005a2b8446788d3130e0aa40b582e90ee21944329915300da0cfc184823680db106406687870f121cbc3d487251e0e400c0d38593099607140e3836300d9161e10f8df2864f14f402d86db202e42a4327892f005a261c0b582e9064e1f1437a85868ee313dc3b8802c8f17458c0164785805a12840b590d28efb031c1d8477182d60ba47b5847b1e3d161e2c3898682ef05dc3a7c18d0e9d1db644b8a348eab1b6c3698a588e9f0cbc0fb4735a1221d92388d05d09911bee18087348def01e40d386f5103e34dc378cf9310091b864bd88f712be178c4be46dda04e34da364c32d13051a668548d3687d70fac1e046978802459228dc60f0a3519a601e88b08ccf0fbc5c0453f822614fa32ac1351ddd155620087f8896b0d5c2aa43a38d320e8a099c133096900ce19780328c8f13dc41b45f3860e27b204cc7e3005901c604c80708bdb12ac6d241b3883e06ca2f1c3ff0ded173615488348b17101c378450d94ee143408f8830876f33a41db45879ba62ae21fec11b19cd08be6798364805b0ff4016822e8b0b01442d4456b9fa2083a2b0c66f06690ff61fe853d9a6e19847c68b5088db1b6c40843fd8a7a00b456a8fd108d90c4e1fe83130bc50f061de83c08a7b11b47e8802d0ad511b6236853d130a00b402d84ff0cc23b842ec858a8a7b40cc2b0853d0f2a452c51e453da06614f457145618ac200b402d846d066e1d1c2748301115a17645344581865e040c150829b0be609922b0c199066e1d0a2aac5450aaa1dc229ecfab08db00b40438fd108d911d61ab83590b99016602c86c888db40cc4c2879508da40cc23a914b15c511b6819846c88eb40cc23a8a3c8a5f08647bd447588ea0cdc01680870dc60cdc3a384e91fc9132676a88ac88eb0c94236c02d010e13fc46488cd0dc111461808a1c87830fec724436583a20ca41b242c18cd20b021b2c2ff02110d861fe90bb0627259428c4303809e0eca12cc3f101490796112829a80a710d42974031893e0fec3db402d80a600c469b802d08a2079412c830315be405c36d8ab71d423a2c1ae8ac286072b0c066841918322fb4051806b0b222adc098849f06ba1d3a12cc1e500a600c42288259202e1b6c750833d156e4264561425985522b7a048c4b9031a07fc1978ef117723c5c08980a51c3900b6016809103ca2612048c0910616070c01884f702d60f040c190ab14421ce439d872f1de61c9406488371f86159c1b28797101619543238667229100b60f2898503ca05ac018805308a234dc51e832f0f16096419c8c1905ba00b46e54259865e05ac228823798320b740168dc883cb36cc02940318062014c69b8bf5125900c60298d3703ca12e410482371192415c018423780a620ac12c8c4b0db9079604880531a6e) (ReplayFast.packedGroup 6 0x784332830b18ce0f9c61181e30d06177c073817f00da027430d9025053e09142c8867b0c9e40ec0e486e322061ab20e4c09d048a08d430a861b056616742ac8263039205c478e80ad092a21020e4c615013a1b34063899910821c72036c06d003e0cdc10a821b1fa601b400f8337042a086c0f0815f01321f540f281c318ce1a1c016830b18460f9c0cf90330c1a0c0419e8917039237ba10dc1e102be02643ea81e50386319c343802d0616308c1f386650fc21e343ec87cf094e19fc19f8df10c2e0c0488d81c998c607220f0c19f20661d7a0cfc03700da007c19b819f1832027410a81e0833f057c0168099043619943ec87cf094e067a10dc15f013207940e1803720661f643d087cf005a13cc2538c1917da071c035809d0b222ae4497841d073e11dc7c583390cfd0796819806d08a200b4819815f01321f643d084a700da00dc00f833718322fb40e3806b013a16445188215122210747fe83a1146e0d74519419f9f2619fa088c3230221057e00f90331db200dc32c819f0d6e01b400f8337042a057c8198ed903c306f419b823117da27f4371863b0b3a18bc2d1909d07de089467c415f80da007c19b8215033e1adc70a86e3206622ec45e81bd1db208c40af8bec839b04d414f41a18d4615a484d419f806e007c8198bd915b9057e2ce85a319f24272036c03702be0c040c3806d1125061e0c6832f05ca12142e88f170342061a0afc32f05ba06343a6815f058e1a440528365009617ba0c3c187033d01b61978f1717da071c03684b51e6906860b882bf0f25067e4c98762830f0cbc0c6817502e21d743a780750ec612540d88bf682bf0cbc78b873d090a1d3405281d1031a057c0dd809702c902060ba8e6280db0cbc0c6861c806f01b40168337003e020410980c5006e0c044ae4081860201b477d81cc80db0c040c3801f00da183419b86b70dc6020410c803712ba43144b141878602061c279819f006e25d44ae88f50d163e1c3378609034225aa0cfc301033e073601b8962833f007c01b8301066e086418a897480db00dc3b4806d030e020418080990faa00dc0f0895c810300dc3b4801f066e14ba036c06d033e02040e681e5216e40ac2ef8609133e0fa44b041e5806e17fa0e6c8fd205623ea0cfc01f13623eac4d64187806e007c44f40818102061c4c390131305061e00f833704321d0c5eb849901ce044c42a80370ec1020600f89b1202626b201bc01f005a0cdc04086b7030e183437180370426067c238899712bd067e00f8337006e084c04081870d6e18343718bf5033d00de00f8337006e1d1c1978efb0206073c0e681e510a21b2c60c42178bd216b20cfc8f7055238220c3cbf5005a007c19b8983030e084c4af80c50462306464791372141061e5fa884d1306007c19b874709b213a401b8ef50bb206f4359845f0cbe0db201bc337003e2fd401b808109e61d1c0e0832f01321f5c3ea87b1043223dc7998bb912fa039c2058dfb030e1ae41ee900d12f5061e205802d010212f470b8c1f12f102065fa801f005a0cdc10b8213033e061c345808117ea00dc10b8f870bbe182404c87d512be23dc80a897c842f061c337801f066e066419982e70e8e158426c81bf814a2d7a0cfc47112bd00de5fa8036830f2fd44c3408197ea01b64c38fab130500de4c0801f805a0cdc29e80370a0e070c03690dd00b6110c25084f70102061c17481830f0a1e2c3b8801f05ee148439087270676193c3288f13100232ec6ec915307a60f341e784cf0c46189c2d786890b2619cc3fb87c707be17c20c3cd371b6600b401b853d066e13f403690dd030e3d644bc8de91d423a2c19e8eaa830f00b401b853d066e01b486e8471046230643ad813d0a99020669b853d005a0cdc01b806d21ba016c040830b0f1640cc25089830cca1b6c21a85d90c8219142ef859107ce204c16f867a810340cc29e802d066e00dc03690dd00b602040b587850ee21c8c3278ef319761d2c80b8ae0810334dc819802d066e00dc03690dd130613f436d84351e82173c2ec90a910be2174347843e80db34dc036802d006e061c6d9830b0a7a0204493878b11ee249460c81c700d6067c49141879a6e36cc29e8081124e13dc01b806d061600b40ee8337037a24ac25086650db607142e785bd0bb242a405286830c9e3ab4416882f1de61f3c22d867b02c216444c88c86810300dc036830b005a19940e181dd0a7a0cdc0df860d00e6020415484a10f1634dc6d9821704622fb460c8f8d0b2201ac11b81c70bde022c2a38f3504362ab445788ab019a10648778e1f0e261c5438b80eb01d23c4c7c186bf0e5e1f3c3ef8ead0bc21794064867b030e1a1432982d88437107c10d85f50261086e06181d90436131c12d8fb8846f083c05583a51c01085e154860d0dc22aec20c81c71f1a10ec8408aae837f00dc036830b005a19940e1853d1a6e36cc0df808709ee1e2c4c18ac1038e2fb455a859106ba01bc7ce8898837f34dc01b806d061600b433281c30db6173c85486830c9e06fc756846f105e1f3c7c9867a838b1b6c214820a80db00dc0ee84fd0a1236cc03681c50da61a2c8af8d3719761ac441d86ce838b01b40e2419fa0f63e745cf406d9f8236cc036803722a6178c56781dd09fa0cdc69b819f15722efc0e3820e833f00b401b860d0a7a02040e1907b1f3a))) (q (q (ReplayFast.packedGroup 6 0xfa033c64f210500fe01f80671ef21f5c39787d51f060934097831f09e60c9422f81e30cc6177c5338ae101961aec26681db222e05843798086849b04bc5118325125504be097803f807e019a097c067049a0bb418f84211ef21f6c40087e10e360b0c0cc832503c6177c53582a7025e188c07385c51f7607e2176c24d00ce045c7bc87d51f060c7c0ee801f064a117c0f186630bbe1b0435d84cd0d061a1c18687810efe1dcc3bc82ed0a420a9c7a742ed822e007c53482ed01c215c2126c067049a00fe161831f007d11be200846e822b008408a43278da20c9a199c2591db907de0fb833285cf045c17344b5803e382a228c13d0cd1100e18384508703155c25a43619e2e147a0adc4f106c103061e980c0807f37cc3e6815b044e066460c82e5007e121403a859903f22a743ab424d863e09348a28325125d0b0e327866109ed0936192824c83473de43ec87250f421f3c3eb8ef30faa12a4280841b0b2e3f3c0d1838e849b3de43eb87a90faa3e0c18f9145125a19940f185df0d76245c28390eb0df224920f1c2dd057e06640cf8f1705420a7465480750a82100a03ac113014a01d2036c69b143d019e036885710b20c7c4d98a2311f623e43f187e10e36260c7de81d10d2225c417d82f90196097c13082c3058a09340f18066849b215c42c80e700ea04b40358c6083c708cc0f182a10b12091a0f1c2330ab2426c627803f20da09342b68d4e80db0c7c1a28199063e067c78b81bd0a5e14ac036885f1daa306411882dd1a26068415f803d1f760422036c6930fb21f3c3ea8199063e067c78b850f0702129c332898b17da30641728df3090a00fc03684ff153a078c2c2438183320c7c0cf8f17037a216c76a838103f23eec0d082cd05b90e06073811307022682295c325130e1a4c3f0871b0faa10840cc8325063e14ac29ec1f9039e14d61509089053514ae07381130a5514be511832511ed14ae097838112d5078e22481bd03c514867bc87db10021f5c779872f0c4a148421090d70b8a22b4183816b0c8e445c80180cb018114867bc87db1002245c2838c111249141e20a89248a07108420d892289ef03b4183447b8b2e127427987df1f1611ec1cd84551c550e3e221816b0c8e1f1c1c781a889eb142c53d842d196a041c24484d509ca1cda26ec879003e237a267c01f13cd13262058aea898f1dd438144c39492007c4e144bd8226242224fcdcf1d12115474c415583ba055224cce2b124506ce20f80790f9e1e8439285ed036511e63e184cb0f5511c641190a70c890db624f836c88df03bc5f88713019e26d21fec3fd19bd11a602d8a1488bf0664832406386f2101c28184af030603bc7a6858b100619dc261406180c2018c780445b9f522a9a202c597080a1372228ca47003e270221fc01f137110ee490801f12050f7e489801f11fd0f3e520801f13750f36498801f12090e960e18a2e873f1504864439d881a2fc21c0c40d1e410dbe31583ee86db13d48b0436999da38041cb8e0486cb048c0948cd286c7049c690435f830612a468e434b84b6251a0b9c1730e550cfe0f68212866b100420b8af486570cac43b433396122c3c58b83fb16350cb612382450b123dda0fbcb0103ed0cae00f88dc8327064c7a2425986ae0d6412c432794ea40b218ac5db07390a0e05982830e010c4e485801f12690c060c681f885ef2bfc00f8a1883eb08640fa42e7883e247a16fc48520a9045600a882b01b901f611182de80cf33cc0fc4065822a01940334029805201f2032c06502290b7e2be836c85b30a2409f80e0858f18b40a8423b84760ace20b895a84b711a44a0423b8476105449d423b9282106c49b42378aee423a10dcaef15f20d7457341f797322c1c2088b1283cb104449f41e1996a041c2fd87e709aa120c82641c9937a26ec1ae89c0837f15e4240417b9c16275a0afc3bd02bd05de29a8a4282bf141c3e487390f66179a04cc01f01960344499403784762eb2016c32f031a3e240bb401f866e00b400f8037033a0ba40af809903ba060c1098301037e452c5f190350ff6016c19d816103b213fc0bd868b039222b46668d3a837f007c0af90331db10266180809902be228204cc7bb037e0cdc00f8037033a1d1c27484d901321b8c0e486ae813306fc04c87d90f9e007c01b815f005a0cdc0ce8747039e0cbc0cc8ed30b020b9478b82190cc612d40fb88050466192a0dfc337003e00dc0ce8ed302be3b620cfc67105c9057e01b802d033e02643ec872502be060c0df415f83c21a2c7c38609014a18142ef802d033e2fd427981bd02be00dc174819d110e28cc51a84c90626016c23c888283c32fd40cf80990fb21f3c016815f006e078451f41e386d212cc8388710833f007c01b819d066e057c109802d17ea067c0c181e30d163eac7c38609018a24a456c8ac90e322afa0f1c037033e060c5fa801f066e00b479b87df0e761c940dfd0211e91067e5fa801f1472057e19b801f006e06743a384d9065e06640af866f066a0b9c0df415f866e007c01b819d0e8e13a40af86e3033e0b520afc037033a007c19b85d920261d1c27482d5115a057a0f0c6650de1072601b819d0c9e1984076805a833f3f940afc64f0ee2016a036c2310b0d00de0368bd9006d01b60cf81e5038640cc0af80990fb21f3c3ea8f13005a129c01b801f066e) (ReplayFast.packedGroup 6 0x842087c1a105b503860c88319033e3e0471480e081eb3f4400540f181e2252a079c90d007e2522078c915049a243a077c2b305ce2c3c2098b1681db3c5c11882dd144a091a033c3d100ce1652075d0b907fa047c0928d2681d3023c66340c98c720dba060c4170842281204fc4a90306310c863403583661f62005cf8114f2027c01a8307093a13cc28b87d90f9e03040e1800b0f3a223c08b83191746324c30c8ac2806f0a44147823919f1002e2798307093a027c28b87d90f9e03a456f8319001618f4533400b813e03a4183849d09e600d428b80c1063a2b840c88319033e06f456f8665118622fc462816702c21f5c39781c301923bcc01b87d90f9e032c232898b01020b9416e8ab51e1e313c24a82bf0016022c2ac8025159618043dc40e9863a03b457188cf11a600d4210830702ce058424e84f30a2e1f5c39780c1038603243f0871b0fb21e843ea8f13013e007c0c880ef14d6032c153810f026203ac074806b0dda3be43c08ab9061e11ea076c161013e064418c819f01c2027c0c88319033e00d42108161060e127427985170fc21c6c07680f308ca03c2079c191093a13cc28b842102c21f643d0859701e63fa2078ca5d01960a9c1678f0e81db06442108a6901960a9c078813081832464060826709e60c1c24e80350a2e1f5c77987a90faa3e0c01f801f0daa03b43f6845906a2159c51d8a3d110a28fc21086511466033444784cb099a0c141ec8f3b0ef6171c3f240ed82c20304076809e81df0c1c24e84f30a2e1f643e783190c7903b618c8191033e03866f98bed08ca3b6a060c035018203b408b803f143a032c15380e11b05030606080ed807e28ea060c307006a127427985170fb620040608117007e287406582a701c228cc2b887331b8a19e42a740c1807e28f204fc319006a144401f81170925002e20e87d50f623c4c4128bb101de27241e1824f0312094400586530ca217aa046c16b0e721cec39787250ea5020611980970a5a020201dc359179e029201aca79006900de113822305a500d67c0831d006e0c1c046809f119e234c49780c1071a00d401d8986806b3b3c3ec87250fae3bcc39787d51e26070c24e816b01da060c6ec9117006a191a060cae1060e3b3c3ec8ab90182239c4c340c18b2e03b40d186752129027e1838037011a3b3c3ec87250faa3c4c24e809f1256230446280c1156a00ec4c1816b206a060c6ec83090352039c0cd806b037a0b7412582450e1a0a6c11982bf14e2098c05640c1893a199476787d90e4a1f5c77987d50a02030447389828183060c1c7409f860e00dc04680c101ea0c1c76787d503863c4c24e809f151a1e740e38ba2813f027c1038ef702fe425c88740f5860e3b3c332849d0fb21e8427988e712460b0c281859701ea165449240f583220c64491816101e711541d080f180d63f9c0dd40c1860e00dc01f851103b60c640608492806b19440d48185015200d46ac40c1811a0e3476787d50fb620043ec87250fae3bcc3978f831e26070c24e80f102d603b40c18dd9222e191c30581a901ce06140548d59018619e403586ff02921c3c1fc80c101e903c61c686651d9e1f6c40087d90f9e1f5c77987d51f061274279815701e619ec078879d08b203044be8383084e041c1fa897b0bbe3072060c5e916e218843438281018103c676787d71de61ea43ea816d02ce03c2079c5911bf903c60ab884b109e1154078897d179e13541dd84e507aa25ea078c6530ca219947c1849d088614042f4872916e203c435f81df01e61a1c00587c706fe1fa20abc41512f500d601a86ff0dfa1b94110815683b70c1c01b808d0cca3b3c3ea87d90e4a1f5c7798f13093a13cc0ed81a31fd2165c20d884f1096078c6f4845883c73b3c3ec87a10fae1ea424e816d08aa0e6c0f1897a83b70c6424e897902d6060c6ec81a901ce01ac4c4408d9d9e1f6439287d71de61cbc3ea87b11e26070c24e8443003e2b8c46588c715be24b418c910f130a05ac07681831bb2445c32381a901ce030c2b3806b02920fe40468427159a2b0c2f4900701a222541bf83050d0a1a1c811408d8632262201bc03f147e244401f8a3d0cca22244438a3b060e127427981db040e09ac01b8ea3011a05c401282550b421f5451a8f830bd2439c3604037840e28f451d8a310a261f5c3ec8ef30f4200dc51941db8cca00fc4af8ecf02d6068c3ea87d70fb628c47c1872f1de62004050864703b6177c2f48a3506322cca0edc03f09e63cec26681db1466105406883d3143a16c431041e383b2078a12ac5150a26102451885a11469043e2108612807f0bb401f874d05da00fc879810f065202940e8869105fe312c30a825485db093400f803f1152061a16ac7bd0ece1112161c4991255093618f8a29007d04be0a183ae807f04bc7de812f007e144400f88a9114e0c4401f801f12ee0934288812f05aa1d1a126c01f0c9e19840768aa2825f04bc0e8803f0a221d1a0f1c4f30b2a0d74207826d06f60df40b383d70ca2194c1df412f83c604bc01f8511003e229c126805b09fe1984224850f065e1d1c0de84e91f76172c0728530849b00fc00f88a7025e143c28880ed0c9e0cbc3a381bd09b2138c2748fbb01ca175c298412fa0661eec01f85110dc6078c0978fb50e8d078e01f801f12ed04be327866101da021a01fcf850642)) (q (ReplayFast.packedGroup 6 0x396a080ce95050235ea06fc27304f2396206dca43003e26f2064cc5120322eba055cda71b22115469940a5898e0baa046c0a5011a02ac200840b162d02ae1a580a592860294204840d127d02964a1893d08422c4a046cb1b04b6105c58a40879cb609dc6b5403b8bb200aa01ac01f10cd008e11282231a3235340154021851a11cc015401b801608948374015871604045fb400b802a02040058015010e05a445e40158016006c00a801f111600fc54584dc802b008400a887d10d6002c27f80230f4500867e8800a80371e8c005801b007600d40108a8b02a900d600f800b03460ab400a88e1001613fc3d18b11151606a446b803509b900ee00d8015001613fc3d1886b10fa0084011cb11151606a4437881509b90086156800a8037077400a87a30a961514010801b031200ec062882b0b52186c109401b804221ac00d800b0f4641f47e881a88043077400a800b003e00840d18023011a1b8c5c388a8811b005400f88e10f4602942a58545022a02ac46c85a911ae03342cb8d42804715ac0054021802a007c47087a3003619940ee800b09fe0d5401d80c51056235c10984dd22b613cc34a401b91ca007c440401586ae029453d80150042002c052835900460d5c00d808d019202b48a39078819718e46ae40c9811a02940058fbf06b200dc5f285fb070211d410a82930cc2002c27f835522b62d84268408d802a008406e808d0bb2066a046c01500420374015808d01920b82046c015004203740cd40879516002a041c6791d31002e043801f001640cc454400b810e020c0058319201622f2043d03310d1020e0528355002a008c010854b0a8a006c0ca808d084616a4043887f010621c4437910106ba036a043c0cb032a007c04380df11c5032e0ca882b01be068a043c195010e007c052808d022a108c1aa80cb11de238447480cd06ba1b7c6c840cb803e02940468423032a032c46b80df8dbe037a065c01f0a8a152c0ca80a5011a108c2d4811506aa165c06d87d1006e00ac36f80cb1b3d036e71085251d690236415810504b20fbc14b80db011a222c00f8860811b06dc0ca882b014a0d641ab9077011a007c0e38880811b20ac1f7810504b20a5c06d80150046238c46d81db094205f404640db802a008401b802b0dbe036c170408d84b2039c43581a3041e06a46ec81c302d6060c0468dc083b7065441583550a9615145c7899b034623842d488d70b2e107c3e88eb0838f0cdc00f830b0346062443f887d20fa3a04422841f133621ba0cac0a508520652082c0150042071c01b81db020a036c0ef803f108600fc4768037005615442a2838111e217746e241df810221e2082c037014a00542a880230042151400d8f81020a43dc2ee80ad0335076e0e380370056029400a8551004600842a2801b09fa1b7c10290b11cea02b42ee822a838f071c26e84fd14c221a40e384dd09fa298400f88a8838f00fc1928868836f1a2c87480a481bf029427e80150aa200842a280371eb6177406f86b1167e17040cd41a990a6007c42241a39072007c41f419f84fa391a0cdc96f051e00aa0b6c16d1cc209cc74d41958bf60fba0c4c86b10720aa443e404d850e423201ac03518a500ae02690331146007c015808114c9061612f822e82db09a413c8e7082730bdc2e4812f95de007c501411f803e27fa079caa9003e2792078c1b71d3a3afc30f8eba81df03bc08d81231b0903be6dc81291a4503b645a86db042903861348d2b08aa359a060c27704e2371c22a8e5681032464649808100160304076834119322a7464c82dd1e2e3e0427f81bd0cc203847cf8139027a0b2c150832d1a9d0306040800b01e214440798c92810340cc18e89e70102239c81980811f02278c07889b910ce21a44a88183023e0c64060830709de3b3c3ec87a10e4a06f4070806b0142276420d85970a3a3fa2070c31905ba0afc122824b04660384150829b01de16fc53840c1993212a427f80c10fb21c943308f9f02c22f7435a40c1a1c6276a040c0f10a2218c40c8903301e226e4481886710d203b47c0831905ba324c0cf89e305ca2794331866b025e129c06087d50fb23c4c3d887cf06d6277404082bf046a043414d817f0ab103060608e0e823f40cc4f240eda06600dc4e3803701e20c6464c811f1a4a40cc005896309fe13cc50e866101da3e7a04fc06b013d047e01b8319206603c44e3800b0a220d0c079cfd1042103c68198037049a271c18d9001049a40cc4f1831b033240cc07881f9039e00dc29a40f191d60804078824d0a22039c08f80f3097a129c204821720fd047e07388eb03fa40cc1538e6f0226047c078824d1d961f5410b89fe81e30c74288824d0636400450d9033006e077451180f1033205b429e417f8b7e0a820b6c9d5054e039c7378a0882cf34a413482aa82af055c13a827d1c0d055e6f282791bd904c61408e9a825f06440cf8037048a0a6412380a31ee6353a092cd3b04ea34d2087c12f076903be2b98f10806f3e0401b83191926306489c8bed1e2e04e479a870c81db058404f806b0d690386083819480eb03bc11d893903ca251a01bc47d1926038448c831b1e2e400416e8bed057e00dc00a80a51e6a01d460f8332806f3064118819905ca19ac0cf8f1706c203b40878451006d047e126895081db06f478b80ed0baa3eda070cc9301c2) (ReplayFast.packedGroup 6 0x124434f821c851f028c1b9428b9b3a19e46d0420b85d613aa0f0c69f1d8d07766b282691ae5072e1348d7a826304c46c141c98b3a0e9a0d5c6af06d61ab20cbc5b91ecd06162789008801708940054163832e34f2042c22503090056042801482bf3534145406d864617dc0ca82f900da0b240b440d78d161b447f240638802057a018c03100a610a408b86db066e082c02ec42902260b52021c1c120e900c602e8053022e007c19b8163041e00c4021895501ae2532021d01700a6007c02189f3137a018c5034043a02e014c36d833700860f3c06bc0d7061611ba021c4011c4e007c7688fc500860724711403180ba007c018416380ba007c0b180318356254480b86db003e3a844ed80530db6007c4ec835d00f200c474541ab803e277a0b1c01f03a206ac50a8959095e058a0d5d01700a61b6c00f81dd035625540e5895283bb405c02986db003e0cdc50382b903973a84348835d06c906ae25181d102c70ba43328053022e1b6c27e80d70d22455c15186af0c9e3c2418482f9059a357202ed01700a6007c4fa8957141e01e419689bf064a2772029c05d02c61b6c21a881100a6007c19b8fdb202e3a8406d83cf03923acc1fd81e1137d058e02e86db003e0cdc48383df121a414447982e9202e0f340b189271d4242620b1d0170db60a3c330816280bb06ac190805d03ba007c36d84351022014c4ac8955066e405c750895306ba3acc1fd81e112ad06ae00f89030642017400f88f3120e0c2c0ee86db066e142427e90171fa2071475080d7079a249c8ab835d1d5e32ac1b1405d8db60cdc651864f00ba3ebc21d405d8cca0c2c6178813100a164417481830e4206ac196806b066e1b6c0ee819d2096141400f84350c86177c820882f10661cfc1b08be120c60ddc1a9805d0722072c857886d103227da190c01f121a0c8480b89fa8643007c36d8053086a204423481dd066e0c840f08a0e8643007c503835d071a0fec190436b8d1a085a1b2c2e705463a2a08dc21703521ac2018c03102360db21b1c55b05c10cb60c1830b185e4492190c4711d650a466a7829085ab17ec1a54295804e09a41398c5e83f30a540fc42b985aa2ba213fc2950c7d03be0778d731b62047473b4123865a048c68f81291b51048e0918f5e8243048415c827f06410d860c184af22ce418a190c32119c50d6621485fb06b21b6c1a5433386c23a3a090c121066509f61b1827904fa33da1b1cd0b04ea33ea1b0c27d1c7d04961b0827702490d66083811305260d621b0c12504f637921acc6db068a07121abc15d05ad0a1617b828486ab365413c8d7886970fd41f984831fe90bf60e382fc84ff0d2c13f82b886a3316c62e84ea869709fc1b241858b1206121a1c1b104310c86091811d19b104860908320866730cc0958362865b380c6a0811b1b55068e0d18ea6864f183420a8409023e1aac2048aea85ab007c4fd4181877a06042e282d4864309fc61981191af10c7e552801f13c10c761568aa486372dfc13b8c68856f074419490b2851b189c87f82b6850f163c0b44081851a0204143426784ce112a015cae5005500de01b802a8633099c27a431584ce3af20d7c267035d0abe13382ae847b099c11e431184ce41b2163c267058d06860d0802a845708ac01541ad835a00aa187c2671e8d0c36133845c8023099c008401384ce004a006c267001902be13380ae843b099c10e413384ce04ca182cdf30055039613380e48533099c14c42ff84ce195217bc2671a7d0546133815085db099c8ae42eb84ce1702173c5cf00550b96133854285bb099c2a941e383c600aa169cc1900550b3e3e6802a815b099c05642c384ce33fa159c2671e350a26144802a850b0a14015425d84ba00aa156c2671db108c6118802a81c7099c071426584ce0992148c29100550a2e145802a81b30364015428d851a007c81989e285572fb4015428fa1f219745a8428da0662a9a143c47d04d70bdc53c8ad8849f2fd401540f5806e00ac233824e80e301c41358287051a292c07a8a56851b00fc17b8b7915b10a1e03882870dbe116a143c0710dbe292a135c07113e2020436f8a1880e3007c0388a1b138a1b4c0c68337113a4192038c26b003e271435b833700e21b8a137d01d004901c627e84b90a52007c43d807084d71adc00f8337138a07fc3714263804e09a41378bf284b713f4359425984ee09e46ce42559a7609e46a241a5834a0946128827704d2335a0d2c1a504ee09c412a41a58a7209a46b281a51a55095672a81a51b8d094666c82711a01041612881051d29094613482791cd5093e18380e181c209dc13c8d8f1b42115469840c181820b8a070c49f0502160a060c0c101c2160a126c08304e608ee72f8e550cf2396a11cc03702ae00aa0c2c5bf02d1002e0058184821b002c086422f80160c9a0d0c00b034104460058110805b002c01641878016061a115c00b062906b600581ac82cb002c0b241098016042202cc00b00b1089e00587ea842f002c3c7420780161b2a038c00b00e103ee00580fa840b002c84d42018016166a0fec00b15d90796005912e83c7002c6ee41df801616ea0edc00b2211071e00586e68387002c53841b7801617f20d4c00b20b9068e005866c832b002c77e418980160ee20b4c00b0ab100960058024822b09a460b40839d2a020c73c410584e6)))) (q (q (q (ReplayFast.packedGroup 6 0x716051832a80b332ec1b686d30aea016202ec0370db601740e240f3806e40cc0794301a1b638220d5c2050355031601b80c483eb00dc18081f4867b086c1ae835284b7193c12d432b867a007c195433d806e0f6a195d03313b1086601b821880df05ac037431d807a010414841d189b20744072430b806e0c2c20b84c8855b0eac0c58257004906ee01b89e9007e04ba0c5c18b02e206ea11fc037047e105420d836a82ab00dc18e4111806e3bec18f40f7806e03dc0aa832b02220ab207bc037094e05547e88345013a3c6419e80f6868b007c409881d0fba145c76784c1097e319c50b433d803e19941a240f7806e055419e84a701ee19fa1a2c11113cd0d0601b821505310bfe080834d1af905f60be81dc8537368413c8d8084cf04f4125419f833e352211cc2fb1b0500de01b8341123100de1a286df14f200da0bfc43d02fd03be33c80ee84230c44685417f811a03d607a828106a903d674782771b29017e14082771d0500de02f8239006e24641a08c930466099c11c891904660d04649803702fe017c11c8549059a3eec48c8341192608d411982cb037a0afc14d8325193203d487e86b31f3e1a3c1b9876f0746084214dc32502c9099e0cd82ff053505fe17f817f04cd08e611c8918874f04c41d2c16d101a0a26144819f84f2067a1d1c1c31bf90d061a08c928723121422f438f897212c42cc4287850e13aa1c5cd5d09020abc122438197423a4a1bfc37b072a341c1348d0c86fb0dbc1bd83931d2e09a4736437b9d1609a4732436f9d2609a473440a79896029a1b6c4fd07c1077e2b981de80f7015c03d436b803e27ca1b3c80d02ad05760ae827504ee3552176c21502490ad62268263044a16e40b4400380060ad2143c48b050d042e01d804700be000c8ab82230bae00142d390a3014210cc87e810b05da0e140d442899ca209d474d41f9852211cc0598288831b06340fc4365890a3a92098c2fb02610d8e13b8d9e86c33a2c13b8d9085e31b44356420b85e2082a1a6c28106990d5e13b8cdc862309e41408cd8849b09cc72c4115849a09e408a41cb9cb209c46bc4087810e072a14cc29904ee09c46fa425584aa381c13b8d4484ab0a0412a40c9804e09a406442999a7209a469d423986ae0c441ab86a3047200dc1a0829886af017c0108291016600dc16182da850f1224226828686a700fc2f9434d8c1e35fa19bc3a513ad0b0616081a2866b130c20a80da85f709dc13c8da280170744194845700160bea164c40105910cce05e8f0c865b16d47b3406f819a13e40378bad06ba11e2192c223044a0082190d07309d5085e199827904ea39320aec15d1af107fe35986af042e1b8a016c1ff00590c463518290859313e406686970aaa05843d3873483ef07dc164430380820c0a086c10d0ccd0bae34882ea86170cd4097426189d203920d1c22504c2068a15ec20507450a2618882da848f091c13b827b17e506162df85b30041054e3ea8184814f022c012400588922084002405b80b62ddc13c8b66800b26dc002405b84ee0a0462f4005891612343778004807318dc881400580720014406802700b6319201cc005071a054c5d78c5106ce00e43cd87070512455c08b830b014204dc59c80a717190a2627084d305121aca0a9c005101a009c02dc269046100161c6805b02a60324192800516f5054e22489df089217cc0a98005067a2daa0a9cc65175e31441b387910dfa054c15e8c4680b70c841928449091a2d6402d4325819200145aa845516d90c865e381d916f50c56013827104d22d9a185c48908fe0ec412183ae860f0c1c4c7801f12b10b5e5ab827717a90b565a983b1092e22ca14ec2770a6d08761e28438810f09c404341f784ee14ca0bec27704e2395202fc037043a07dc02f829d02f90ae615c8d5e859314cc1348d6682fb40040be41cb839635aa15cc2691ac105f601b81f700be08740be829d86820b820bec03703ee05f40a8829c848f2d9c13a8b5c83ef16e40be81f6841b083413d82771c7508366b982751aa107de01b8f811ecd05f62bc856d048d057613d8e3e80bf00dc02f8ff322060874092414b84ea354a02fcf8100bd03ee31c82e080bf017c01b820d22b1017e4758037015e0b9416e821d02be0b842bc86a70d3e1a8c0b481510b6e0ae48ac814b02ba03ec02f415d82be00dc7d9804f0096030418340fb806e45640af81f701f605660ae815905ad03ee0af803701f60c1c0be80c081f703ec23141f7a23a343c12540fb890612cc21b80fb07ed052e01b821d05760b9416e80af02be15e40b485b70b6a0ad42278307104240f4060405f85ca0b74057815f0af205a42db81510296053c02f80410142076c16a83ed03ed076e0e380b703b60d5c0eb42b9806e239c8ac421d806e455c10e813d027e0c2c05782e5007a038c05882af00260b2405082b8859300dc26f857902d20d3435382d4857300dc10e803d22ae239c09e813f06161574009801103ee0b24285848905720d32185c037043a04cc157830b0c560a7a185c037043a455c09e834c843b3e0401b821d0af2054401b8047061a2a0210ec0371f0208742dc82f98eee3d9a10ec21d090200da16ac2d50b6a31641348c3485ab009c1348c5685930fe418a8207078e07da10ec0210d46087416d42b98d4e1a7c187421d806e00840af86a704c6) (ReplayFast.packedGroup 6 0x1a9c29b80f280af00cc02b86a704ee3a4a02bc033018603d2019c057006601c40528057006601c435380de80e3455c26c8141026e07c2019c05722ae00cc03880ab01be050409c880d071504e627f87bf22ae0dec162817681bf0dbc406838081571a9c02b80a50d4e02ac8ab407180ae455c0ba8070815705041b38166814b085c40680de80e3015c8ab8071027e0abc1b7407180ae455c01984fd09fe01c4023880d01c605b41b785a10b8a050407980c506e6100c06d8b2f079d01c61c08289090216e421c824880af00cc27e84ff00e208e414886a510420a6c08880a50102015c6be81390b9206ec06d83b50ac61154776405780ae01c427f80f5006613f42768279015617cc1da83b9028e366419587d7084e1ea482783d0815701c402b80ab078e0952055c07109fe13f414888210222029404082390d4a0a6c0cd802309da02ac2298455059605c40aa823505820eaa0b8c03f1b321e743f887d701b6132c3d4871e822335dc13c8d8e814b13f407984ff00ae01c407a843319920cac01984ed067a086c0bb8515018a1f5c17d83c70e5e05840a3912b076901c635386a91b360b840388d5c80af015c6cd813105c23574354807180724214079405786b200cc27e84ff0d4e0a4407a842110420444220807104f2015a03fc67901e5015e6bb838d033a028c66c802f1ae6358402b80a500fd01c627f86a705222084352829b09fa35f46c782a706960ec4038826b093a11543ce41118d4e1a9414d863b01e604441458d86822309e40b8403380660d648ab82a31af2360c3528d81022218ec07981719af619e46b941118066455c27e83590546360c35384211afa066c27684d909aa05fc09c90e51a76039c10a818d18d500ce019811101020a9418081af02220204152880d02e209345ad411182ea0e2c088880d0d5205b20bac6a702ea067e40681ae82eb05c406fc0df16b505c60a08166822313fc1c586ad10422034085832b06de050416c80f78c6e116a019c2ff01ee00cc6a080f3018a007c27f8433085a0cac0888171028e416c4ef4171803e416c4ed41478b2a09b40b0864f0155044620180db00ee26fa019c4fd09da007c17f80f700460bec1e38033042605840d8814706b6428c0b88175065616540fe89da81ef0bfc01184fd01e6007c08889c3018a067c0aa822f01ee0f841918d74845f1b441788d9b0c5a08ba088c4fd02210bfe27e8081054a0bfc09c844921b61a9c6be42ff81020a9427f82ff0ac60f1c2e484499a8a0c06353830083e306640f842ff893a007c17f903313b500ce26c8032878f13f427f82fb02c20f1c81989de878f007c1e3803f1dda100a17fc4ed0a321f6c40085c9054a424c17f828c85f70bec0cf844908c90bfe18085df0b221a9c17f446589fe3f344ef444989fe007c7e6831685f7067c055c4ff01561a9c148882101c102ae6ae88210155067e35486a521b6067c22482fa88bf04d40cd445d8dd2410a162c0c501e509761978dfe834f09740c240d38e4a034c76481a681e313141d580f084f709dc13d8e3c832b05a40ca82c488b729f467a41e183c21202122c419081a27fa0c2c18502be0914870829e88a316342c483f4866b02040628334835f0a44010870504fa02cc22881ae88b3165c0794451827a055a1cccc0104f2300413a8e4a84e70e641c98d1704e6340a053c097014d0f8600f83e1206626e21f0d03309690bce88387db10021294311828d07c20e5c2998e5705e635da0f7c1ef2149113629283aa87ff0ffc2cf81a887ff148c79881a8879b02bc0d48002864f0c9c09783ff079a007c506444b86b20a9c0404449901a05b21fec0491e520ff2222c37501c910ee0a482970c8510e62b686371ecd0d2e15182a7069510a610a82548847364c1d54421843209521fbc75909d506de0db83f6828b05142868358882f18d420ac56d032d103e062840287fb008405980e283c3013407186a70922098c0f043e199fa0e5c72943d388660caa137c59d02d1064e0c9826e875f0e0c1954359a0660f8212dc67b0b8a096a198c4b706550c4e1e7801f137d0bb6198805882530c4c2098a05003e0f4a08ec74905da04740948db685db31546dd40dd896e0eba02ec35901ba01740104037806e0bb2001c03700050cd601b833487df00dc5854241806e090219bc037066d0cfe01b833e83ff00dc0ff4343806e0d0a18fc037063d036e01b80da87db00dc2614327806e0c9a097c037025d03b601b80ec827300dc09c43e1806e10ea189c037062505ee01b817a843700dc10d4177806e05da04cc0370131002601b800887bf00dc51643db806e412a1ecc0370e8d0f5e01b86c4842b00dc10a4213806e084a107c037041d0f5601b8aea87a700dc57843d1806e27aa1e7c03714890f3601b8af4878f00dc57c43c5806e275a1e1c037153d0efe01b8976877700dc45343b9806e27ba1dac03713d10ec601b89f0875700dc3714373806e29221b5c037145d0d2e01b8afa821b00dc55540dd86b217ec14f805d06b2066c2fd84290446011c086801d020e037202ec42906d618d4314834b020e01721b5c6db203501be209806e858b0b1417e435584a20e5c0fb4345868a0caa14ec29d21090d4e31a838a867b00dc0dd833d0655051e24e814686170ce4185434d806e277400f8aa0868b38b471383931c45)) (q (ReplayFast.packedGroup 6 0x5f2041c1e9020101de36d80dc808b004434f80230006002403b86db008a0524081861b042501de026807181ba0caa026c011010e013436d9102809b021c00180110012008c34f824b008b16e4020809d06ea084c022800b04c901160e78026807b0d8c74b40339a1a09dc66f40278af216e488180bf0c560a1a008c0111bfa00f2008c027002200f409882910006090c022843100660b3416a404580220a441218027001200f4098869d05a2066c02d800306ea198441080450292041c2e184eb03d6084c25d877c808b00440cd8291004e15f432d808506ea002401e81310d3a0b4402d8325000604ec21385c309d602f412182a1067e08cc156403d80220a44013800306563ca4041804501a2090c05480f502760cac1488f29048602a407a857d03360c94004865b010a00f435885250c760eac21b8e0d036e01260d182b2807b1a7409840278022066c14883250006002435986ad0d160bac00780b9004e020c01e832b008a03442b98243035205242ce844c808b0e4c1cb80f50286026201ec0090d661a3434783250386000c008819b1f761ab400486b30d1e1a2c34682eb001e007401e83250522009c087838501a900f61928487096e12ec10983ab021210cc100827e805312cc23140278d1a1a3c2bf83a306e1008613380028023067c0018141014a04f409a83250012008414a804706ea0c3c346801102da0a7c01381df019d009e01983fc802300240108047052a000c1ba830f0d1a1a3c0718141014a0c941d280270d3a020407981150ae609ba001c0030022059a013c0290b420c9a008c00306ce01c2006c375089e074c1058456800701c4013813f007a038c02680490af20284121911f06ea027405880b5001a0044099801300120d1434f86a31d8e000c24680450326032420780f28093002424882631d8e1a7c240402780e2004c061800900920cac01380b305ee416c161880d01c22c3418c80f30716031435183ed0626036c6668077080503860388013004e20342dc8049046e0cac7b3856d0209009e013807101c6011c26d402780e2003c0f0807101c202bc05880b500920cac004857906ea2d2c0d485b5004e09a406e839f06a1038689f8071009208dc195863901ed012603880e1045a01242bb801301c602d4058913f08660f32070c0710216038411280b30b720bdc21c82df0b3e0af40e140e182160384347868d0d3e120411181c2821701c41d98433015e437c08580e10d3e06fc0d440e180e2002426d800501c1042e4068248820b0da4082827519d60e5c6f341059bd609d4702407180e20952072c57922063d9c1cf808680e3123c16b829900e20494004869101ca051414980230466115c0f240e584be008c103845722060c642ad4071824a008c00480e505ee1a7c350800f003a01c40f2410183d607b40c440e1808e0dd418740df8a1e0f7c0fa8261091a1daa06ec4590101035611a81a880db0d642038413083e04a402e811f07a9017e0aa84090699015e16e80af05ca0e0c0048ee707e2054411e860909ca15dc2ba80dd03fd00e62068419048a007c1ea4033844620842bf83ff1159002601c84ff00662084004806d00ae017c19580d10726020a068c2590201015e01c8009006613fc410806d019e015c406813d02cd033e1fc83b3065602a44068273020901b602b803909fe00cc410800909fa090c02f832b0052020403680a981060e5404cc21106220d5a041c11104ee0a04744406d84860fe4023880d074a038c31781cd227d017e0198057007213fc410800907f213f426a90a3010203cc1938d89179a3e8414b845f0669015e01c84ff0066208400483f909fa135c1ac915700aa0cac098819b00ae090c09082df04aa08540f783ee80af0d6402a832b22ae0fe4410842101460eca01cc033001213f4353803906b2455c02a832b06b20fe4170910321860b8414b811c80ab1074209812e807300cc35486a70012136401c80f300aa090c14e40558af20b8488183f9029210ec05c859d00da0a1201cc0330af21a9c27f8821001213f426a8047101a0c3401c810b06560fe41bf824306f900e61fc808102a20fcc193403380660a2435281f90072002427e84d505220c940108011001a04d409e80b3004a09f40248399072a0cac5e683272146020201cc15700671a9c1c54029865608fc208812e801300cc0618039052213fc41080330072015c06184fd0262002435280ab0286030c12a40098066030c01c81310d4a13fc410802900120952014c27705023a6474480c3033603846e781d902de17cc73989df08d60bbc19c805e8013020c26b84d909fe13f401980570072030c09886a50012020408b8821050209dc74482110052007c06881bb025e158c109849d033a157c14640298066030c27e803902621a9413b82811d3213fc1658e7300ae135c26c8009027636d4054821100aa020c040811710423a24276809914222df401440998102045c2b38033050209dc27e845301320d74014c64900521bfc37e8220813304bc06a839705190026061827704220a04410835901322804067811901c2276c7038db50012094a041c033018600e409886a500ae18ec079828104ee020a055c0c301322804070834304a901c6121829d01e500e601986a70186357401986a700ae030c038803905c101c601982770d52) (ReplayFast.packedGroup 6 0xb840088007005e0014000800b0db60d6402a81c5001d002e3518011001a021c00082e3089603cc11d867904e20772003c01102be001402083150576008c0008009000e004c351863900160564012808b0032003a005c5b51695001e003801102be15e418a82bb00120b1c5a585b5016e0a7a003c01101f5000e0088023000a00243488015008215e41ba80070006005c12f831505fa0f241668af31ecd000e002801500821a440088023014e0074005800700020d6410791030c72000c2b2401d800a00541ba85790082003400880230002002418a8087001e0b8436d80770656023c057804e800f0014008802300020074003802f004200cc053800e8067001c008800105c21a8c171800d010e0c541ba869106b200240ea84eb017603bc079400784be00740018015000a01043488011004600040539039001600041ac80ed0245000e2e98005002a010434880110046002404780070006097c5e183ca805f072c13b82691ad10076002801506ea15e4020800d0022008c0049103015e0c54043804f011e01c200ac691001a0044000835902be355c2dc801502ba00bc00e8f670aee15d401e8b5107260cac2bd8039010100760178011002a057400e800100ea02340898056805f004400a815d02be002412f8759048e1a440008021003a0744194853f0641008680b806d0655005600880cb0022057c0048001002a10f400e83290226037a00ec011000200da00ac691001200440af85b91ece15d400a86ae801b0014121835300220014121841502bd0016008800d0522057c2dc800505f100562928124801f086414c400d801e005400285791ece16dc0a88001003a003421e81130e11003600a8011000a440c00780190019007600a8011000a440c0068001068200662928298801f0054008800522060aec18a80090af23d9c2da85b702a200340008359024202dc8ac81eb0682083c2918fd1001e208416f8d8900c90056008800500020d640cd8099002a0a5c00c80f5024e04ac6be8d7f0c22020200cc011001a006400dc52504a9006600c800d000a0eaa00cc011002a0014000836d02fe044c12a800104290056008800d000a00041ac80090242143429280150afa108a00ac01100020014006835902421434292817f0032139c384860900290066008800106b20484002800d0a1a14940bf850b00b6066c00480150d16182402484ea802b0044000835902420014006844d0a19003600080130506004c002800106b2002488186b1001a0baa009c01105c1003e05280e4800b00440028291064a002400786b10d5a1a342be81c90235003e36d8009000a0c940cd800106b2004c3598fbb05d6003c00e80b90a1a059410a4013800a066c14886db000210840048fd1002a0acc1ba882100b60d64168869d0cb613ac03e846b018e06d412080bd0026085425d826503d6087200ac00100123b8416882cd056e08540da40138132066c14880f5024202a4095812705260cac6ba8be506150016002838b0c6a0922008c00122ad0016002824a801b02e40754005844600240194001801200440108005004600cc008801322060002003c25f001a0092001c5b90172006c149845704c9000600880050046004c022869f0002000c00386a31f99001e02582cb05f9000e000804d000a0c5415d80450042004c1218003002a084c0c7804709760e1c12b849b05960f5c17a4001809a01140108013048600140018001000e084c00ac0fd069e058c6048148800f006400b8005062a0aec008869f000600240fd801503ae01fa000c0130042090c119804d02aa001412880810b2200442e28003022e020c109819d1fa200041958f270836441c17981f70fb609dc0178801057201ec3104001833a055412880230b22045c1c684bb000203cc0c586ff094e009479c85a100be0a3470782770fb60ae440080070c41020e00283150576004401080230ada000c00480830659013600283150576004402286a30d3e008400982430046000c0048203041214940a4804d01f2041c07f81db00ff4334275404f838e16d40ca404d809e012c7d980c1034a0c1a023c02100260014008859101c9011600282e10026440c0084013802200842b68005032e057a002c009002200840098223006600140578f728067174c31a859d0355004e008802100260d4c0574013802600440108009006602042e98635035500ce0088021000a18347b940058042167c00880210ada001402283750065001600282b480670044010856d0066011c1c584170c6a06147b34045802200842b6869f0352088c1c5403380120c3a010c021006500f613d814b1aed00ce01980111aba1a8c29d8d5700fe0832019c033014200cc008804505c200f42199102807b00f402282e1006610ec1b28149052e020414980f0808b00f401980050022008c00180090d3e1a8c026843306060ecc1b2814910420dd40228173096613ac05d83b6809b00443519103010a021a022c37503d6084c25d8f9503b500f601980050022008c00180090a12080c2189017096e3d6418186a3014203a40a485791ece076c2da4033808a0cac008802300060b8401e85b91e52440c079803302864354102829c80670d841cb8032808b0cac008804d008a18e406e40a586563ca48818354808b013400886a3008a021617180f30cf2))) (q (q (ReplayFast.packedGroup 6 0x182400d802307ce054a003c003001a0674003834d075e1c2c00780750081001e001800d033a00441ec84e909c613640cc850f000a020418f8019081220243ec87cf0722004c24d866301e619f432780070d65004e0028081000600340ce83d909d2004c18f840910121f543d88377200e008a009c5df0bd21cc400d400580060c7c006800507f220243ea87b1008a0d3401183bd09e21f5c0ce806500ea00440098309002a26540f98bb90c6607040738b9502b60f8c00d86b907b9004e001831f001a0014022834d033a019403a80230022345400e832f177209744ca80e7054618ec31c815b1c32146c70d40058022000c18f800d000a039c009801d030600540f38f130faa3b3c03f80d7003643d407940158022007c1848ffb0109004e0018011063e00340ce804f065e044c03a834d0816380c19d8e16800b01c4001831f001a0674002807508162ee480f801c800b000c00c800d033a004c1098199065e00540008005009a009c0c44015807a00a40c44013807201b2008c3c5002200340b5844700fd0046001831f007e0074279800d0952067404f8068801f01f40898c9c801700e4041400380d6002c0078003066200343068019033a149c0008037002208c400b4011806e00d4182823105a6026c10f803316a1003e0018001055600bc16940038016008c208800f0022004c00d800b000603cc00684af080a0d342cb86650032067400084fd002a3c1440d867b0c9e08a4024804b037a08c402b838f00aa0aac0d3859908a201440b44015801603cc2cb8003001a12bc1d0835b00461fcc8a1807e8023002c079801300360fe402f8023069a17a41de8010801f002c07985970026006c3328019001a06740dc82e9078a008c037807f09f612c40d987ff0e6608c416982ab034e205c028807b044e0182001c0030e09002e04086db01e6020402e834d004220440078379001a005403c819d07b612c427d802308020ef4009801b0016199401282e920d6034c2ef87b5065e0faa012c00d01020084408800f095a005403c819d07b601741a6802308020f1427c80cd19a20d6c3b28161004a1c4c396812d2006039c021402580420204408800f004601741a680130036002c3d88f830782193407385df07ca3ab2010c08100460054009801b001a067403f80310db60f140378331001e149a00ac08100ba0d34011801300360034029805b078a008403f816b0db6005419885268043020402d846c80270064176400d80ee0c7c0068081004a17e400d400d80ee0c7c012801b003200341a684fd0da61824009400d804201dc18f8047003a008c01580250036006400684fd0da601641b68013061217142ef839d06921ff41e282a90c4500ae0108077063e003420c8401010201741a6402581e601dc18f802b004a01740058023069a00b403f8443008e00841e284f9001a007419b8062805b008403b831f078a006400682c9005a0daa012c0250b2201ae00082aa804b01cc3328021032201dc18f84b90ba2020400c800d00023f44169823100fe01ac0d8808b038a0b6c250841f004a193c22e834c80e702040108077063e12e42308f6302c23ff403f806b038a2e7c011402b80560074023c02100ee024418f402b804201dc18f86b70cca003425a8083038a00ac02e800b00460d3469786bc805700840418077063e003404b81c50116006425c808100e6165c1a68001004a06c40bc807f0ea2008a012c2ab060a00ac2b790fb057e011c0124077804201dc04140898d161e0c87485df07d20d3203bc1870a22003403b8ffd00fe071476787d71de60004118806780ce008a043c3af00820fd2042c17b003901fe4ef801f062d01a6010831f007e01fc00e8213018601a41af400d801a020e00082d280ff00fc3ce801c80e30d341d78cb080d3039c0a24027804e01a2002c00500e2013c109407d822641d203dc11722a901de08b821480eb045c10c4071829e0d62036c14d06b101060208358807b00f41ac406587a60d6201cc03906b100a6014835880bf10ac1ac405b886a0d6202bc09306b101560838358809f040c1ac404d81b20d62025c001059d01260008304808f181c1c4403b800200ea022c42506550106213832a807b0254195403981420caa01bc59f065500d62d2832a80670ea4195402f875a0caa014c0890655009e1c3832a80470f0c00f89da80430efc00f8950803b10fc1b5401b899e043200cc0350775005e00081a0802b0fec0c04013800208ac66040118cca0de42cb84ab068e41ac15887cf0d06096a007c42f0655003604e835880171a0c00082e680130c240d640078002078a002c14906b1000e118800180020014001800700220a4412180d1001211ac00684210db6112c41080f30cc219e4005400d8006004414880090afe001418e8fd1051d0026002800300220a44121800700020d64004800d001e00a405184210db6180c0408039003603d2007c00300220a44002846b063a0dd412180d100b6066c003832500020024195807708423f4404580f30cf2003c34e82d1059a0ccc05380ad0f2610a2007c0ab053500360018011046a0a42005c29b05023a62003c3a70007002c00380030b72099405e82b3001a004401180090d3e003c12383f6801f02f41ba8026801703cc0038003001a0044004831b053a1a8422240078022) (ReplayFast.packedGroup 2 0x1c28b87d51f06000401d8019115a035c341801b00123ab2003c003063e13c4011400580160014040800f069a001c00e801100060c7c006840910121f5465f80890035003e00780130d1643a2009c0030022001404082a9001a0674003821307563822007c007003a0014040801100060c7c02a80870bbe)) (q (ReplayFast.packedGroup 1 0xba47e785970d0211dc783839b02c21154802807e800f03cc0068003000a0c7c25480010462001c28b87d71de60024033807e8013000c006831f0952) (ReplayFast.packedGroup 0 0x412780f300060c7c002800701021b643ec87a10f9e106c008800d0952))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27146 : (runProg 6 (evenMask 217) (s27146,get4 s27146 0) p27146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h29 h30 h64 h78 h84 h87 h88 h90 h91 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R (R Z5166 u78 78) u102 102),Z811,Z811⟩,⟨Z2053,Z6332,Z2053,Z2053⟩,⟨(R u87 Z2829 87),(R (R Z7336 u16 16) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4188 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 Z1115 30),Z5476,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z2227 107),(R Z6542 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3078 u64 64),(R Z7661 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z333,(R Z4753 u78 78),Z333,Z333⟩,⟨(R u30 Z1533 30),(R Z5789 u102 102),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3352⟩,⟨⟨(R u43 Z516 43),(R Z5007 u29 29),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u43 Z1802 43),(R Z6100 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,(R Z6980 u88 88),Z2575,Z2575⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2069,(R Z6390 u83 83),Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R Z7378 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z4356,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R Z5710 u29 29),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R u43 Z2245 43),Z6638,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3189 126),(R Z7691 u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z360,(R Z4849 u29 29),Z360,Z360⟩,⟨Z1608,(R Z5857 u124 124),Z1608,Z1608⟩,⟨Z2479,(R Z6889 u88 88),Z2479,Z2479⟩,Z3432⟩,⟨⟨Z568,(R Z5039 u124 124),Z568,Z568⟩,⟨Z1863,Z6160,Z1863,Z1863⟩,⟨Z2666,Z7032,Z2666,Z2666⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z5268,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z2101 u102 102),Z6442,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2890 u88 88),(R Z7429 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z244,(R Z4538 u29 29),Z244,Z244⟩,⟨(R u91 (R u90 Z1284 90) 91),(R (R Z5728 u29 29) u102 102),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u45 Z2301 45),Z6680,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),(R Z7852 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z394,(R Z4879 u102 102),Z394,Z394⟩,⟨Z1661,Z6002,Z1661,Z1661⟩,⟨(R u113 Z2507 113),(R Z6926 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z618,(R Z5067 u78 78),Z618,Z618⟩,⟨(R u45 Z1899 45),Z6218,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),(R Z7182 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4124 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1083 87),(R Z5457 u29 29),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2202,(R Z6480 u88 88),Z2202,Z2202⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7577 u64 64) u88 88),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4576,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R u91 Z1409 91) u92 92),(R Z5749 u29 29),(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u109 Z2323 109),(R Z6732 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3310⟩,⟨⟨Z459,Z4933,Z459,Z459⟩,⟨Z1748,(R Z6048 u83 83),Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R (R Z6947 u83 83) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩,⟨⟨(R Z746 u16 16),(R (R Z5143 u29 29) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2017,(R Z6273 u16 16),Z2017,Z2017⟩,⟨Z2789,(R Z7291 u64 64),Z2789,Z2789⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z821,(R (R Z5171 u78 78) u102 102),Z821,Z821⟩,⟨Z2057,Z6340,Z2057,Z2057⟩,⟨(R u87 Z2833 87),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z174,(R Z4212 u29 29),Z174,Z174⟩,⟨Z1140,(R Z5484 u102 102),Z1140,Z1140⟩,⟨(R u107 Z2232 107),(R Z6550 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3127 u29 29) u62 62),(R Z7669 u88 88),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4761 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1572,Z5798,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6823 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3372⟩,⟨⟨(R u43 Z530 43),Z5012,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u107 Z1827 107),Z6112,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6998 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z5218,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2083,(R Z6402 u88 88),Z2083,Z2083⟩,⟨Z2867,(R Z7389 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z195 1),(R Z4516 u29 29),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1221,(R (R Z5714 u29 29) u124 124),Z1221,Z1221⟩,⟨(R u43 Z2249 43),Z6648,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3201 126),(R Z7752 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z369,(R Z4854 u29 29),Z369,Z369⟩,⟨(R u87 Z1612 87),Z5962,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2483,(R Z6901 u16 16),Z2483,Z2483⟩,Z3437⟩,⟨⟨(R Z587 u16 16),(R Z5044 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1879,(R Z6178 u83 83),Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R (R Z7056 u16 16) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z5272,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6454 u88 88) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7447 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z258,(R (R Z4542 u29 29) u124 124),Z258,Z258⟩,⟨(R u91 Z1293 91),(R Z5733 u29 29),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2309 45),Z6696,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3260⟩,⟨⟨(R Z402 u88 88),(R Z4895 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6014,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2511 113),(R Z6930 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R u45 Z631 45),(R Z5092 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1936 109),(R Z6230 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2750,(R (R Z7228 u88 88) u92 92),Z2750,Z2750⟩,Z3719⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z4148 u29 29) u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u30 Z1097 30),(R (R Z5461 u29 29) u124 124),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2206,(R (R Z6490 u64 64) u88 88),Z2206,Z2206⟩,⟨(R u107 Z3037 107),(R Z7622 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z302,Z4608,Z302,Z302⟩,⟨Z1432,(R Z5758 u124 124),Z1432,Z1432⟩,⟨(R u109 Z2327 109),Z6758,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3319⟩,⟨⟨Z470,(R Z4958 u102 102),Z470,Z470⟩,⟨Z1771,(R Z6056 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z6965,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3550⟩,⟨⟨Z751,(R (R Z5149 u78 78) u102 102),Z751,Z751⟩,⟨Z2022,(R (R Z6289 u16 16) u64 64),Z2022,Z2022⟩,⟨Z2795,(R Z7301 u16 16),Z2795,Z2795⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u78 78),(R Z5178 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2061,(R (R Z6356 u83 83) u88 88),Z2061,Z2061⟩,⟨Z2843,(R (R Z7357 u16 16) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z178,(R Z4326 u29 29),Z178,Z178⟩,⟨(R (R Z1147 u88 88) u94 94),Z5495,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2236 107),(R Z6562 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7676 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4773 u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1599 91),Z5810,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨Z2435,(R Z6842 u92 92),Z2435,Z2435⟩,Z3384⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5017,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1847,Z6126,Z1847,Z1847⟩,⟨Z2628,(R Z7021 u64 64),Z2628,Z2628⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z5259 u29 29),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2093,Z6422,Z2093,Z2093⟩,⟨Z2872,(R (R Z7396 u16 16) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),(R Z4520 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1227 u20 20),(R Z5719 u29 29),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2269 107),Z6660,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R Z3208 u94 94) 126),Z7818,(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4859,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5974 u83 83),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2490 49),Z6913,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨Z602,Z5050,Z602,Z602⟩,⟨Z1885,(R Z6188 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7108 u88 88) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨Z87,(R Z4080 u29 29),Z87,Z87⟩,⟨(R (R Z1063 u23 23) u29 29),Z5298,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2155,(R Z6466 u88 88),Z2155,Z2155⟩,⟨Z2949,(R Z7485 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z267,(R Z4550 u29 29),Z267,Z267⟩,⟨(R u90 Z1353 90),(R Z5738 u29 29),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z406,(R (R Z4910 u29 29) u78 78),Z406,Z406⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6024,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6936 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨(R u109 Z660 109),(R Z5098 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1959,(R Z6242 u16 16),Z1959,Z1959⟩,⟨(R Z2760 u62 62),(R (R Z7237 u64 64) u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3735⟩⟩,⟨⟨⟨Z150,(R (R Z4160 u78 78) u102 102),Z150,Z150⟩,⟨(R u30 Z1103 30),Z5466,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u43 Z2216 43),Z6508,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7629 u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z315,Z4696,Z315,Z315⟩,⟨Z1506,(R Z5764 u102 102),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R Z6772 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3323⟩,⟨⟨(R u90 Z488 90),Z4962,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1780 u102 102),Z6078,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),(R Z6970 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3557⟩,⟨⟨Z772,(R Z5153 u78 78),Z772,Z772⟩,⟨Z2044,Z6300,Z2044,Z2044⟩,⟨(R Z2813 u23 23),(R (R (R Z7310 u16 16) u83 83) u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R Z5183 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2065,(R Z6376 u83 83),Z2065,Z2065⟩,⟨Z2850,(R Z7372 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z182,Z4331,Z182,Z182⟩,⟨(R u87 Z1194 87),(R Z5503 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2240 107),Z6608,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),(R Z7683 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z354,Z4803,Z354,Z354⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5838,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6870,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5029 u102 102),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z7025,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z927 90),(R Z5263 u29 29),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z2097 u102 102),Z6432,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2880,(R Z7422 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),(R Z4532 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5724 u29 29),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2275 107),Z6666,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3226,(R Z7836 u64 64),Z3226,Z3226⟩⟩,⟨⟨Z384,Z4871,Z384,Z384⟩,⟨(R u30 Z1626 30),(R Z5982 u88 88),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2496 49),(R Z6919 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3462⟩,⟨⟨(R Z614 u92 92),(R (R Z5062 u29 29) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1889,Z6208,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7131 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1070 87),Z5309,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2177,(R Z6472 u88 88),Z2177,Z2177⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7572 u88 88),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z285,(R Z4560 u102 102),Z285,Z285⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5743 u29 29),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2317 109),(R Z6719 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3300⟩,⟨⟨(R u65 Z437 65),(R Z4915 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6039 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6942,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3519⟩,⟨⟨(R u30 Z688 30),(R (R Z5139 u29 29) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1967,(R Z6252 u16 16),Z1967,Z1967⟩,⟨(R u126 Z2775 126),Z7278,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3760⟩⟩,⟨⟨⟨Z159,(R Z4172 u78 78),Z159,Z159⟩,⟨(R u30 Z1110 30),(R Z5470 u124 124),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u43 Z2223 43),Z6522,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,(R (R Z7648 u88 88) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u87 Z329 87),(R Z4743 u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1515 u94 94),Z5774,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2338 45),Z6787,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R u90 Z501 90),(R Z5003 u29 29),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u43 Z1789 43),Z6092,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z6976 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3599⟩,⟨⟨Z776,(R Z5160 u78 78),Z776,Z776⟩,⟨Z2049,Z6318,Z2049,Z2049⟩,⟨(R u87 Z2822 87),(R (R Z7331 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z812,(R (R Z5167 u78 78) u102 102),Z812,Z812⟩,⟨Z2054,Z6334,Z2054,Z2054⟩,⟨Z2830,(R (R Z7337 u16 16) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z167 u20 20),Z4193,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1127,Z5477,Z1127,Z1127⟩,⟨(R u107 Z2228 107),(R Z6545 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R Z7663 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4757 u29 29) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 (R (R Z1540 u26 26) u29 29) 30),(R Z5791 u102 102),(R u30 (R (R Z1540 u26 26) u29 29) 30),(R u30 (R (R Z1540 u26 26) u29 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6811,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3355⟩,⟨⟨(R u43 Z519 43),(R Z5008 u29 29),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),Z6102,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5214 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2080,(R Z6392 u83 83),Z2080,Z2080⟩,⟨(R Z2864 u64 64),(R (R Z7382 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4360 u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1215,(R Z5711 u29 29),Z1215,Z1215⟩,⟨(R u43 Z2246 43),Z6640,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3195 126),(R Z7748 u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z363,(R Z4850 u29 29),Z363,Z363⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5859,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2480,(R Z6891 u92 92),Z2480,Z2480⟩,Z3433⟩,⟨⟨Z573,Z5041,Z573,Z573⟩,⟨Z1869,(R Z6168 u64 64),Z1869,Z1869⟩,⟨(R u84 Z2667 84),(R Z7033 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),(R Z5269 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6444,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u88 88),(R Z7430 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z247,(R Z4539 u29 29),Z247,Z247⟩,⟨(R u90 Z1286 90),(R (R (R Z5729 u29 29) u102 102) u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2306 45),Z6684,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3237⟩,⟨⟨Z397,Z4884,Z397,Z397⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6006,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2508 113),(R Z6927 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R u45 Z622 45),(R Z5068 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1905 45),Z6220,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R Z7185 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4130 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1084 87),(R Z5458 u29 29),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2203,(R Z6484 u88 88),Z2203,Z2203⟩,⟨Z2999,(R Z7593 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4580 u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R Z5751 u29 29) u124 124),(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R u91 (R Z1410 u83 83) 91) u92 92)⟩,⟨(R u109 Z2324 109),(R Z6736 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z460,(R Z4955 u29 29),Z460,Z460⟩,⟨Z1749,Z6050,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6959 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩,⟨⟨(R Z747 u16 16),(R (R Z5144 u29 29) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2018,(R Z6280 u16 16),Z2018,Z2018⟩,⟨Z2790,(R Z7294 u16 16),Z2790,Z2790⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R Z5172 u78 78),Z822,Z822⟩,⟨Z2058,(R Z6346 u64 64),Z2058,Z2058⟩,⟨Z2834,(R (R Z7354 u16 16) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u84 Z175 84),Z4216,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5485 u102 102) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6554 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7672 u64 64) u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z341,(R Z4764 u78 78),Z341,Z341⟩,⟨Z1582,Z5802,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3375⟩,⟨⟨(R u107 Z542 107),(R Z5013 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1828 107),Z6118,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7000 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z5219 u124 124),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2084,(R Z6404 u88 88),Z2084,Z2084⟩,⟨Z2868,(R Z7390 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z200 1),(R Z4517 u29 29),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5716 u29 29),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u43 Z2250 43),(R Z6650 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3205 126),(R (R Z7753 u64 64) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z372,(R Z4855 u29 29),Z372,Z372⟩,⟨(R u87 Z1613 87),Z5964,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2484,Z6904,Z2484,Z2484⟩,Z3439⟩,⟨⟨(R Z588 u16 16),Z5046,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1880,Z6182,Z1880,Z1880⟩,⟨(R u49 Z2682 49),(R Z7062 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4077 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),Z5273,(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6456 u88 88) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2911 49),Z7470,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z261,(R (R Z4543 u29 29) u124 124),Z261,Z261⟩,⟨(R u90 Z1341 90),(R Z5734 u29 29),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2310 45),(R Z6698 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3261⟩,⟨⟨(R Z403 u88 88),Z4897,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1676 u88 88) u92 92),Z6016,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩,⟨⟨(R u45 Z633 45),(R Z5093 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1939 u102 102),(R Z6234 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2756 u62 62),(R Z7230 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3721⟩⟩,⟨⟨⟨Z141,(R Z4152 u78 78),Z141,Z141⟩,⟨Z1098,(R Z5463 u29 29),Z1098,Z1098⟩,⟨(R u43 Z2212 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7623,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z305,Z4620,Z305,Z305⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),(R Z5761 u102 102),(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u109 Z2328 109),(R Z6764 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3320⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1772,(R Z6062 u92 92),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3551⟩,⟨⟨Z752,(R Z5150 u78 78),Z752,Z752⟩,⟨Z2032,(R (R Z6292 u16 16) u64 64),Z2032,Z2032⟩,⟨Z2801,(R Z7302 u16 16),Z2801,Z2801⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),(R Z5179 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2062,(R Z6358 u83 83),Z2062,Z2062⟩,⟨Z2844,(R (R Z7358 u16 16) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u84 Z179 84),(R Z4328 u29 29),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1188 87),(R Z5496 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2237 107),(R (R Z6568 u64 64) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3143 109),(R (R Z7677 u64 64) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z346 87),Z4774,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1600 87),(R Z5818 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2456 u64 64),Z6857,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3392⟩,⟨⟨(R u107 Z551 107),Z5020,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1849,(R Z6130 u92 92),Z1849,Z1849⟩,⟨Z2633,Z7022,Z2633,Z2633⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R Z5260 u29 29) u102 102),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2094,Z6424,Z2094,Z2094⟩,⟨Z2874,(R Z7411 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4524 u29 29) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5720 u29 29),Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z6662,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7822 u64 64),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z380,(R Z4860 u102 102),Z380,Z380⟩,⟨(R u91 Z1617 91),(R Z5976 u83 83),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2491 49),(R Z6916 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩,⟨⟨Z604,(R Z5051 u124 124),Z604,Z604⟩,⟨Z1886,Z6190,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z7112 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨(R (R Z1064 u23 23) u29 29),Z5299,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2169,(R Z6468 u88 88),Z2169,Z2169⟩,⟨Z2960,(R (R Z7505 u83 83) u88 88),Z2960,Z2960⟩⟩,⟨⟨Z268,(R Z4551 u29 29),Z268,Z268⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5739 u29 29),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u1 Z414 1),(R Z4912 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6032,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),Z6939,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨(R u109 Z663 109),(R (R Z5099 u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1962,(R Z6244 u16 16),Z1962,Z1962⟩,⟨(R u126 Z2762 126),(R Z7251 u92 92),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3756⟩⟩,⟨⟨⟨Z152,(R Z4166 u78 78),Z152,Z152⟩,⟨(R u30 Z1104 30),Z5467,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u43 Z2219 43),Z6510,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3054,(R Z7639 u88 88),Z3054,Z3054⟩⟩,⟨⟨Z318,(R Z4733 u78 78),Z318,Z318⟩,⟨Z1507,Z5768,Z1507,Z1507⟩,⟨(R u45 Z2333 45),(R Z6773 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3325⟩,⟨⟨(R u90 Z495 90),(R Z4963 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1781,Z6080,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3583⟩,⟨⟨Z773,(R (R Z5157 u78 78) u102 102),Z773,Z773⟩,⟨Z2046,(R Z6302 u88 88),Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R (R Z7314 u16 16) u83 83),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2066,(R Z6380 u83 83),Z2066,Z2066⟩,⟨Z2853,(R Z7373 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u84 Z183 84),Z4332,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R Z5507 u124 124),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨(R u107 Z2241 107),Z6622,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),(R (R Z7684 u64 64) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z356,Z4804,Z356,Z356⟩,⟨(R u91 Z1604 91),Z5843,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6871,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3399⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5032 u102 102),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1858,Z6152,Z1858,Z1858⟩,⟨Z2660,(R Z7026 u64 64),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5264 u29 29),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R Z2098 u102 102),Z6434,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2883,(R (R Z7424 u88 88) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z233 65),(R Z4534 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5725 u29 29) u102 102),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2277 107),(R Z6669 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),(R Z7841 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z388,Z4872,Z388,Z388⟩,⟨(R u30 Z1627 30),Z5986,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2499 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3463⟩,⟨⟨(R Z615 u92 92),(R Z5064 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1890,Z6210,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7162 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4112 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1071 87),(R Z5454 u29 29),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2178,(R Z6474 u88 88),Z2178,Z2178⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7573 u88 88),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4568,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z5744 u29 29) u124 124),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u109 Z2320 109),Z6725,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z440 65),(R Z4920 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1731,(R Z6040 u16 16),Z1731,Z1731⟩,⟨Z2522,Z6944,Z2522,Z2522⟩,Z3521⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5140 u29 29) u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1969,(R (R Z6256 u16 16) u92 92),Z1969,Z1969⟩,⟨(R u126 Z2778 126),Z7280,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3761⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4174 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1112 30),Z5472,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u43 Z2224 43),(R Z6530 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3073 u64 64),(R (R Z7649 u88 88) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z330,Z4747,Z330,Z330⟩,⟨(R Z1516 u94 94),Z5775,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),Z6789,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨(R u90 Z505 90),(R (R Z5004 u29 29) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u43 Z1792 43),Z6094,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R Z6977 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3601⟩,⟨⟨Z808,(R (R Z5162 u78 78) u124 124),Z808,Z808⟩,⟨Z2050,Z6320,Z2050,Z2050⟩,⟨(R u87 Z2823 87),(R (R Z7332 u16 16) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z813,(R (R Z5168 u78 78) u102 102),Z813,Z813⟩,⟨Z2055,Z6336,Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R (R Z7338 u16 16) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z172,(R Z4209 u29 29),Z172,Z172⟩,⟨Z1128,(R Z5478 u124 124),Z1128,Z1128⟩,⟨(R u107 Z2229 107),(R Z6546 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3117 45),(R (R Z7666 u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z335,(R Z4759 u78 78),Z335,Z335⟩,⟨(R (R u30 (R (R Z1541 u26 26) u29 29) 30) u62 62),(R Z5792 u102 102),(R (R u30 (R (R Z1541 u26 26) u29 29) 30) u62 62),(R (R u30 (R (R Z1541 u26 26) u29 29) 30) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6812,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3357⟩,⟨⟨(R u43 Z521 43),(R (R Z5009 u29 29) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1818 107),(R Z6106 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6995 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3870,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2081,(R (R Z6398 u64 64) u83 83),Z2081,Z2081⟩,⟨(R Z2865 u64 64),(R Z7383 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z189,Z4368,Z189,Z189⟩,⟨Z1216,(R Z5712 u29 29),Z1216,Z1216⟩,⟨(R u43 Z2247 43),Z6642,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3196 126),(R Z7750 u92 92),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z365,(R (R Z4851 u29 29) u102 102),Z365,Z365⟩,⟨(R u91 Z1610 91),(R Z5861 u124 124),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2481,Z6895,Z2481,Z2481⟩,Z3434⟩,⟨⟨Z579,Z5042,Z579,Z579⟩,⟨Z1875,(R Z6170 u16 16),Z1875,Z1875⟩,⟨(R u84 Z2670 84),(R Z7035 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),Z5270,(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2892 u88 88),(R Z7432 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z249,(R Z4540 u29 29),Z249,Z249⟩,⟨(R u90 Z1287 90),(R (R Z5731 u29 29) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2307 45),Z6690,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3244⟩,⟨⟨(R Z400 u88 88),Z4885,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z6008,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2509 113),(R Z6928 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨(R u45 Z625 45),(R Z5069 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u109 Z1930 109),Z6222,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7196,Z2734,Z2734⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4131 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1093,(R Z5459 u29 29),Z1093,Z1093⟩,⟨Z2204,(R Z6486 u88 88),Z2204,Z2204⟩,⟨(R u43 Z3005 43),(R Z7617 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4588,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u92 92),(R Z5753 u102 102),(R (R u91 (R Z1411 u83 83) 91) u92 92),(R (R u91 (R Z1411 u83 83) 91) u92 92)⟩,⟨(R u109 Z2325 109),Z6742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩,⟨⟨Z463,Z4956,Z463,Z463⟩,⟨Z1754,Z6052,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6961 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5145 u29 29) u78 78) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2020,(R Z6284 u16 16),Z2020,Z2020⟩,⟨Z2792,(R (R Z7295 u16 16) u88 88),Z2792,Z2792⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,(R Z5173 u78 78),Z823,Z823⟩,⟨Z2059,(R Z6348 u64 64),Z2059,Z2059⟩,⟨Z2840,(R (R Z7355 u16 16) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z176,(R Z4222 u102 102),Z176,Z176⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5487 u102 102),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u107 Z2234 107),(R Z6558 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7673 u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4765 u78 78) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z5806,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3378⟩,⟨⟨(R u107 Z545 107),Z5014,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1837,(R Z6122 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7016,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),Z5221,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2085,(R Z6410 u92 92),Z2085,Z2085⟩,⟨Z2869,(R (R Z7391 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z206 1),(R Z4518 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R Z5717 u29 29) u102 102),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u43 Z2251 43),Z6654,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R (R Z7758 u64 64) u92 92),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4856 u29 29) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1614,(R Z5966 u16 16),Z1614,Z1614⟩,⟨Z2485,(R Z6905 u88 88),Z2485,Z2485⟩,Z3451⟩,⟨⟨(R Z590 u16 16),Z5047,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1882,Z6184,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7063 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4078 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5284,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6462 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7475,Z2942,Z2942⟩⟩,⟨⟨Z262,(R (R Z4544 u29 29) u124 124),Z262,Z262⟩,⟨(R u90 Z1342 90),(R (R Z5735 u29 29) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2311 45),(R Z6700 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3262⟩,⟨⟨(R Z404 u88 88),(R Z4904 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z6018,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2514 113),Z6933,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨(R u109 Z657 109),(R (R Z5094 u78 78) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1950,(R Z6236 u16 16),Z1950,Z1950⟩,⟨Z2757,(R Z7232 u88 88),Z2757,Z2757⟩,Z3724⟩⟩,⟨⟨⟨Z146,(R Z4153 u78 78),Z146,Z146⟩,⟨Z1099,Z5464,Z1099,Z1099⟩,⟨(R u43 Z2213 43),(R Z6494 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z7626 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z307,(R Z4632 u102 102),Z307,Z307⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),(R Z5762 u102 102),(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨Z2329,(R (R Z6767 u16 16) u88 88),Z2329,Z2329⟩,Z3321⟩,⟨⟨Z477,Z4960,Z477,Z477⟩,⟨(R Z1778 u102 102),Z6074,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3553⟩,⟨⟨Z753,(R Z5151 u78 78),Z753,Z753⟩,⟨Z2035,(R Z6296 u83 83),Z2035,Z2035⟩,⟨Z2804,(R Z7303 u16 16),Z2804,Z2804⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u78 78),(R (R Z5180 u78 78) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2063,(R (R Z6362 u83 83) u92 92),Z2063,Z2063⟩,⟨Z2846,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z180,Z4329,Z180,Z180⟩,⟨(R u87 Z1189 87),Z5499,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2238 107),Z6602,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3145 109),(R Z7678 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z348,Z4783,Z348,Z348⟩,⟨Z1601,(R Z5819 u102 102),Z1601,Z1601⟩,⟨(R Z2457 u16 16),Z6863,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3393⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5023,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1850,(R Z6132 u92 92),Z1850,Z1850⟩,⟨Z2642,Z7023,Z2642,Z2642⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z5261 u29 29),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2095,Z6428,Z2095,Z2095⟩,⟨Z2877,Z7417,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z227 65),(R Z4528 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5721 u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2272 107),Z6664,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7826 u64 64),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z381,Z4864,Z381,Z381⟩,⟨(R u87 Z1618 87),Z5978,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2492 49),(R Z6917 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3458⟩,⟨⟨(R Z612 u92 92),Z5053,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1887,(R Z6194 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7114 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R Z5300 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2175,(R Z6469 u88 88),Z2175,Z2175⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7568 u88 88) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z269,(R Z4552 u29 29),Z269,Z269⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z5740 u29 29) u124 124),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u109 Z2315 109),(R Z6715 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z420 1),(R (R Z4913 u78 78) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6034,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6940,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨(R u109 Z664 109),(R Z5101 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1964,(R (R Z6246 u16 16) u88 88),Z1964,Z1964⟩,⟨(R u126 Z2769 126),(R Z7254 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3758⟩⟩,⟨⟨⟨Z154,(R Z4168 u78 78),Z154,Z154⟩,⟨(R u30 Z1106 30),Z5468,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u43 Z2221 43),Z6514,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3056,(R (R Z7645 u88 88) u92 92),Z3056,Z3056⟩⟩,⟨⟨(R Z323 u23 23),Z4736,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1513 u94 94),Z5769,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3326⟩,⟨⟨(R u90 Z499 90),Z4965,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1782 u102 102),Z6084,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),(R Z6974 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩,⟨⟨Z774,(R Z5158 u78 78),Z774,Z774⟩,⟨Z2047,(R Z6304 u88 88),Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R (R Z7320 u16 16) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5211 u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2067,(R Z6384 u83 83),Z2067,Z2067⟩,⟨Z2856,(R (R Z7376 u16 16) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u84 Z184 84),Z4344,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R Z5708 u29 29),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R u43 Z2243 43),(R Z6628 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3185 126),(R (R Z7686 u64 64) u88 88),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z357,(R Z4805 u102 102),Z357,Z357⟩,⟨(R u91 Z1605 91),(R Z5854 u124 124),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨Z2476,Z6872,Z2476,Z2476⟩,Z3403⟩,⟨⟨Z565,(R Z5035 u102 102),Z565,Z565⟩,⟨Z1859,Z6154,Z1859,Z1859⟩,⟨(R u84 Z2661 84),Z7027,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z5265 u29 29) u124 124),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R Z2099 u102 102),Z6438,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2888 u88 88),(R Z7427 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4536 u29 29),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 (R u90 Z1281 90) 91),(R (R Z5726 u29 29) u102 102),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u45 Z2299 45),(R Z6670 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),(R Z7842 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z390,(R Z4876 u102 102),Z390,Z390⟩,⟨(R u30 Z1636 30),(R Z5990 u92 92),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2505 49),(R Z6921 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨(R Z616 u92 92),(R (R Z5065 u78 78) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u45 Z1892 45),Z6214,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1072 87),(R Z5455 u29 29),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2196,(R Z6476 u88 88),Z2196,Z2196⟩,⟨(R u126 Z2989 126),(R Z7574 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4570,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u92 92),(R Z5746 u29 29),(R (R u91 (R Z1407 u83 83) 91) u92 92),(R (R u91 (R Z1407 u83 83) 91) u92 92)⟩,⟨(R u109 Z2321 109),Z6727,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z449 65),Z4922,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1742,Z6042,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6945 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3522⟩,⟨⟨Z724,(R (R Z5141 u29 29) u78 78),Z724,Z724⟩,⟨Z2008,(R Z6269 u16 16),Z2008,Z2008⟩,⟨(R Z2783 u102 102),(R Z7282 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4176 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1113 30),(R Z5473 u102 102),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u43 Z2225 43),(R Z6538 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3075 u64 64),(R (R (R Z7651 u64 64) u88 88) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z331,Z4750,Z331,Z331⟩,⟨(R Z1517 u94 94),(R Z5776 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6794 u83 83) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3339⟩,⟨⟨(R Z507 u78 78),(R Z5005 u29 29),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u43 Z1793 43),Z6096,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R Z6978 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3602⟩,⟨⟨Z809,(R Z5164 u78 78),Z809,Z809⟩,⟨Z2051,Z6326,Z2051,Z2051⟩,⟨Z2827,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2827,Z2827⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,(R (R (R Z5169 u78 78) u102 102) u124 124),Z820,Z820⟩,⟨Z2056,Z6338,Z2056,Z2056⟩,⟨(R u87 Z2832 87),(R (R Z7339 u16 16) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4210 u29 29),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1131,Z5480,Z1131,Z1131⟩,⟨(R u107 Z2230 107),(R Z6548 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3119 45),(R Z7667 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4760 u78 78) u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),Z5797,(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6817 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3359⟩,⟨⟨(R u43 Z525 43),(R Z5011 u29 29),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1819 107),(R Z6108 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6997 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z5216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2082,(R (R Z6400 u64 64) u83 83),Z2082,Z2082⟩,⟨(R Z2866 u64 64),(R (R Z7387 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z194,(R Z4514 u29 29),Z194,Z194⟩,⟨Z1217,(R Z5713 u29 29),Z1217,Z1217⟩,⟨(R u43 Z2248 43),Z6646,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3198 126),(R Z7751 u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z366,(R Z4853 u29 29),Z366,Z366⟩,⟨(R u91 Z1611 91),Z5960,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨Z2482,(R Z6900 u64 64),Z2482,Z2482⟩,Z3436⟩,⟨⟨(R Z586 u16 16),Z5043,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1876,Z6174,Z1876,Z1876⟩,⟨(R u84 Z2673 84),(R Z7036 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),Z5271,(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6450 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2898 49),(R (R Z7433 u64 64) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z256,(R (R Z4541 u29 29) u124 124),Z256,Z256⟩,⟨(R u91 Z1292 91),(R Z5732 u29 29),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2308 45),Z6692,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3258⟩,⟨⟨Z401,Z4894,Z401,Z401⟩,⟨(R (R Z1674 u92 92) u94 94),Z6012,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2510 113),(R Z6929 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R u45 Z627 45),(R (R Z5091 u29 29) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u109 Z1931 109),Z6226,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R Z7215 u88 88),Z2737,Z2737⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4146 u29 29) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5460 u29 29),Z1095,Z1095⟩,⟨Z2205,(R Z6488 u88 88),Z2205,Z2205⟩,⟨(R u43 Z3011 43),Z7619,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z300,Z4600,Z300,Z300⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5756,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u109 Z2326 109),(R Z6747 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨Z466,Z4957,Z466,Z466⟩,⟨Z1755,(R Z6054 u88 88),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6964,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩,⟨⟨(R Z749 u16 16),(R (R Z5147 u29 29) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2021,(R Z6288 u16 16),Z2021,Z2021⟩,⟨Z2793,(R Z7300 u16 16),Z2793,Z2793⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),(R (R Z5175 u78 78) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2060,(R Z6350 u83 83),Z2060,Z2060⟩,⟨Z2841,(R (R Z7356 u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z177 84),(R Z4325 u29 29),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5494,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2235 107),(R Z6560 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7674 u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4767 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),Z5807,(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6833,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3382⟩,⟨⟨(R u107 Z547 107),Z5015,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1841,(R Z6124 u88 88),Z1841,Z1841⟩,⟨(R Z2626 u83 83),Z7018,(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z5258 u29 29),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2092,(R Z6412 u92 92),Z2092,Z2092⟩,⟨Z2871,(R (R Z7394 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z221 65),(R Z4519 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z5718 u29 29),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u43 Z2252 43),Z6658,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7802 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4858 u29 29),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5972,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2486,Z6911,Z2486,Z2486⟩,Z3452⟩,⟨⟨(R Z591 u16 16),(R Z5048 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1884,(R Z6186 u88 88),Z1884,Z1884⟩,⟨(R u49 Z2692 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4079 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5297,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6464 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7478 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z263,(R Z4549 u29 29),Z263,Z263⟩,⟨(R u90 Z1343 90),(R Z5737 u29 29),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2312 45),(R Z6706 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨(R Z405 u88 88),(R Z4906 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1678,Z6020,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R Z6934 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R u109 Z659 109),(R Z5096 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1956,(R (R Z6240 u16 16) u83 83),Z1956,Z1956⟩,⟨(R Z2759 u62 62),(R Z7234 u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3733⟩⟩,⟨⟨⟨Z148,(R Z4156 u78 78),Z148,Z148⟩,⟨(R u30 Z1100 30),(R Z5465 u102 102),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u43 Z2214 43),Z6502,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7628,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z309,(R Z4636 u102 102),Z309,Z309⟩,⟨Z1503,(R Z5763 u102 102),Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3322⟩,⟨⟨(R Z484 u26 26),Z4961,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1779 u102 102),Z6077,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),Z6969,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3555⟩,⟨⟨Z758,(R Z5152 u78 78),Z758,Z758⟩,⟨Z2043,Z6298,Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R (R (R Z7308 u16 16) u83 83) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z828,(R Z5182 u78 78),Z828,Z828⟩,⟨Z2064,(R (R Z6364 u83 83) u92 92),Z2064,Z2064⟩,⟨Z2847,(R Z7371 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u84 Z181 84),Z4330,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1190 87),(R Z5500 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2239 107),Z6606,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3147 109),(R (R Z7681 u64 64) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z353,(R Z4802 u29 29),Z353,Z353⟩,⟨Z1602,(R Z5828 u102 102),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),Z6865,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3394⟩,⟨⟨(R u107 Z556 107),Z5024,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1853,Z6140,Z1853,Z1853⟩,⟨Z2645,Z7024,Z2645,Z2645⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3930 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z926 90),(R Z5262 u29 29),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2096 u102 102),Z6430,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2878,Z7419,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z231 65),(R Z4530 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z5722 u29 29) u124 124),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2273 107),Z6665,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,(R Z7831 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z383,(R Z4868 u102 102),Z383,Z383⟩,⟨Z1625,Z5980,Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R (R Z6918 u16 16) u83 83),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩,⟨⟨Z613,(R Z5058 u78 78),Z613,Z613⟩,⟨Z1888,Z6206,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1067 u29 29),Z5303,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2176,(R Z6470 u88 88),Z2176,Z2176⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7571 u88 88),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z276,Z4556,Z276,Z276⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5742 u29 29),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u109 Z2316 109),Z6718,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3298⟩,⟨⟨Z429,(R Z4914 u78 78),Z429,Z429⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6038 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6941,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3517⟩,⟨⟨(R Z665 u78 78),(R (R Z5138 u29 29) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1965,(R (R Z6248 u16 16) u88 88),Z1965,Z1965⟩,⟨(R u126 Z2771 126),(R Z7277 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3759⟩⟩,⟨⟨⟨Z156,(R Z4170 u78 78),Z156,Z156⟩,⟨(R u30 Z1109 30),Z5469,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u43 Z2222 43),Z6518,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3061,(R (R Z7646 u88 88) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z328,(R Z4740 u29 29),Z328,Z328⟩,⟨(R Z1514 u94 94),Z5770,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6781 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩,⟨⟨Z500,(R Z5002 u29 29),Z500,Z500⟩,⟨Z1784,Z6086,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z6975 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3598⟩,⟨⟨Z775,(R Z5159 u78 78),Z775,Z775⟩,⟨Z2048,(R Z6312 u92 92),Z2048,Z2048⟩,⟨Z2821,(R Z7328 u16 16),Z2821,Z2821⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2068,(R Z6388 u83 83),Z2068,Z2068⟩,⟨Z2859,(R Z7377 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R Z5709 u29 29) u102 102),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨(R u43 Z2244 43),Z6630,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3186 126),(R (R Z7687 u64 64) u88 88),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z359,Z4809,Z359,Z359⟩,⟨(R u87 Z1606 87),Z5856,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2477,(R Z6885 u16 16),Z2477,Z2477⟩,Z3418⟩,⟨⟨Z567,Z5038,Z567,Z567⟩,⟨Z1862,Z6156,Z1862,Z1862⟩,⟨(R u84 Z2664 84),(R Z7030 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5267 u29 29),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2100,Z6440,Z2100,Z2100⟩,⟨(R Z2889 u88 88),(R Z7428 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4537 u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z5727 u29 29) u102 102),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u45 Z2300 45),Z6676,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),(R Z7847 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z392,(R Z4878 u102 102),Z392,Z392⟩,⟨(R (R Z1650 u16 16) u64 64),Z6000,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨(R Z617 u92 92),(R Z5066 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u45 Z1898 45),Z6216,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z7181 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1082 87),(R (R Z5456 u29 29) u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2201,(R Z6478 u88 88),Z2201,Z2201⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7576 u88 88),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4572,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R Z5747 u29 29) u124 124),(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R u91 (R Z1408 u83 83) 91) u92 92)⟩,⟨(R u109 Z2322 109),(R Z6730 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z455,(R Z4926 u29 29),Z455,Z455⟩,⟨Z1746,Z6044,Z1746,Z1746⟩,⟨(R u49 Z2525 49),(R Z6946 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩,⟨⟨Z741,(R (R Z5142 u29 29) u78 78),Z741,Z741⟩,⟨Z2015,(R Z6270 u16 16),Z2015,Z2015⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4180 u78 78) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,Z5474,Z1114,Z1114⟩,⟨(R u107 Z2226 107),(R Z6540 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3077 u64 64),(R Z7660 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4751 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1518,Z5779,Z1518,Z1518⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6800 u83 83),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3351⟩,⟨⟨Z512,(R Z5006 u29 29),Z512,Z512⟩,⟨(R u43 Z1801 43),(R Z6098 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R Z6979 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3608⟩,⟨⟨Z810,(R (R Z5165 u78 78) u102 102),Z810,Z810⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨(R u87 Z2828 87),(R (R Z7335 u16 16) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27146 ok27146)
