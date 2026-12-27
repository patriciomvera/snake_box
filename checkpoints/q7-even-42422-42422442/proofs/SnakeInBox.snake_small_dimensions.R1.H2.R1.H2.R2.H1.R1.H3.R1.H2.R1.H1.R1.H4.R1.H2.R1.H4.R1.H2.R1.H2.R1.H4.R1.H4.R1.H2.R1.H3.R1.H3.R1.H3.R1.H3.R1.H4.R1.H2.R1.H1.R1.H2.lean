import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s37446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 801734196187250730) (lf 57349)) (node (lf 1351843) (lf 7822131135164449013776) (lf 1351843) (lf 1351843)) (node (lf 34638710399027) (lf 7822239229252087496734) (lf 34638710399027) (lf 34638710399027)) (node (lf 17181638864) (lf 127556100186174) (lf 17181638864) (lf 17181638864))) (node (node (lf 92918464454791) (lf 3359067) (lf 140750642249788) (lf 92918464454791)) (node (lf 15637749925) (lf 116553869918232) (lf 15637749925) (lf 15637749925)) (node (lf 69823216672815) (lf 9371873823335123632168) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925323) (lf 7674701293364533772296) (lf 1925323) (lf 1925323))) (node (node (lf 96217938911367) (lf 102265520603160) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585063) (lf 1135009369000722456) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436383241) (lf 7600977388355065577518) (lf 5436383241) (lf 5436383241)) (node (lf 139104664461525) (lf 1098955282677465100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558232961156) (lf 927840490224205876) (lf 116558232961156) (lf 116558232961156)) (node (lf 92484965266054652776169490) (lf 1135006070465789980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 9371873836529263165504) (lf 679955) (lf 679955)) (node (lf 141304358953199) (lf 140753058824212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597575) (lf 3506487) (lf 1153035865225297962) (lf 1597575)) (node (lf 99517145063557) (lf 7600833256674315042832) (lf 99517145063557) (lf 99517145063557)) (node (lf 138001260109995) (lf 9371864810638310735902) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 7674476113383164837896) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3277173) (lf 1099005865581510724) (lf 13624254603)) (node (lf 129205167038635) (lf 783718697226534936) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911309471) (lf 7084369473998944649260) (lf 105015911309471) (lf 105015911309471)) (node (lf 128658162942124) (lf 7674485122781442850828) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 44531361898505) (lf 107214061027356) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105904783) (lf 756691601501437980) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249052440094493458500) (lf 9297996781644673400884) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17114783987) (lf 765690006005432334) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 918841539252813888) (lf 1677893641) (lf 1677893641)) (node (lf 8929061901273685835922) (lf 927847081589604380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 936823495659749384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 1044931881579446308) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 7231979457584931782704) (lf 4630814725)) (node (lf 100617059377319) (lf 9371756716550672252944) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570860061) (lf 7084333443002902364200) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 738665109706276872) (lf 1908965) (lf 1908965))) (node (node (lf 81000834017453136398098436) (lf 3473789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350181) (lf 927836086473162776) (lf 33538393350181) (lf 33538393350181)) (node (lf 4362592317) (lf 7822338316140471222316) (lf 4362592317) (lf 4362592317)) (node (lf 140203773452495) (lf 7010501415318493364236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015049) (lf 116561319460892) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719405) (lf 837761893560287260) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 7822257256844736544822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523833403) (lf 1044925283435839508) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878293) (lf 711647907975200784) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 6715371534432717832222) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 1098994317488193556) (lf 1630359) (lf 1630359)) (node (lf 3293461) (lf 8781587017975575740452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 882803388063383602) (lf 9597689991)) (node (lf 26940786647049) (lf 9371864802941729341456) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244527) (lf 7527109343968265453608) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911047) (lf 792708305234821128) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 878297594512916496) (lf 43432789794827) (lf 43432789794827)) (node (lf 792728653582860428) (lf 918833285130780696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6778691653) (lf 6863008546213539004462) (lf 6778691653) (lf 6778691653)) (node (lf 7852679219) (lf 1153014972490792972) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 864783498371137576) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1144008871808172060) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465229) (lf 7600923351756606799930) (lf 5436465229) (lf 5436465229)) (node (lf 14020088513050675216444) (lf 9002812830075578630164) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 855771350710796430) (lf 783705503086903312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12282388647) (lf 9297933719155262193694) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 127557510185002) (lf 2056403) (lf 2056403)) (node (lf 3227941) (lf 140748628918310) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 936842186350624810) (lf 90119)) (node (lf 1351717) (lf 6420223621556246741008) (lf 1351717) (lf 1351717)) (node (lf 67624059232299) (lf 7527109338470707314718) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 127557308244048) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3318163) (lf 130857453862972) (lf 756683911430455428)) (node (lf 15637749897) (lf 774706000279355416) (lf 15637749897) (lf 15637749897)) (node (lf 96114251527134608856891438) (lf 6862972516317008347180) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 16040943787) (lf 1044949471886704648) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 112161125400600) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 954868679756480536) (lf 105015240155307) (lf 105015240155307)) (node (lf 180325276221448) (lf 9298086850338686091310) (lf 180325276221448) (lf 180325276221448)) (node (lf 1135041812513980628) (lf 8781505939988143390732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116560313360516) (lf 1144013272338382900) (lf 116560313360516) (lf 116560313360516)) (node (lf 100617462112403) (lf 918834384642424860) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728659) (lf 7822347340931912024140) (lf 1728659) (lf 1728659)) (node (lf 1153061709118619838) (lf 1044926384021225508) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1153052357899960362) (lf 1335443)) (node (lf 125905692565637) (lf 6715398548333900709904) (lf 125905692565637) (lf 125905692565637)) (node (lf 1126004372998013082) (lf 9372080983420424912926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 1152998479547695112) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3408249) (lf 1099005866386817104) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 864783491727163416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551866527) (lf 9371765739143089799212) (lf 140200551866527) (lf 140200551866527)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 102265520603164) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 819741997224149020) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052438445024641036) (lf 7822284277342989189172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781943) (lf 1044931880103051278) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 64325524299827) (lf 927853678659469340) (lf 64325524299827) (lf 64325524299827)) (node (lf 974919) (lf 950349690724188172) (lf 974919) (lf 974919)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 7674728336952530599984) (lf 13221568645)) (node (lf 127004935774343) (lf 9297978747454954586128) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723839311917) (lf 6862999535715749363752) (lf 68723839311917) (lf 68723839311917)) (node (lf 2007269) (lf 6494001586253917896712) (lf 2007269) (lf 2007269))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316686594672508964) (lf 810743593928343576) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12953575601) (lf 9298086849239174463532) (lf 12953575601) (lf 12953575601)) (node (lf 1144045712696983758) (lf 9002749775282748817420) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697043081) (lf 139648916504604) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477615) (lf 954855485616750620) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967755) (lf 7600923349557583544374) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980599019) (lf 1044926382947483668) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 810727101253746704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16443154597) (lf 7600815249972386922526) (lf 16443154597) (lf 16443154597)) (node (lf 778333) (lf 950356289404665892) (lf 778333) (lf 778333)) (node (lf 3473689) (lf 6494019617145101828134) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 140749434224690) (lf 10134610055)) (node (lf 11342766245) (lf 9371900831738748370960) (lf 11342766245) (lf 11342766245)) (node (lf 35738356211743) (lf 9371783751342576058408) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870068535266164902) (lf 8781442887394336833544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 864780748316999696) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349391) (lf 1144013269854748696) (lf 26941189349391) (lf 26941189349391)) (node (lf 1026937276964839618) (lf 7822239238048180518958) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16846315699) (lf 7674638245168773726220) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783057) (lf 864786790262095900) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465169) (lf 7822338323837052616762) (lf 5436465169) (lf 5436465169)) (node (lf 141304224768245) (lf 936830091722719252) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 2080579601) (lf 864770297587531792) (lf 2080579601) (lf 2080579601)) (node (lf 16577388711) (lf 7822203200455068467230) (lf 16577388711) (lf 16577388711)) (node (lf 2056347) (lf 116010288382000) (lf 2056347) (lf 2056347)) (node (lf 3162407) (lf 1044949473899970598) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 140748897353770) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 7822176171160722800656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124558541550665754) (lf 7527136360068471586846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 17181769823) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3342691) (lf 140753863868476) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 837756396002066456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117051) (lf 7822203208151649861676) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980467885) (lf 1071984263790706696) (lf 16980467885) (lf 16980467885))) (node (node (lf 7600842271574514024582) (lf 138549404860440) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 1135019264605519896) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 9372080992216517935150) (lf 15772262603) (lf 15772262603)) (node (lf 9298262528114529304756) (lf 1153029266142167052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691241495) (lf 1135014320695902262) (lf 3691241495) (lf 3691241495)) (node (lf 102816619585683) (lf 1144014369366392860) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879364) (lf 9298113889528636407886) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249067261) (lf 7010528450110397169700) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 872488965) (lf 3309885) (lf 1044932981896396848) (lf 872488965)) (node (lf 8412526037914533249156) (lf 9297942718657935556624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222026797) (lf 7084324435803647606824) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 1044913188002447368) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3506553) (lf 140753864818804) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1134999473395925016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551768223) (lf 9297996777246626889772) (lf 140200551768223) (lf 140200551768223)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398541) (lf 105557613084700) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651750) (lf 927828389891653660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 9371864822732938641460) (lf 13758980237) (lf 13758980237)) (node (lf 25233899636) (lf 127552878772238) (lf 25233899636) (lf 25233899636))) (node (node (lf 12550660251) (lf 1144021520621748288) (lf 12550660251) (lf 12550660251)) (node (lf 33538661720085) (lf 1135020364117164060) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777875) (lf 116007872462860) (lf 1777875) (lf 1777875)) (node (lf 3244301) (lf 936838887815741476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 9002947953457562779696) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 7822257235954015617040) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68723570810909) (lf 9371756729744811786280) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 1044926382142177288) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686315) (lf 918829986595848216) (lf 11879686315) (lf 11879686315)) (node (lf 140750441922736) (lf 9372080991117006307372) (lf 140750441922736) (lf 140750441922736)) (node (lf 1144045712428351662) (lf 6567806579146423091212) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936828446616682632) (lf 878304192522305566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477613) (lf 810742494416699420) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 7822338321638029361206) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816699) (lf 9002776801278559600660) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572064459407374) (lf 918813493921251344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 950352991003951142) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 1044931881713664038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 882809985133166652) (lf 13356032135)) (node (lf 128104984289447) (lf 94560953008152) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956063) (lf 9298023796645367906344) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108541542568) (lf 7674647250169005228040) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387271) (lf 1144003925214478352) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060967) (lf 927841584031383576) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 7527109347266800336942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389566565) (lf 1153018271025725452) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751733905) (lf 1135002771930857500) (lf 106114751733905) (lf 106114751733905)) (node (lf 663569) (lf 9371900854828492554298) (lf 663569) (lf 663569)) (node (lf 2089087) (lf 140747420958740) (lf 2089087) (lf 2089087))) (node (node (lf 4362313753) (lf 1134986279256293392) (lf 4362313753) (lf 4362313753)) (node (lf 12953510057) (lf 7084360459103108497438) (lf 12953510057) (lf 12953510057)) (node (lf 6241820701) (lf 127555294879794) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 1153052357631524902) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1044942877098541098) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 6641602564839673528336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911276699) (lf 9371810767442782191646) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3441009) (lf 140753059168318) (lf 2885804043)) (node (lf 90068884532267569981440010) (lf 954849988058529816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691307167) (lf 7084360466799689891884) (lf 106115691307167) (lf 106115691307167)) (node (lf 15369609389) (lf 6051171644292049518604) (lf 15369609389) (lf 15369609389))) (node (node (lf 26939175854093) (lf 92369915805724) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 1144027563506122776) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634004080183119200394) (lf 9297978767246163886132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1040503) (lf 1099005861823414284) (lf 1040503) (lf 1040503))) (node (node (lf 12282224791) (lf 1135014320964337722) (lf 12282224791) (lf 12282224791)) (node (lf 6863008549520194945170) (lf 954865381221548060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704470204565) (lf 950352988990685192) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304291885248) (lf 1153014974101405732) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 127555160473648) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 7084360451406527102992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 9371720700947792756776) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 1044916486537379848) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 819749693805658136) (lf 26941055131661) (lf 26941055131661)) (node (lf 9371810785588751483038) (lf 7822284272944942678060) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449731119) (lf 6272631652368769122316) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 113262784528412) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 774711497837576220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758931085) (lf 9298113875234985246772) (lf 13758931085) (lf 13758931085)) (node (lf 8523849851) (lf 6272631656766815633428) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 1135023667417153620) (lf 1946378253) (lf 1946378253)) (node (lf 11363716799950764785684) (lf 1144052852273938460) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728711) (lf 1098994316951322636) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 140748494700580) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 140753059053616) (lf 1006706695)) (node (lf 1384489) (lf 7600923328666862616592) (lf 1384489) (lf 1384489)) (node (lf 95509714816837451367415836) (lf 7600878305864728363048) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 107212047613968) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 1144009971319816216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663171) (lf 7600869301964008489006) (lf 1663171) (lf 1663171)) (node (lf 202317522141232) (lf 7674611223571009454092) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 936845489248239752) (lf 954870333990141982) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288670225) (lf 918828887084204060) (lf 3288670225) (lf 3288670225)) (node (lf 1071971074416623758) (lf 9298113876334496874550) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))) (node (node (lf 87421510402190) (lf 1143993478645219344) (lf 87421510402190) (lf 87421510402190)) (node (lf 11437512784544503578646) (lf 7084324430306089467934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 614427) (lf 950363986388828202) (lf 614427) (lf 614427)) (node (lf 3490079) (lf 936839987327369254) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 1098982770468175932) (lf 22541666230281)) (node (lf 11879653541) (lf 102258473926680) (lf 11879653541) (lf 11879653541)) (node (lf 34638576082975) (lf 9298077839840896450600) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449960491) (lf 127552476119048) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198713999) (lf 107212987154456) (lf 113811198713999) (lf 113811198713999)) (node (lf 25841409253391) (lf 864793387331960856) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165191) (lf 7600923345159537033262) (lf 13893165191) (lf 13893165191)) (node (lf 68727329169461) (lf 882782497342455820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 1135014320159031342) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864788446912512144) (lf 864790088797028380) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027432081) (lf 9298077853035035983936) (lf 14027432081) (lf 14027432081)) (node (lf 14093884494345342271550) (lf 1044942875622146068) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 6641539514444890226704) (lf 303139) (lf 303139)) (node (lf 12215287976) (lf 9297969747952281223198) (lf 12215287976) (lf 12215287976)) (node (lf 778319) (lf 15570985020) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 7674638261661448142890) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 9002812842170206535722) (lf 90117)) (node (lf 1368227) (lf 9297870661063897497616) (lf 1368227) (lf 1368227)) (node (lf 34638710399019) (lf 9297978755151535980574) (lf 34638710399019) (lf 34638710399019)) (node (lf 1769680) (lf 127557510348862) (lf 1769680) (lf 1769680))) (node (node (lf 92918464454789) (lf 3391835) (lf 127557308121148) (lf 92918464454789)) (node (lf 128104447385737) (lf 138546786828312) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216672799) (lf 9298113868637915480104) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925291) (lf 1044939576281907208) (lf 1925291) (lf 1925291))) (node (node (lf 113810124955783) (lf 107214866432024) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049777679) (lf 1144016568389681176) (lf 61026049777679) (lf 61026049777679)) (node (lf 180325276237892) (lf 7822338317239982850094) (lf 180325276237892) (lf 180325276237892)) (node (lf 139104664461493) (lf 140746884087820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116560313360530) (lf 927848737702264884) (lf 116560313360530) (lf 116560313360530)) (node (lf 92487031319406406334308386) (lf 1144013269854748700) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 9298113881832055013440) (lf 1745107) (lf 1745107)) (node (lf 141304358887615) (lf 1153052356423565332) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1071984266072408106) (lf 1204363)) (node (lf 125906229469349) (lf 9297933711458680799248) (lf 125906229469349) (lf 125906229469349)) (node (lf 855786745484361882) (lf 7822347315643144585246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 1044912088490803208) (lf 1925351) (lf 1925351))) (node (node (lf 10403045515) (lf 3309941) (lf 140753059217476) (lf 10403045515)) (node (lf 129204227498123) (lf 810740295393411096) (lf 129204227498123) (lf 129204227498123)) (node (lf 140200551866551) (lf 7527091331768779194412) (lf 140200551866551) (lf 140200551866551)) (node (lf 138554170245292) (lf 1044913188270882828) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 3288473615) (lf 98966985670684) (lf 3288473615) (lf 3288473615)) (node (lf 131404458746027) (lf 774706000279355420) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344237589254090412032012) (lf 9371783757939645825076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880247) (lf 792711603769704462) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261021641035644936) (lf 927848738507571264) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1482805) (lf 954868679756480540) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 127552476307464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 9002803831672416895012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 1044939578966261808) (lf 9463472261)) (node (lf 96218610196615) (lf 6863008529720864587792) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738221977645) (lf 7822203205952626606120) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 7674584199774221926408) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 954857684640038936) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362592305) (lf 9298077842039919706156) (lf 4362592305) (lf 4362592305)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697059465) (lf 138549404860444) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189333009) (lf 864783491727163420) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465358) (lf 9297996782744185028662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266875) (lf 9002749779680795328532) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878285) (lf 756683904919994384) (lf 4093878285) (lf 4093878285)) (node (lf 134702322573477) (lf 6862945487022662680606) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 140747421147156) (lf 2023575) (lf 2023575)) (node (lf 3326229) (lf 1071984265669754916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 127555294691378) (lf 10134560903)) (node (lf 1333091880732508168) (lf 7822347307946563190800) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 35738356244511) (lf 7600896320263237877800) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040911015) (lf 7010555456314998652936) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 810737552788455440) (lf 43432789794823) (lf 43432789794823)) (node (lf 1433647) (lf 927840484519739416) (lf 1433647) (lf 1433647)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577896691) (lf 792710504258076684) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 878307491728326696) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 810743593928343580) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523155985) (lf 7822284280641524072506) (lf 44535523155985) (lf 44535523155985)) (node (lf 1711436586065559612) (lf 1153019371074240532) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 2080612377) (lf 810727101253779472) (lf 2080612377) (lf 2080612377)) (node (lf 16577388723) (lf 9371720695450234617886) (lf 16577388723) (lf 16577388723)) (node (lf 1728667) (lf 1071972721200316458) (lf 1728667) (lf 1728667)) (node (lf 3260709) (lf 1044939578295173158) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 127554757820458) (lf 155655)) (node (lf 29140078370853) (lf 6715371526736136437776) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 7822257243650597011486) (lf 34638576115755) (lf 34638576115755)) (node (lf 876645) (lf 130857453862995) (lf 876645) (lf 876645))) (node (node (lf 92368171745412) (lf 3514795) (lf 134155988795452) (lf 92368171745412)) (node (lf 8560081976655523119240) (lf 783713199668314136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405495) (lf 7084333445201925619756) (lf 106115691405495) (lf 106115691405495)) (node (lf 16846250155) (lf 8781587002582412951560) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 112163272884248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 1135012667535654936) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 9371873826633658515502) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980596) (lf 9002866868873060663308) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1144021519816441908) (lf 1237015) (lf 1237015)) (node (lf 133602945179827) (lf 927841584031383580) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 9298113888429124780108) (lf 1744981) (lf 1744981)) (node (lf 1153061709118554302) (lf 6494019616045590200356) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597587) (lf 3178813) (lf 1153055656434892842) (lf 1597587)) (node (lf 6641602578041397330052) (lf 6862972500923845558288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1126002723126591642) (lf 6420241649148895789096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 6493893499862860808200) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3424633) (lf 140753059315792) (lf 13624500363)) (node (lf 8633913991695816810658) (lf 918826688060915736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 105015642808479) (lf 7084387488397454164012) (lf 105015642808479) (lf 105015642808479)) (node (lf 8523735147) (lf 6272559594774731063308) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361882121) (lf 107214866432028) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 837756396002066460) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493409292) (lf 9298023803242437673012) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1144050111280365750) (lf 1153018271159943182) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3959676955) (lf 1135014321366990912) (lf 3959676955) (lf 3959676955)) (node (lf 29140480991253) (lf 954875276826345500) (lf 29140480991253) (lf 29140480991253)) (node (lf 581655) (lf 950352989259120652) (lf 581655) (lf 581655)) (node (lf 3482023) (lf 1153019372147982372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1044942877501194288) (lf 10000375941)) (node (lf 127005875364007) (lf 9371765723749927010320) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723839311901) (lf 7084360464600666636328) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 747672308961034248) (lf 1876165) (lf 1876165))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 819750793317302296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 17248559295) (lf 9371873825534146887724) (lf 17248559295) (lf 17248559295)) (node (lf 1144045712696983726) (lf 1153011673955860492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559501) (lf 139646432993308) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719377) (lf 1134999473395925020) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 7822284278442500816950) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980598971) (lf 6494019607249497178132) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 819734300642705424) (lf 1302559) (lf 1302559)) (node (lf 16443154581) (lf 7822176178857304195102) (lf 16443154581) (lf 16443154581)) (node (lf 761939) (lf 116009483075620) (lf 761939) (lf 761939)) (node (lf 3490073) (lf 1044928583178731558) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 1044949474705276978) (lf 11208351879)) (node (lf 92919941079177) (lf 9372080975723843518480) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956087) (lf 7527136365566029725736) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638249700) (lf 9002803816279254106120) (lf 15638249700) (lf 15638249700))) (node (node (lf 96216999387275) (lf 878307490117713936) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060971) (lf 837769590141796376) (lf 61026184060971) (lf 61026184060971)) (node (lf 954875284410613892) (lf 9297978763947629002798) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224480056519836713138) (lf 1044931879968833548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 864785690951942188) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 918829986595848220) (lf 106114751766697) (lf 106114751766697)) (node (lf 663629) (lf 7822347331036307374138) (lf 663629) (lf 663629)) (node (lf 17249050875) (lf 127553281425428) (lf 17249050875) (lf 17249050875))) (node (node (lf 4362330137) (lf 918813493921284112) (lf 4362330137) (lf 4362330137)) (node (lf 9076653868811560468630) (lf 9297942726354516951070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453047988378) (lf 950373882396278832) (lf 137453047988378) (lf 137453047988378)) (node (lf 3211559) (lf 1071984265803972646) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1044939578563608618) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 9297915697060171284496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94905178124558541550600218) (lf 7600923336363444011038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 140753461166163) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3285391) (lf 1044942878440718398) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 864777994168942616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691372719) (lf 9297942734051098345516) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772262573) (lf 1099005861554978824) (lf 15772262573) (lf 15772262573))) (node (node (lf 1187857) (lf 138551552344088) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 1144026463994478616) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 6863008549512073887796) (lf 13758980235) (lf 13758980235)) (node (lf 1135041811574325428) (lf 1044949472155140108) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546515) (lf 864793393975787578) (lf 10671546515) (lf 10671546515)) (node (lf 133603213631667) (lf 864793387331960860) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200348022960848916) (lf 9371900865823608832078) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141304359002305) (lf 7674611236765148987428) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3326269) (lf 855780690384879664) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 9371729694952907980816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026781) (lf 7600833269868454576168) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1152999579059339272) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3539321) (lf 1153055660998295662) (lf 42334217707533)) (node (lf 1417261) (lf 1144006672784883736) (lf 1417261) (lf 1417261)) (node (lf 7084410014100092207262) (lf 9371783753541599313964) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7449927759) (lf 1044916486805815308) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473609) (lf 107215269134364) (lf 3288473609) (lf 3288473609)) (node (lf 8781442908838841073806) (lf 954849988058529820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432133) (lf 7822347327737772490804) (lf 14027432133) (lf 14027432133)) (node (lf 3080310) (lf 1071934784022216718) (lf 3080310) (lf 3080310))) (node (node (lf 12550627475) (lf 1135019269370642508) (lf 12550627475) (lf 12550627475)) (node (lf 64325524299813) (lf 1144027563506122780) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777863) (lf 950367282910494732) (lf 1777863) (lf 1777863)) (node (lf 3260685) (lf 127554355167268) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1153035865627951152) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 9297996761853464100880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68723570745373) (lf 6863008542915004121128) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369543845) (lf 6494019600652427411464) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401546) (lf 89619861536784) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 927837185984806936) (lf 95119232770189) (lf 95119232770189)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 7449747505) (lf 765688906493804556) (lf 7449747505) (lf 7449747505))) (node (node (lf 7674638247921714299016) (lf 878307491057238046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 819749693805658140) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 9298077847537477845046) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846315707) (lf 1153014973027663892) (lf 16846315707) (lf 16846315707))) (node (node (lf 87421577519247) (lf 927820693310210064) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307680295) (lf 6641602572536254922782) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 950356289807319082) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 1153018272770555942) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 936853181466918972) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 95660598853656) (lf 11342766217) (lf 11342766217)) (node (lf 34638576148527) (lf 9371810772940340330536) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638249640) (lf 855758700152324104) (lf 15638249640) (lf 15638249640))) (node (node (lf 113809185431687) (lf 1144021517400522768) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123601455) (lf 954863182198259736) (lf 61027123601455) (lf 61027123601455)) (node (lf 1630279) (lf 7822257252446690033710) (lf 1630279) (lf 1630279)) (node (lf 8389566549) (lf 801717703512834060) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544936) (lf 1144009971319816220) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027448525) (lf 9372080998813587701818) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544902529118) (lf 8781505944386189901844) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4362313745) (lf 1143993478645252112) (lf 4362313745) (lf 4362313745)) (node (lf 12953493673) (lf 7527082316872943042590) (lf 12953493673) (lf 12953493673)) (node (lf 8389369933) (lf 116011227922492) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 792726996932493354) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1153029268155433002) (lf 1138823)) (node (lf 99517413531813) (lf 6715389541134645952528) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 7600977379558972555294) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925349) (lf 630578718649188360) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3457393) (lf 1153052359242137662) (lf 9597722763)) (node (lf 102816082665643) (lf 1134993975837704216) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117039) (lf 7822230229749414133804) (lf 140200686117039) (lf 140200686117039)) (node (lf 16980222125) (lf 6272532573176966791180) (lf 16980222125) (lf 16980222125))) (node (node (lf 44531361898509) (lf 107213658325020) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015105904807) (lf 1135023662652096536) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 9371765743541136310324) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 140753058758668) (lf 974951) (lf 974951))) (node (node (lf 12282159239) (lf 1144016570873266234) (lf 12282159239) (lf 12282159239)) (node (lf 8929061901273753084066) (lf 1135009369000722460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1098997070630109380) (lf 116007604027400) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162371) (lf 792723698397610020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1071953475719888944) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 7527082309176361648144) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570860085) (lf 6641611585233067819048) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 1153002877594271752) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 837764092583575576) (lf 33538124898341) (lf 33538124898341)) (node (lf 9371806279240076607646) (lf 9298023798844391161900) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69826438094895) (lf 6493992581253686394892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 116553869975580) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 783718697226534940) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 9371900851529957670964) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389615731) (lf 6493992585651732906004) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944730714125) (lf 1144030866671910996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12148170917) (lf 6346436652957855711262) (lf 12148170917) (lf 12148170917)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635)) (node (lf 3178773) (lf 1044939578160955428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 1153052358302613552) (lf 2617319431)) (node (lf 26940786663461) (lf 7822284257551779889168) (lf 26940786663461) (lf 26940786663461)) (node (lf 95509714830349899516968988) (lf 9297978760649094119464) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16577798375) (lf 1044928581165465608) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 878288798419763216) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686309) (lf 819754091852234776) (lf 11879686309) (lf 11879686309)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 202317522141232) (lf 1044928581433901068) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 927836086473162780) (lf 4362477585) (lf 4362477585)) (node (lf 1071970524325265550) (lf 9371900852629469298742) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727732084797) (lf 1044931880505704468) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 104464276209814) (lf 711647907975233552) (lf 104464276209814) (lf 104464276209814)) (node (lf 11437512780695877238806) (lf 7527046288075924013086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007643) (lf 950367284923760682) (lf 1007643) (lf 1007643)) (node (lf 3293473) (lf 127554489384998) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 140750239547452) (lf 1677860873)) (node (lf 97318121808009) (lf 105557411463192) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216705583) (lf 9371864816135868874792) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181262891) (lf 1071931485487333384) (lf 7181262891) (lf 7181262891))) (node (node (lf 96217938911371) (lf 107213658325016) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810471) (lf 918836583665713176) (lf 61026049810471) (lf 61026049810471)) (node (lf 1035941177349128326) (lf 7822284274044454305838) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 112434676543674628493180980) (lf 936825693676208140) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283283) (lf 1144021519413788718) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446778294416) (lf 918833285130780700) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912791199888) (lf 9371864829330008408128) (lf 114912791199888) (lf 114912791199888)) (node (lf 115457101795695841518534718) (lf 1044949472692011028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 6715326490739862650896) (lf 319523) (lf 319523)) (node (lf 12886393000) (lf 9371756724247253647390) (lf 12886393000) (lf 12886393000)) (node (lf 1040479) (lf 15570034748) (lf 1040479) (lf 1040479)) (node (lf 3260715) (lf 1044931881982099498) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 855777391849996330) (lf 155653)) (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 33539064487979) (lf 9371765731446508404766) (lf 33539064487979) (lf 33539064487979)) (node (lf 2097368) (lf 1071961172301471806) (lf 2097368) (lf 2097368))) (node (node (lf 756683911430455428) (lf 3473755) (lf 1071971067906097212) (lf 756683911430455428)) (node (lf 11879653513) (lf 139646432673816) (lf 11879653513) (lf 11879653513)) (node (lf 69823216607263) (lf 9371900844932887904296) (lf 69823216607263) (lf 69823216607263)) (node (lf 16846282987) (lf 7674728314962298044424) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198828687) (lf 105564055535640) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 918839882200645656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1477224662940811272) (lf 9371864819434403758126) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 139104664330421) (lf 7231979437793722482700) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 1135006073083625524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92487031319405306755432466) (lf 837769590141796380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 140204578824383) (lf 1153055654958497812) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1099005863836680234) (lf 1335435)) (node (lf 99517413499013) (lf 9371720687753653223440) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004372998078634) (lf 9298113863140357341214) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 8781280757807751200776) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3252619) (lf 1153052359644790852) (lf 11476787339)) (node (lf 102816082649227) (lf 819747494782369816) (lf 102816082649227) (lf 102816082649227)) (node (lf 105015911243935) (lf 7822239236948668891180) (lf 105015911243935) (lf 105015911243935)) (node (lf 1135035764260307116) (lf 1152999579327774732) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 44533509398543) (lf 100066497314844) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971407) (lf 783713199668314140) (lf 131403384971407) (lf 131403384971407)) (node (lf 12248998395249496195084) (lf 7527136372163099492404) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114783975) (lf 7010555459613533536270) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 954868685058244672) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 1135012667535654940) (lf 33538661834789) (lf 33538661834789)) (node (lf 680007) (lf 127557509906440) (lf 680007) (lf 680007)) (node (lf 3293443) (lf 1153018272636338212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 8781505959779352690736) (lf 10000343173)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738221977629) (lf 9297942731852075089960) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 1044925282630533128) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350157) (lf 1135001672419213336) (lf 33538393350157) (lf 33538393350157)) (node (lf 4362575921) (lf 9371864818334892130348) (lf 4362575921) (lf 4362575921)) (node (lf 131407143362735) (lf 1044925282898968588) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 114910844559503) (lf 138551552344092) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719401) (lf 918826688060915740) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 9371783759039157452854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114833147) (lf 1153011674492731412) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 774698303697911824) (lf 6241624093) (lf 6241624093)) (node (lf 134702322573461) (lf 7084306415907579953182) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108004269683425430) (lf 140747421245460) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3408153) (lf 1099005863434027044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 1071954575231516722) (lf 11208302727)) (node (lf 1333091880732491784) (lf 9371873810140984098832) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 69823350956091) (lf 7822257249148155150376) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781927) (lf 7674638242969750470664) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 819744752043212816) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349415) (lf 954862082686615576) (lf 26941189349415) (lf 26941189349415)) (node (lf 125908377247941) (lf 7527091332868290822190) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846332147) (lf 7010555458514021908492) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 927848736896958504) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783081) (lf 819750793317302300) (lf 106114751783081) (lf 106114751783081)) (node (lf 663631) (lf 9298023806540972556346) (lf 663631) (lf 663631)) (node (lf 14020088513050675216444) (lf 855765297222090772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080612369) (lf 819734300642738192) (lf 2080612369) (lf 2080612369)) (node (lf 12819292327) (lf 6641611579735509680158) (lf 12819292327) (lf 12819292327)) (node (lf 2056395) (lf 1098994318964588586) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 8781505954281794551846) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 1071950177185005610) (lf 155659)) (node (lf 55528894308389) (lf 6862945479326081286160) (lf 55528894308389) (lf 55528894308389)) (node (lf 94902964506261946789871642) (lf 9297996769550045495326) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 17181769811) (lf 942181) (lf 942181))) (node (node (lf 92368641532038) (lf 3228003) (lf 17181769788) (lf 92368641532038)) (node (lf 1400875) (lf 810734797835190296) (lf 1400875) (lf 1400875)) (node (lf 106115691405487) (lf 7527055302971760164908) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772246187) (lf 9002947931467330224136) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 113262784528408) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221931) (lf 1144019866924613656) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 9298113871936450363438) (lf 5302231115) (lf 5302231115)) (node (lf 1135041812513849524) (lf 1153025967607234572) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080579607) (lf 878307492667850806) (lf 2080579607) (lf 2080579607)) (node (lf 102816485367955) (lf 954863182198259740) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045589) (lf 9371900864724097204300) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153061708850118846) (lf 6567806592340562624548) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 801737494722134064) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 7084333429808762830864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9224227823600260169882) (lf 6715389554328785485864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 639585917903945736) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3449251) (lf 1099009166532313198) (lf 1155085)) (node (lf 8633859947400709554314) (lf 927833887449874456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551833775) (lf 7527109346167288709164) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449960527) (lf 6493920523659648335884) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288473613) (lf 105557411520540) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 864777994168942620) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432139) (lf 9371810779537410097204) (lf 14027432139) (lf 14027432139)) (node (lf 25233899636) (lf 801718803024461838) (lf 25233899636) (lf 25233899636))) (node (node (lf 10671579283) (lf 1144019866924613667) (lf 10671579283) (lf 10671579283)) (node (lf 64324987412517) (lf 1144026463994478620) (lf 64324987412517) (lf 64324987412517)) (node (lf 974871) (lf 950356287794053132) (lf 974871) (lf 974871)) (node (lf 3514795) (lf 855774093315112996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 1153029268558086192) (lf 11074117765)) (node (lf 127005338427527) (lf 7084387473004291375120) (lf 127005338427527) (lf 127005338427527)) (node (lf 33538661785629) (lf 7822230227550390878248) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876133) (lf 7010510420318724866056) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 837765192095219736) (lf 97318390292645) (lf 97318390292645)) (node (lf 141300197744817) (lf 9298113870836938735660) (lf 141300197744817) (lf 141300197744817)) (node (lf 1076488969238724782) (lf 747674507984289804) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 114910844559497) (lf 139651063988252) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941055115281) (lf 1144006672784883740) (lf 26941055115281) (lf 26941055115281)) (node (lf 113813078204559) (lf 9298023804341949300790) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114816755) (lf 765693304540315668) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080563215) (lf 837748699420622864) (lf 2080563215) (lf 2080563215)) (node (lf 134702322458773) (lf 9297915704756752678942) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 127557510135844) (lf 761931) (lf 761931)) (node (lf 3440925) (lf 792724797909237798) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 1099005864373551154) (lf 13355835527)) (node (lf 128104447402149) (lf 86863432089624) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356146207) (lf 7600923341861002149928) (lf 35738356146207) (lf 35738356146207)) (node (lf 128108541542568) (lf 1153018270757289992) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113809185431691) (lf 918841536031588368) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994343) (lf 864791188308672536) (lf 34637904994343) (lf 34637904994343)) (node (lf 1026932878448541828) (lf 9371765740242601426990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007157) (lf 8781442889593360089100) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 927837185984806940) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436448785) (lf 9298086856935755857978) (lf 5436448785) (lf 5436448785)) (node (lf 17249050869) (lf 1071938082557100052) (lf 17249050869) (lf 17249050869))) (node (node (lf 4362330129) (lf 927820693310242832) (lf 4362330129) (lf 4362330129)) (node (lf 12953510069) (lf 6715425577628246376478) (lf 12953510069) (lf 12953510069)) (node (lf 6241820749) (lf 127557510234160) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 1099005863568244774) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8781505956480817807402) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9371702673355143708688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178115550791936065562) (lf 7822284265248361283614) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 942187) (lf 5239505895649074839560) (lf 942187) (lf 942187))) (node (node (lf 1812045835) (lf 3375473) (lf 1044949475510583358) (lf 1812045835)) (node (lf 90068884478223274941366282) (lf 918821190502694936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691372703) (lf 9371729710346070769708) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980418765) (lf 140753058725896) (lf 16980418765) (lf 16980418765))) (node (node (lf 9346855575561) (lf 139651063988248) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155279) (lf 954876376337989656) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772278987) (lf 7600878312461798129716) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 133602945163411) (lf 918836583665713180) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544308438262509879316) (lf 9372081009808703979598) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249067201) (lf 1044928583044513828) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 882802288551755824) (lf 2483101701)) (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 7822194198753371848744) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 666607515668217864) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 783720896249823256) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588751548590) (lf 7527136367765052981292) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8523735119) (lf 9002677717688710758412) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957257) (lf 112161125400604) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651726) (lf 1134993975837704220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 9298086853637220974644) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080308) (lf 1044949472289357838) (lf 3080308) (lf 3080308))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 64325524299797) (lf 1135023662652096540) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023641) (lf 127557509939212) (lf 2023641) (lf 2023641)) (node (lf 3293453) (lf 1071946878650122276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 1071984266475061296) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 9371783738148436525072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 95507501207548606221221916) (lf 7084369471799921393704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 765686707470549000) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 107212047581200) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234469) (lf 954858784151683096) (lf 11611234469) (lf 11611234469)) (node (lf 1614019) (lf 6862999539014284247086) (lf 1614019) (lf 1614019)) (node (lf 24696963152) (lf 7010528436916257636364) (lf 24696963152) (lf 24696963152))) (node (node (lf 936845489248256140) (lf 918841536971112478) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416572945) (lf 837764092583575580) (lf 35737416572945) (lf 35737416572945)) (node (lf 936862535504150670) (lf 9371864823832450269238) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846250171) (lf 792714902304587796) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014032031895) (lf 954842291477086224) (lf 105014032031895) (lf 105014032031895)) (node (lf 11437260579116744491030) (lf 6715389548831227346974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007699) (lf 950357389318963242) (lf 1007699) (lf 1007699)) (node (lf 3359007) (lf 855775192826740774) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3539285) (lf 127556100014140) (lf 1122313)) (node (lf 15637749927) (lf 98959536390168) (lf 15637749927) (lf 15637749927)) (node (lf 34638576148511) (lf 7600977385056530694184) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638233256) (lf 882780298319200264) (lf 15638233256) (lf 15638233256))) (node (node (lf 96217938927759) (lf 10938974232) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 1135007169977434136) (lf 61026184060943) (lf 61026184060943)) (node (lf 647239) (lf 9297996778346138517550) (lf 647239) (lf 647239)) (node (lf 8389566517) (lf 1044932979480477708) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980732527781374738436) (lf 918841538044854318) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 797232803100295312) (lf 819754091852234780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858316945) (lf 7600977398250670227520) (lf 114912858316945) (lf 114912858316945)) (node (lf 14093884496544902398014) (lf 1153025968144105492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4362280977) (lf 6198817656675055681552) (lf 4362280977) (lf 4362280977)) (node (lf 105565331554472) (lf 7600869293167915466782) (lf 105565331554472) (lf 105565331554472)) (node (lf 6241755165) (lf 116011630624828) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 7010555475006696325162) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1044949474168406058) (lf 1204359)) (node (lf 95119098552453) (lf 6862963493724590800912) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 7822338308443889827870) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990885) (lf 7010393326728413020168) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3482023) (lf 1044949475913236548) (lf 10403029131)) (node (lf 129204361732267) (lf 1144001175226662936) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200686117023) (lf 9371756731943835041836) (lf 140200686117023) (lf 140200686117023)) (node (lf 138554170441932) (lf 6493893502061884063756) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 1140973577) (lf 94568939094044) (lf 1140973577) (lf 1140973577)) (node (lf 96218744414351) (lf 1144030862041055256) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 7084387492795500675124) (lf 42336231399437) (lf 42336231399437)) (node (lf 974903) (lf 1153055654421626892) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 1144021520219095098) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8929043885775664726162) (lf 1144016568389681180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 972894631594852500) (lf 936823494854443016) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1098975073886765104) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7822230214356251344912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064438813) (lf 6715398561528040243240) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 6272631650169745866760) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 864785690750451736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 140203773485263) (lf 6567779557548658819084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015053) (lf 116559171977244) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189365801) (lf 810740295393411100) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 8389615723) (lf 6567779561946705330196) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 33537051025421) (lf 33537051025421)) (node (lf 12148170901) (lf 6420223629252828135454) (lf 12148170901) (lf 12148170901)) (node (lf 1728663) (lf 950352989795991572) (lf 1728663) (lf 1728663)) (node (lf 3227925) (lf 1044942876695887908) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 1153055656837546032) (lf 2617368583)) (node (lf 22542605918217) (lf 9298023783451228373008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 9002776794681489833992) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 756694357259911184) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686285) (lf 837768490630152216) (lf 11879686285) (lf 11879686285)) (node (lf 5704884293) (lf 9297969756748374245422) (lf 5704884293) (lf 5704884293)) (node (lf 24696717360) (lf 8781415867995595816972) (lf 24696717360) (lf 24696717360))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 91880723694654925561987088) (lf 954857684640038940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 9372080996614564446262) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756252) (lf 9002803822876323872788) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 104464276209806) (lf 756683904920027152) (lf 104464276209806) (lf 104464276209806)) (node (lf 11437512784544503480342) (lf 7600833264370896437278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 950373881993625642) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 1071947978161750054) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751602697) (lf 3473751) (lf 936856480001851452) (lf 2751602697)) (node (lf 128104984289445) (lf 112155286536216) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705567) (lf 7822347321140702724136) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958123) (lf 1098953083654209544) (lf 1958123) (lf 1958123))) (node (node (lf 113810124955787) (lf 107214061027352) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585067) (lf 927843783054671896) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436399685) (lf 9298023799943902789678) (lf 5436399685) (lf 5436399685)) (node (lf 139104664576213) (lf 127552744554508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 837768497676632116) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 927840484519739420) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 7822347334334842257472) (lf 696403) (lf 696403)) (node (lf 141304358985967) (lf 1071984264596013076) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 352291) (lf 6862900443329807499280) (lf 352291) (lf 352291)) (node (lf 12886376616) (lf 6863008537417445982238) (lf 12886376616) (lf 12886376616)) (node (lf 778271) (lf 130856044576828) (lf 778271) (lf 778271)) (node (lf 3309867) (lf 9002803834970951778346) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 882798990016872490) (lf 548869)) (node (lf 1466531) (lf 6346436645261274316816) (lf 1466531) (lf 1466531)) (node (lf 33539064422427) (lf 7084387480700872769566) (lf 33539064422427) (lf 33539064422427)) (node (lf 2097360) (lf 127557308145744) (lf 2097360) (lf 2097360))) (node (node (lf 79174032212100) (lf 3490139) (lf 140751447654460) (lf 79174032212100)) (node (lf 15637815465) (lf 756691601501437976) (lf 15637815465) (lf 15637815465)) (node (lf 96111964126363120197550110) (lf 9372080988917983051816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040943819) (lf 1044942874816839688) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 107215269134360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 927847081589604376) (lf 97318524510375) (lf 97318524510375)) (node (lf 180325276237832) (lf 7822347324439237607470) (lf 180325276237832) (lf 180325276237832)) (node (lf 134705544077493) (lf 1044939576550342668) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 1135014320561684532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816619602099) (lf 864791188308672540) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990867) (lf 9372081002112122585152) (lf 1990867) (lf 1990867)) (node (lf 1153061709118619886) (lf 747687702123823140) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597579) (lf 3440955) (lf 140753059004458) (lf 1597579)) (node (lf 125906229502117) (lf 6641611572038928285712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1126004372998078618) (lf 9371900839435329765406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 9002641686692668473352) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3375481) (lf 1071984268622544976) (lf 13624270987)) (node (lf 129205167055019) (lf 837761893560287256) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866543) (lf 9297978762848117375020) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553767592108) (lf 6051198665889813790732) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1140957193) (lf 107214597963804) (lf 1140957193) (lf 1140957193)) (node (lf 105015105872015) (lf 810734797835190300) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458444) (lf 7600923348458071916596) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114783927) (lf 7674638246268285353998) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612379) (lf 954870336271843392) (lf 2080612379) (lf 2080612379)) (node (lf 33538661834773) (lf 1144019866924613660) (lf 33538661834773) (lf 33538661834773)) (node (lf 974931) (lf 950340894631034892) (lf 974931) (lf 974931)) (node (lf 3318163) (lf 801730897652367396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9002866888664269963312) (lf 11074084997)) (node (lf 100616656707719) (lf 7822239221555506102288) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723839311925) (lf 9371729708147047514152) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 6272640657369000624136) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 1144008871808172056) (lf 33538124849165) (lf 33538124849165)) (node (lf 1441187619047702576) (lf 7822347323339725979692) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 140203773255855) (lf 8781388846397831544844) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316510998665) (lf 139646432731164) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622097) (lf 927833887449874460) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858300615) (lf 7527136373262611120182) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980599027) (lf 747678906030800916) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 783705503086870544) (lf 33537050976269) (lf 33537050976269)) (node (lf 12148056213) (lf 7527028273677414498334) (lf 12148056213) (lf 12148056213)) (node (lf 1777877) (lf 950352990869733412) (lf 1777877) (lf 1777877)) (node (lf 3424537) (lf 140753058955300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1098976173398392882) (lf 13355786375)) (node (lf 97318121824421) (lf 9298113855443775946768) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211759) (lf 9297996775047603634216) (lf 35738356211759) (lf 35738356211759)) (node (lf 15503777959) (lf 1044931879700398088) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 837759150552727568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 1135006070465789976) (lf 34637904994347) (lf 34637904994347)) (node (lf 117111747289221) (lf 7600878309163263246382) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443662515) (lf 7231916387398939181068) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 864785690750451747) (lf 12013756563) (lf 12013756563)) (node (lf 97318524493969) (lf 837765192095219740) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465169) (lf 9371810782835944980538) (lf 5436465169) (lf 5436465169)) (node (lf 1711436585662906428) (lf 882786895388966932) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 4362330141) (lf 837748699420655632) (lf 4362330141) (lf 4362330141)) (node (lf 12282290327) (lf 7084333437505344225310) (lf 12282290327) (lf 12282290327)) (node (lf 1663131) (lf 140751649718314) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 1153025969352065062) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 1098971775351881770) (lf 77978150488493595035746308)) (node (lf 55528088969221) (lf 7084306408210998558736) (lf 55528088969221) (lf 55528088969221)) (node (lf 94905178124558541550665770) (lf 9371783745845017919518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827459) (lf 17181769939) (lf 827459) (lf 827459))) (node (node (lf 92368641532036) (lf 3309923) (lf 140753461166140) (lf 92368641532036)) (node (lf 32438747504683) (lf 819741997224149016) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691405471) (lf 7600842279266732589100) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980467917) (lf 1153035862943596552) (lf 16980467917) (lf 16980467917))) (node (node (lf 7600842271574581174406) (lf 116561319460888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 954875276826345496) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214411) (lf 9371900848231422787630) (lf 13893214411) (lf 13893214411)) (node (lf 1103514964915290292) (lf 1044942875085275148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 133603213615283) (lf 1135007169977434140) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 9372081008709192351820) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678910) (lf 765702100633337892) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3277117) (lf 7674647272159237783600) (lf 1089541)) (node (lf 8412490009117514285188) (lf 7822203192758487072784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026805) (lf 6862963506918730334248) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 7674485120582419595272) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3473785) (lf 140753462165614) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 954855485616750616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551833759) (lf 7600896322462261133356) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449960495) (lf 666609714691473420) (lf 7449960495) (lf 7449960495))) (node (node (lf 5435957261) (lf 105564055535644) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 918821190502694940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980293) (lf 7822338320538517733428) (lf 13758980293) (lf 13758980293)) (node (lf 25233899636) (lf 936826793187835918) (lf 25233899636) (lf 25233899636))) (node (node (lf 10671579275) (lf 1144019866924638272) (lf 10671579275) (lf 10671579275)) (node (lf 64324987412501) (lf 954876376337989660) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422855913029654) (lf 950357387305697292) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3178765) (lf 882795691481989156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 1044949474571059248) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 7600896307069098344464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723570810925) (lf 9297969753449839362088) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 7674593206973476683784) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 864786790262095896) (lf 97318390292621) (lf 97318390292621)) (node (lf 17248559281) (lf 9371900847131911159852) (lf 17248559281) (lf 17248559281)) (node (lf 1144045712696787118) (lf 6494019602851450667020) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 792713258540826760) (lf 810737553727979550) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703017) (lf 783720896249823260) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 9371810780636921724982) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114816747) (lf 1044928581970771988) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228112399) (lf 864770297587499024) (lf 4228112399) (lf 4228112399)) (node (lf 1098977826827436180) (lf 9371702681051725103134) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 1071972720797663268) (lf 1007709) (lf 1007709)) (node (lf 3473693) (lf 7010555472807673069606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 140753059070002) (lf 11208417415)) (node (lf 11879653543) (lf 92361661317144) (lf 11879653543) (lf 11879653543)) (node (lf 69823350956079) (lf 7822284270745919422504) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108541542568) (lf 801715504489578504) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365063) (lf 1135014318145765392) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 918834384642424856) (lf 26941189316623) (lf 26941189316623)) (node (lf 1026937276495052932) (lf 7084387489496965791790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389566579) (lf 9002803818478277361676) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 954858784151683100) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 9298113878533520130106) (lf 5436448785) (lf 5436448785)) (node (lf 140754468946164) (lf 1098959680723976212) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1946361873) (lf 954842291477118992) (lf 1946361873) (lf 1946361873)) (node (lf 12282405033) (lf 6862999530218191224862) (lf 12282405033) (lf 12282405033)) (node (lf 8389369941) (lf 116010422599730) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 140753058971686) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 9002866885365735079978) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 6420241635954756255760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911276715) (lf 9298023791147809767454) (lf 105015911276715) (lf 105015911276715)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3408241) (lf 1071984267414585406) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 927828389891653656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117047) (lf 6862999537914772619308) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980418733) (lf 1153055654153191432) (lf 16980418733) (lf 16980418733))) (node (node (lf 1140973581) (lf 107212987154460) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 1135020364117164056) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197963) (lf 7822239241346715402292) (lf 13893197963) (lf 13893197963)) (node (lf 974963) (lf 1071984264059142156) (lf 974963) (lf 974963))) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 133603213598867) (lf 927843783054671900) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308434414017740820) (lf 9372081013107238862932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249050817) (lf 8781415881189735350308) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3211583) (lf 936845484885508144) (lf 4630585349)) (node (lf 30239724216359) (lf 6862999522521609830416) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504365) (lf 9297933724652820332584) (lf 33539064504365) (lf 33539064504365)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 810742494416699416) (lf 33538393350187) (lf 33538393350187)) (node (lf 9371810785588751548574) (lf 7600923344060025405484) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8523735087) (lf 1153002877862707212) (lf 8523735087) (lf 8523735087))) (node (node (lf 44533509398537) (lf 112163272884252) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 1144001175226662940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 9371873829932193398836) (lf 14027432077) (lf 14027432077)) (node (lf 2056315) (lf 140753058775054) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 1135020368882270286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64324987297813) (lf 1144030862041055260) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 1071972719187050508) (lf 1777815) (lf 1777815)) (node (lf 3326221) (lf 1098968476816998436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 1099005864239333424) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 7527136352371890192400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 95509714830349899919687724) (lf 7527091329569755938856) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449927719) (lf 7010528434717234380808) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 89619861569552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234445) (lf 1135002771930857496) (lf 11611234445) (lf 11611234445)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 24696963120) (lf 7231889365801174908940) (lf 24696963120) (lf 24696963120))) (node (node (lf 936845489248256136) (lf 927848736225869854) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477609) (lf 864785690750451740) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416656526) (lf 7822347328837284118582) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372081034555501134010) (lf 7010555462912068419604) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 105014032031887) (lf 1134986279256260624) (lf 105014032031887) (lf 105014032031887)) (node (lf 11437512784544503578662) (lf 6862963501421172195358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007691) (lf 116009885728810) (lf 1007691) (lf 1007691)) (node (lf 3473695) (lf 882796790993616934) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2751537159) (lf 3359063) (lf 1071961172301299772) (lf 2751537159)) (node (lf 128104447402121) (lf 100059182235672) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705591) (lf 7822338313941447966760) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925227) (lf 936823494652952584) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 13086457880) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743847) (lf 1144014369366392856) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503843527) (lf 7527136368864564609070) (lf 15503843527) (lf 15503843527)) (node (lf 7852433461) (lf 855760899175579660) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 954870335063883822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864788446912544912) (lf 837768490630152220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448465) (lf 7822338327135587500096) (lf 14027448465) (lf 14027448465)) (node (lf 14093884496544365527102) (lf 7674728321559367811092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297071878934036496) (lf 6346391609265000529936) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 12886393012) (lf 7822230222052832739358) (lf 12886393012) (lf 12886393012)) (node (lf 8389369885) (lf 15569936444) (lf 8389369885) (lf 8389369885)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 8781587021274110623786) (lf 1335431)) (node (lf 125905692598437) (lf 7084324422609508073488) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 9298077834343338311710) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3506545) (lf 8781587035567761784900) (lf 11476770955)) (node (lf 102815948431499) (lf 774711497837576216) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911309487) (lf 6863008545114027376684) (lf 105015911309487) (lf 105015911309487)) (node (lf 138554170441900) (lf 639588116927201292) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 26939175854089) (lf 95668450738204) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 1144052852273938456) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 7822257255745224917044) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 738668408241160206) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910025) (lf 918839888039215168) (lf 1677910025) (lf 1677910025)) (node (lf 8929061900174174208146) (lf 918839882200645660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098997070630109332) (lf 950373879711924232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 7674638258362913259556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 140749300006960) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 9297969740255699828752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860077) (lf 6862972514117985091624) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 6493992579054663139336) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124898317) (lf 918828887084204056) (lf 33538124898317) (lf 33538124898317)) (node (lf 35738356260913) (lf 7600977387255553949740) (lf 35738356260913) (lf 35738356260913)) (node (lf 140203773485231) (lf 738667308729532428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697059469) (lf 116553870237724) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622125) (lf 819747494782369820) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 7084387493895012302902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389615675) (lf 738671706776043540) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329101) (lf 79166716444688) (lf 1946329101) (lf 1946329101)) (node (lf 16443154611) (lf 6641584558137745408030) (lf 16443154611) (lf 16443154611)) (node (lf 2023623) (lf 116008409333780) (lf 2023623) (lf 2023623)) (node (lf 3277077) (lf 1044949473765752868) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 855781789896507442) (lf 2617434119)) (node (lf 26940786663433) (lf 9371810759746200797200) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244535) (lf 7084387486198430908456) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257831) (lf 1153014972222357512) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 878294295977984016) (lf 43433863553039) (lf 43433863553039)) (node (lf 11611185293) (lf 864790088797028376) (lf 11611185293) (lf 11611185293)) (node (lf 6778626117) (lf 9371756733043346669614) (lf 6778626117) (lf 6778626117)) (node (lf 1990771) (lf 9002776796880513089548) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 837761900606865448) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 1135001672419213340) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465229) (lf 7527136375461634375738) (lf 5436465229) (lf 5436465229)) (node (lf 1711436586065756220) (lf 801722101559345172) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 104464276177038) (lf 774698303697944592) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292339) (lf 7822194193255813709854) (lf 12819292339) (lf 12819292339)) (node (lf 1728715) (lf 127554758008874) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 1098969576328626214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 127556502716476) (lf 2751668233)) (node (lf 11342749833) (lf 113254932381720) (lf 11342749833) (lf 11342749833)) (node (lf 34638307647519) (lf 9298086847040151207976) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056427) (lf 140746615652360) (lf 2056427) (lf 2056427))) (node (node (lf 113811198697611) (lf 98966985670680) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049810447) (lf 954865381221548056) (lf 61026049810447) (lf 61026049810447)) (node (lf 4765294601) (lf 9371810776238875213870) (lf 4765294601) (lf 4765294601)) (node (lf 139104664576181) (lf 1071933684510588940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966046916740) (lf 864790095440904244) (lf 98966046916740) (lf 98966046916740)) (node (lf 32439284441139) (lf 954862082686615580) (lf 32439284441139) (lf 32439284441139)) (node (lf 942163) (lf 9298086860234290741312) (lf 942163) (lf 942163)) (node (lf 141304358985919) (lf 1099005862360285204) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 7084369466302363254814) (lf 1531963) (lf 1531963)) (node (lf 17248755921) (lf 134154579509308) (lf 17248755921) (lf 17248755921)) (node (lf 3391789) (lf 1153018273038991402) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p37446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c0e387590d3e0b5c71041658fea3994103816302ca19dc1cd861d0c4a19ac744467786aa390c33b9157858239da33bc3ff06aa390c71b803d03f20a4c72c84171d0239dc72684bf04221f84452882d038211520b2c3551c86058c71b803d002a008c3fa87e91c9e39940fc860b0c2208ec11e800900ba38bc0b283ff0cee396420b8e811cee393416084bf042e1f7c3f088b7114a201c416835d08aa044c0e38e2105ae033a33bc1f9056a0a420b2c60b0cee0d5472181631c6e00f40b281670046399410381f90736187431286e71d1a0edc10b87e1114a1ec4416866b051630ec624845b1cb219e4745832d1d0211d40ed8bbe88b70d54721803d06420abc16b8e810566388473b81c7097e116c05f8759227945561aa8e4303f20f441f08e4f04b608ea8a9c6731d114546320866ca29f0964336514d84ea452e321866ca29301c412a51478746080c1aa8e431cee39341d283b31ce23a341f086e72171450633e869ea26706d40d9802ca24b07f43f487f5047a002414a5121825a388288ec8c9114d395e3fc87a91cad445633c8e8a8f371e6c0075109863a01ac156862304ad441e0d9842686ab44941aa48058fd222d4402835c905f193434f482b897a0fda3d9c1fb05c608ec11e83d300ba3a041908e2e8f47048c71747a18b16163c742879d89aa13c629c84f08dbf134c31d858f09c5116629785ea86ab441c732820106aa0acc326822f009a38841628e7686ab193473b83551d1a442400a802f009a388402a8e8500a238dc22c8759038e44848838e6504021e7436f86e10f4639c474083bb073e12fc11683ff05aa115472c911510551e7688480511c6e0d5474680551d0a163c73b804d1c42071c017801322421e8411283bb1ce207fc0ae81790f761e744068385080a44cc72c47a19cee0d547469109002a00bc0268e2100aa3a140288e3708b21d642c781c72242441c7328201045a0b5472c911503fa20ac3d98e810f4239c40ae840502f20e143dd87bd916a20323d9c4bf080611523d0ce8f09960f7c1fa44598b1e18ec0e39121220e399410087a108b6116425f83ff1d021e8c451815d1ce20eec1ef83988f47080436f86e11ce20eec1ef839c8f43163c416882f0f421e8c3de87b302f200348a048a38df605e43d3c7a7114544268848e371cee0d54746912104021934117823105aa0eec72c91151ce207f420286e102ba0e1488e8811114a1fe2884c201078e442261ac5a3186945161938e2ea287197c3365141825a02da89fc06d0b8920ae04b81fd105620bc3ce87a30fea1ecc14a80bf0cee44f628d869ca27701c42e2513989a6138c37d88491126228289bc06b04a544d612782510036188c158435586aa0b54898c651040244c2899c20107fe1a0c15743558ca208041aa9131879208b21aace590ca2080473b835507fe101473883c322160054118435587920d5288ace59220e399433a82e9226201ac717435585be388473b8e5903fa194489091071cca0804118801100a238dc898911506aa12f425f8c4918763a0424f83f4a26339648838e6504020b8c33a82eb04a6198c745435585be388473b80511c6e071c017809703fa44848838e65223a44543fa83550f3a1ebc05b512f880a39da896c8b50fd144861d191250402193411880511cee38dc1da83a71d1a39c43739120a213442411848918cb219b23d4c7a10fd9198630b87a91121154626b806d0aa2198427d512b8d3a44a633f86810bd54476883911d1cc9449e3f488b5100944961408e88a2471b9c38551218e16447e3b68e8ea23b447416f8e20a23b025c15c8290a20f0b6c883511b8fd6446645b87f6a22f1e8c4095115838e025c15f845505224444415511389aa015432984ec8f83135402a865309dd1e9e3d387c0a22322d43fa510f8fd622dc407510d91121ed2885c6e7073d441e13c820122063a148838013005e01340288e211c6e442411683a307760f247388e8d1cee07fc0ae86e10b1e071c0bc87bb0f3a20341c283ff080a100472c8e8106120aa2884c6471d11441e13c910584021934117510384020154329822ea203013406750ff914a1f8287ec68d01560aba7a0c0a50d120ab2353c5c70c051a8e351861b0d4d395e0fe805d05f208f23eac8c90fa9043e32c866a821b043400d810e9c9b390c73b83b11c6d39267248f41076a3eca724c3b3076e3daa723ce491c8e394c1768e569c9343f472682e71c9143f617b82e51cc543ee05585ea90a7029434182b08f5b22ac45688408f5722bc45887ab0f5a214c3e585070b56068a87cc8af21ef227442946759c9e39941728e588ce719d430c8672a1eb160c2e385c4a1e7096c72250f18ae6143c2aa50ef813e0b3c06750ed863e43ae34486cca1d31d543a98636a1cf433c0f090e5835e00b2871c4d50b32193c27846858d0e1a142f550e1917a21b286fc86f115a1f3286ec50d0a45436e28b855aa1b31eb443450d78e96435614d8428a1a71d443c550d18e4e1d443c7832508511b4634482b08d9f1b4431186ce884b06a421c8410884710942f48422a19f064c0d681e0a19b0cac12b50cb8c8619aa864c68f0d2a18da863c6910d2e18da862c1b103b5430e1bf83d8a18305c40d150bf8afa17242ca50bd813a02842f550bb83fa0bf42018292a173058c1ce50b783f2085285ac04b01a1) (ReplayFast.packedGroup 6 0xc6472c8e4f1c5e102c1e9805d013208fc88d8298842b001c74082e300be39c41aa8e4303f2184410a8e4f07a609c4745830d06323964717840b00ba08fc3f588b70fee0a461488e7684e3017c73880071d02083c17183551c8607e410a8e4f0c22017c73880071d020f4c33c8e59061638bc02e823f0fd622dc407861522ee0e0a10ac3070626445472c40d7800e3a0402f8e7101ae195413883d3042909c632a80071d020b8c02f8e7106aa390c0fc82711d160c3418983191cb2393c717840b00ba026474482990c861fe445287ed229e08e2138c6550cae08567278e8904e2452a107c4011ced056e09e80ce81af101c0038e8105c6017c73883551c8607e473b8401074a035c15d82c71cb2388418583071c5e393c02e83d3047e1fa43f688b5114a1f7441c82b3042e448485d825906f5035e02f8e7106aa390c1d280071d02100417181f904321f7445a87e90fea0a4c8b78e591c9e0c2c1e984891c5d002611f80090531001e1aa8e4301ae396400382bb1ced035e10a83551c860c2418d8e6504b6393a003c21506aa390c0fc8007114a1fe406b8e6504b6393c194832722cd001e10a825905c6017c73883551c8607e43f087ed111a056c107830f062a0c5c7278e2f1d16017433c8657047e13241e880071d1a0fd41d184070431001e0fc83ad0dc2001c10c420f82b620443f0821506aa390c732825b1c9e017c73883551c8607e414a8e8d075a1b8410c8005041d0a561aa8e4303f2101c8a3821882b720443cf821500be39c41aa8e4303f21834106815b1c6e0574107d12f0709056e1aa8e430c7a3a3431f8e85042a083c307860b05c607e4029859921c6146c29c8e21012e0a543fe88890f6a02ec3d98e65061e0c547278e2f00ba003c1e5815b030d1ece10a83551c86096c08c91451c9d085602f8e7106aa390c0fc87b31c9e0c3c18d8329064e399472c8e8b1c5e0ad48b287f9114a1f848bc400183f21f843f68215000208e2204c4d50c9e10223d9ce770f66396402f8e7106aa390c1d282bb0f6639641aa8e43007a367c3ee8e2f116a0cb44508e8a800f001c30b47b380be39c41aa8e4306120c8c7328e8b0cae1ecc3f488b50fba455c02f8e7106aa390c8bcc03d22ef0e9473b403d86aa390c0fc8211042600bc020803d007218f47428e371c423a3429c90e2a2eb012c0164c358d0630d28b9c0a90bd545c618486830555035e18b911506aa390c0fc82e3062a0a5404c8e2e81a7034c00980d6a17712f485d516f85c60c1c1488e58a2db19048b5c65f04e219b28aac20722a945a6327870a914319e445051679d1638bc8b2c67905fe026414a51638622197c13891369b3f017417c81f922c608f430486110426367c892516383f21fa43f588b5116e1f743fb82130c1644928b0caa922bf078c5e2515d80d217128adc1e514f5456632c86caa2ab058c1e2910aa24b026417c829491430bec32b912485df0294450429186aa390c15d81f905de0a447458099063238ba8a9c611047d448609e8e2f098242ee0e784869c9b012c6d0d0bd01a9367e88887dc9b3b081c1df86e70739228618582ac906b1904448482da25a1f723d0c6410d4219ee311866c8cef187431586a08ceb0354309c5310bd513c60b1804b02fd122602e823e80bf017c8a9445b89920de202fc05f050e3a2205fc097017d017e10383551c86399402f825904b6393c74483e10cbe095400e848908b60e82244ce6506aa390c02f825b1c9e09641f082071d12197c12a806b1c5e008400e825105c60ffc22d839d07460ef41df8e371d1a00f431e84891cb20a9c3208636891307e415a809905221fe445287e10431116e30e867080bf017c74484178c8209d48a142ef8cf242ea02fce65040e393c02f82e305de19d417882ed1c5e3a2c74080a50d12105c158405f9cca017c45a87dd1cee0d5472182c102ca3a341aa8e4303f219242038211042a393431f8e8509aa014c204c59909dd101e32483551c8600bc020803d00723a1471b8e2109aa1664278416583f218f41d9821280bf393c732837d040e0d5472181f90fd21fd4244816507460ef41df8e371cee3a34160867708b639648ac84090806101c740805f0eb23a3c3098e8b0cae19e48924613899616363c1879880bf0d5472181f9007a08443f18893114218f46d08d9d0c260a5430886150cf608ec11e86fb00be1c742c683d90bba206c45e88828c270d54721863d03f2002404b823d1c42184c37d8e890b1e1904742804f0f41116e34183551c8607e47328e77058200f410887e1114a20b43d88c351c42071c41a8e2f014a0ac41928e8b0cae08f40048e890c82116a61ac09f05ae0aba41ac093023202da33bc3551c8607e473282c11c6e00f410887e1114a20b47468e4f1b3e0ffc8ac8e590d06105c33b8e810c96190425f8e85051611542c781c71c420b5c61a4489906a1fd43f4820706aa390c0fc83d122aa0f7c11c86550c22195c740800900ba3a2c7179121052a39643448325014a0ac41ff8e77097e12243b886caa2430d548ab8e4282cb393c732820706aa390c0b28399073a187431586e71d1a455c1aa8e430c7a0ffc0fc91591cb2105c7408e77097e0ecc10987df0fc222dc4528807105a0d7422b87590d3e0b5c89051598fea1fa414982910c22002411e467787fe105c74084bf08aa)) (q (ReplayFast.packedGroup 6 0x271455c871d103243140ee85b70316036407a80f7223e180c55a8ac1158e15742378e470d761dea40cc40715721c740d8845d095212945638ab50bf61ccc45388c91032231c723877903161aec0ec80f71581466e2fd871923351f6610287d892d31d2c0478abd233a25a2723c481232925a64b481b1011e07bc8cf8407218a077450f85b7032e03d4301824f191605140a1807f1c8d467e4b481b103de43140ee8a1f0b7a03d407485eb0d1a0ab28cecabd08ba12a425084a5197a32846458719031e08dc1ee91151031466e35b86db0ef246663e58894a32f15f40b986f70be216527a0c6db1137227444d48698e4e3d04409481d890208dc1a18fce8ef717ec410881d111622b443488cd0a86175c3bd5195846e0f728c9c8cf100722744015191820a32da8c3c72f21a3461c45d483f8caa20fa7a0c751094606c48c6842921a23d0259cc5f70afa05bc59c4c2f8afa05bc617518f82fa05ec016518d8332462e0d881e0a313143c2f551858bde4612003c0070e5d08e624587950471461e45e88a88fa31f4444588c2a30b1c648c1c57d16731bcc59c51818e7e1bd4871c43b0ec13a16871872c98731c9c619c793229930c62be8c2f8de616522cfc5830e0a167a615c0f102ad2eee2518238901303644044b398b2a2a7e43688bd11521cb2503d0e11151023e59c8bbb1672023c0cc8e85185e2a7c0f881ef1862281c24a81df01ea03dc6158c3323021e5461c86730d9e11ec35a9096a303181c0a284d087eb1c641fa517f87b245f6208881b104b22f4412517b8e721e8a8bcc8c9103145de35f9152a2df1cbc88ed11d1031459e3e588a6a2af13d443bc8c910ee16ba8a9c7210e4a18da422c8471089453e4678867913a219a8a6c7450f11452e382876ea24f0df40c783d8811f2ce40478bbba24e2eea8a4c6f50e5d430e38e90c2a24f078c54f4c2d8bee15f4379876103821652047cb39185a023c2db85b5224e30c485d8c2f225e30e43ca8e2ea25f1c7461bc5fb0e8211dc88d8774811f2ce4616912f011e30e43ca8604811f023c50381ef153d023e8a28c370bee1ce42fd871d011e30bc23b84410eea451e46388c911721d8a047d145186e1ce42fd871d0362123c0ee80d901ea03dc6158c3309021aec0478774a28b1e5c302442586fe1092897cb391862449e0f88a9ea24312a4862511f8f22181288dc8c7222b23244538732811f233c44e88670c06157404747ed8bf612143f6510f89ba1482871c5a90a0d42ee24790c49d1715e43014e8589424312740c5e90edd39661ec8e4f915a20723e3c8ad0f8d38de3a5876e864f0c9c4634e2f893a38863c485e903b5367e3a7874d0c6d228601180d4911b161c3a686ea90730bfc81d48138ea212a43c748118b06167a407c5750a1e14ea406c6410d3d2026056814e8b37160c2cd48078cfa0852047c4f50a8902360468011011d1ff635f86c30c6d1fde1c384228feb1cfc21a87608fdf0e1c21347ed8d6e1dda3f4c4950fc706640ed47e1835e03a40ec47d98d060ab23e5c8c9118d1ed622582948f6717ec38f846b0ee91e8e2fd871f09061dd2333c24b07d5195645e88ba8c2b22fc24485948c2321bc3b088ad117d183e1bf83b88c1b1424304c86d0b3322f44274489915a21ba203c4a1033243121fac5fb0e720a543ba88bb117a232a1e9c86d117a1f121c1c6590f0d0e0644587d8864f232441e42958e721d82148c6670cca171211dc6890d9508e63a8820f8e4e1e22004c2030cce4522000c0091cca0d5472191570001083602580d480030004744400b87961c2a003c8b1000b222c3e5400180be39c41068e8d0dc20d54721863d000e002c72782750cbe080c000820f0012399411c82750cbe017c73883551c8607e41e883830476204c742889300820012106c00700160834727423984aa01ac3d1420d8cbe453201ec04b217a033a003c05f1ce20d548bb8e428003002473280071d02130c000400b801239941aa8e4304b6017c73880071d020f4c10782e303f200f43ee88b50fd2203411c800b070100163f182188003083c0048e65000e3a04171805f1ce20d5472181f9000a38bc0008e4f06560c747458e590cf20a4c3fb88b7100e0a42000c3d304b60d7440488a5041a0002002c0091cca001c74082e300be39c41aa8e4303f2001472783d304b601741ae91270471001614a88a5228e001214ac0091cca0b8c404829186ba096474482718cbe4542002c20f00be39c41aa8e4303f21f844088e890cbe001401e825922950016746863d0dc2086400283848477191433742158c821a82107c00701af3a0402f820f1ce100260038e8100be39c410780091c9e45b47444009842a396402f8e7101ae3a3437083551c860eb40038e8105c607e41e983831026224c3f787fb047638bc18c8e8b0cf2195c004423b813201748a98298842b017c73880d71d1a1b841aa8e43075a001c74082e303f20c2c183830d1c5e393c74583d300ba195c1c1910f047d035e10a80d70c7208ec1688683223e1a7a11dc21501ae001c74082e300be39c41aa8e431cb2102c1388e2f0622393c11d83d30ff22294106423b800e3a0402f8e7108160b8c148420d8c1a18240fc87ed102208ec106838284e3001c1388e8901b245b419c4271842a035c30480071d020b8c02f8e7106aa390c0fc830d0626) (q (ReplayFast.packedGroup 6 0x13d455e81130f8a09644b58967197617cc1ae92171972171c3028799241e202c5eccbd903c62d5a405c6b9191603d435486b9191612c40ef871783ba170c2f4878e86bb17cc28684f50342141c426884f239643dc4b48859113222bc29f85210dba1ccc35c86b30d5a137c38b880b06b9485e26e91af0a42485642e8870a42715148a78776a3cb17b426e91e5235d48462e3911ea41f14fc36a90d9a1b2227a404c5411012149a64cc16b16ae05bc0b68cb90b3e32622ccc5030b321482906c1930059482e38c92098e721dd2903c1df03b206c425a520589fe46ba8ffc64f09d947ee55e91fb240a47fc65d86070f2232f438c87ab0e65481655e86a7197205bc5ab5203940e16428fdcabd0d4e32e42be91fb033e47fc65d86030c0e16cc3c88cbd0bf61c6439988a711521f2c43b90e109fe13d48d78cb70b9e17b43b98cb50d5248062878552a3ff1a9c65c86f30bde21b42ca47138d721512386c7130c3a1c328fec50d0a8147ee0d08abc82d3064c0b451f98cc6095a8fbc6850d991e963a2878a8c2f1e9430b459f8b8e167a8b8c7410ee9459607c8558a1e71e448794bbb8f222eea8adc5f70e7e11043b051398d5244d61208336a19b027c06a47bba19a1cb23cdc79b0f75449634482ae90171984405510980aa194c11950f38e4e4532866c5a90a05391e3a287869193143429f48bd80a613b245bc6b709021de245ac52d0bd522b635a853e8fdb1ce43f647c58f8a2d5a455c04500921672452c0670b8906560ca802c913b148429f896910ad224e31d9138911f0d5c82c488b8e3e391a444c1e922b51ed62fb87b4910f081489a4885840a4422441c20522e1211e0fd91248b2f097c8794385840643320ffc1ff070908f60fd823c847f07ec11f429783fa0a5a149c1fd05250a660fe829889c7134c27142138afa165a0fcc1f9042508660fc82188a8317e42a045958afa16522c8c57d0b211dd62fd877483a317f40e847778bf61dda3b9c5fb0ee515162fc85448a7f17e429f45438bf2150a10bc1f9042d08460fc82109053211c41448819116220243cc88b10f121564458854801f229400747df916e1f7a42ec89d10b91fce44e87f290f722b443d487f915a22aa43ec8bd10f9216645e8858902b22f440a47ff917a1ffa425c8c910fd208e464882290032324400483b9076212a3edc8890fb51efe44987be8f3722d43cd4617911e185a2eec8850bb9220644385dc90ff22042ee487d910617722d7c87d0b5d21ee43d85ae90f321fc2d7479f90f216ba007c79f001d1de62fd87788dbf00fc36f513783fa4592177c20505dd442e101913690a7081442950ed840e442a721c66321d91b4610286d0846708041194231840208c2274c4d509d113be26a84ee8dd7161c37541698b1205a2116c201045908be100822e8457080411542558406095212bc20304ad0aa610282a884a7080c129425184060942127c203049d168e2c185a28b3b160c2ce45a18b06168228cc4d90a3113ae26a84ea89db135427644fb89ae13ea158c20505610aae10282aa855f081415742ad840a0ab21aac3551c8539c602f8e70873f081c1cf43a1840e0e821cec20707390e6610383988737081c1cd50b9840e42e28c6c4a1231930e624b8c38911b1c844464c35840a30d28b1c20322c543f610290fca3eb03e487851f381ea47c60d884a503b947be8b3872ea22b190c38486250cd921ce0c783dc87071c941c1486f8e8a46ea30ac6f90c29216e36d8851a22a21422c9c57d0bee13748f7859310e621bc44588ad1186216c3b181c30a5547be2fb81c1037e1d8c29591ed9186217e445885e8c2b15f42fb84510c2947ae8d088c2a3d313d486e85050b33166442c51e78d521b5230ac76102e618528f2c6090a05287e3798c2f10db281c39a47c5811e1dec65d8abd00fe1f1465c81ef0d4e287c2bc86a28f8b05bc6178b3910da16b445e87c50345478e07480ef005930be2fb8c2ea3c30d648efc673207147764548734a3b71c7439751b58e321ce4650c5f708a21bd4616d1870ec1231e38c87390de61cbc45488bb917a21b445d8c2c8ef73284047877b118e0d5c2da87450f221e243c38673236a41628e2c7ad098d231e88f877b99421dec04791c5086607c44638ac6a3b307c456351d7864e131a8eac4ab03bd231e3a0846523a2231c464883d23a70d5c26351d18bf61c643ba51cf8e921d1c31b51cd8e321cca8e5c8ad10a147268dc85028fa7211c3e951c783e607c44e251c583e22aea8e1c7190e8211948d6c733114e23242fd88c70ee946463a085fb08ee1c7c3ba4cab8e8211dc2124ca18ef632ac6508cbd0e8a1e448d68bd923760fea650c5fb0e821c6439988a71192231c3ba847708fa32845ec8199232147060f78a1ea37f1c7439951bd89ba14228ddc4af041d46e64b4884ca3231d042fd87750ee6117423d86b503be464464551b7819200b28d7c57d0b251dee3bd81e7235d46d618b8372a36719f48a951b189ba428a8d7c77b235b078c55e51ab89ea141a8d4c6dd234f22ac88ac8ad1131218688a8860a34b137428147a5801e22243d247c9a1ee1f223bdc77b23462f627a0c7330d6a3d0445751a383e22a228d0c88b10e525a646488608ef725a43bd808ea33f0114042519d8cb21b223f7c74b0fdd206602180ce8ef706c40f981f1080e) (ReplayFast.packedGroup 6 0x63c38e857d114e22a445890e1000a46bc0d1930f0bf64a92987ca4109ba15e469851e782de17c43a2876f0dda49125f6c5f115b605bc8f38d1b1c5e078c5f651e78afa17ec38c8733114e22a43d590e1033e4a948d74d398be238dc376864925de1c3c3198631236634e456d8d1b02de4b3269cc5f10e3a4914699c1c12119345e38e85f102de49122e4c3f30b9221fc1f891bf1a2d172646683f30b92347c5728b7f07e2345c3e38d331a72479c69d930b89221d443c485b50c09479e38e930b22f6123c5fb4d33a28a16dc85d93108b930fcc1f88d170b9622fc2e445cb8e3a1f122e4c3f315ca2dfc1f88d170f8e2264466818f0e3a46448df8d3b114e172498784411a7245143a286070b6a15748f387868b9317242e585f50c0e21dc697857309ea34ca987d30f1a5e07bc51e93138af2181a988c1e317ed4c3e2b588cd10ca464469d81ef147a4c3469c91450e8a181c2da85770f0e34cc3549256a61b1cfc3b147c7a58e0fcc1f887950f8e345c69d92cf261a30dc68f530d87e61e5496387970f8e34ec69c83f11a2e4b3c265911b26171ce48bd877524662fdc2408d330362336c981c10503b91f1e3cb879507e60fc43e38b7515b6346468d93018e322ce23e3c7970f2a132c1f983f10e3a4c043e393030bde4c2637987390e5e4c1e45493058caa1d72981c3f30e3a4c046908ae7170205bc0f181ef17f228fc0d881dd01ea03dc66e86cf1a6a3dce24086b91ee51f1e38e93012322233443f872f0de61f1c5c0530195d234f459c8b82a5ff064497b52fd8a3217aa97dc37f08ea10ec82f52f981ca4a8695081d0a4eb17b426e9274a5ef11d486148819102230a97ac6f704254bce38e92bca5e30aa41578325102f1d3c3c743b9902e0ee2959d0ff0f61357638e87191ab93e2e2db86049d771bd49594eb99d723e2c75d8ff3058e3b3a7c5c2b505860b047694ebb85760af47714eb99d723e6c75d82bf1f153ae69788eb9058a3e3a978c2b9056e3afa0cec15f03394bbe320866b25db189438752eba07a3bbc15f8ffca5d3014485fc651046513fe35b909a84272a7c003c57d217e084c27f8007034513fe27f8877114e1cc232dc65d0cb61712973c6c906654b962b5860c940f17b45038594a5c70aec1608ffea5c3193416f8232a5bf1c6438e8a4aa5bb1bdc2f69244a5b72b9c962d2c517f14b6626e91aea5af47ac14a52d58dee28fa969c6f525a31ce48f78774a59f1c6438e8d5aa59b1c6492252cba48a460c37b8ae6a5931c6438e8af6a58f0fcc0c152c583d228fa939c4dd24e54b0e16b87d8a583123486a52bf854218da958d2b11a714af637985ef2489205e8d08816a57711dc861460f8876183a95cc6f70dea2c6a830cf5f0b1e418295bd1db22ce464295ac7cb23214ace8c3918091a31c7c46852b1963635646cb8d6f255f063c72cc71d232211dc1bf88d19cb2233243cc71d16711f1e2f8857d1a322b9c69e818f0e3a46440b785fb0313232c46688d110f243843e391af09fe068a0c1c189002a060a956c6f30e5d44e606c9138a3671d1424891b31c6d4aae35b8778a5530d2c35b86daa54f02940164885814a221230ac7390c294a9627f8876a5471a2418f82ac905f1a0c41752a18fae151294fc74108f61dd294ec87f23b54a6e04f82aca53313642f552978b66154a94ac5c303c14a4e23d922aa5230d6403c82628fdf06c43f751b38c9230cc8d9878aa51f126c3c450e38e7e438a946c38725171d44213528986561b32943c2a708514a160088254a5071b0435e8636a503192c276527f835e03f40ec527d81b20762926c6b50e721f2c926877701b211740ef527b89f6171293cc1731ee149de37b8a9f232d49d62c892150a5549ce2f690dd242a1642938c85f11a149be54f8590a4db1cfc425526b8e1a49a637c926782e649962288f6ea4c721e445852618c4a1c2a92fc64f09d120a6208882911891b96372870aa4bb026c067525b8ea21e3a92cc5d70a4d1eee43f91cb0f7548ee91d8520a1d70c94875525789ea232292ac64b09dd494e0f0810181f60404016438580d60e12928c3930dd5493e38f920892cf472c43f8966a49b1f2c4b487390d6a1dcc2d48544a4971aa43c752498cfa1a828e0c4db0dda166a437c79110dd2d5e2df855a957b12bc0ed435d96ae2af41ae91c0a48f219c46787788c1b13742f6860d235d491654f8594a487013c27652418bf6063c38f887911a21dca91fc53f229e1dca91ec5272477175c3ae52398bde05c437c8594a46f012404352358e4e12bc3c752338e72489638c9224a46312a4916522f803a05fa916c7510f111f5e43387d6a4571adc3bb52298e721dca913c5ad0e5d489635a8772a447013c27752218096033a1c5c72307161baa90fc53f243b175c3b9521b854a10a290cc5af21ee141a90bc5c70c0147ee46590cb8caa456a742c739197b1c643b94cbb8f46459c8ed4cb9804605fa65bc0430a7532d68658c998c4a1c22304c6090b21153e342854f0a31322e289853a97b313d42a0496b809213aa4b3c6f31d092186324869e86bb0d74430856b196906560cd819490c30d7455e8e8b0b66159465b90f101ee2f621aecabd23f615e42bb8cb5196e13d4286835d1932479465c85c7223e32f4405c7190d6a218429f47c590fe1cca1aed1fb0af232d42bb8cb70a1a)))) (q (q (ReplayFast.packedGroup 6 0x42ec0d8819726824cfc2118427040a0a7c9a186e50c32187c10f864f0c86095c9a2c02d0b3a011414553438b8e4ce62cd933910214cfe2e3933ea6830a6c96084230ea60e7299fcd9d26754cf6385864f0b394cee408859b02c64ce6029817ea66f091433453358e724cce39791670ee54c9699291e2a663433c99881e121ce179c27c8554a66317040cb8555265f145c016532d8c4619aa992c37109324c3c99285b72657012c027859ca3c74af48f153299ca606847a5532784860cba8f1d1e321cb4af40ef81dd032e4392992d2bd261e03d40cb81dd029e06bc041802ca647454c3c6532181d603c4016531f8106020401652e1809a4b8298ec73f0ec145de3c491770f154c6e24784d0a6334794281884f10b206fc86e5317891e06c421352f983620772079c4f901e6155297bc62b0e1d4b2e0828baea58f1c7475d52bd835a064c0ed52bb8e3e0f620b4c1ad02d140b615a902ca43306ac21d873f22f9483624781dca367064c85d51838e5e43443b343b98dee465c0b9843906fe0ee2865c1ad0bd53dce28685429cb305cc7b74dc58536108a6e1c74b084d30de2f2878a943f1ba41ce48ad832e48322e4c56b0a1a13d4456459381ea0772109c56b0b25001e96383f307e2172400382131b8a370c37b85f102e6465c8c190e1115239647b991450e8a181c2da855d143e30cc3c3849b0c9219f438786250d9a15cc27491db186e2bba7b9c2130b920fc41f980071b8a370c37b85f102e6460c96392bc9cb305cc2f886f71ee5370e5798aff1b861bb495c8797143e2c74655ccab104a232c8c84dc383522bcc8658b1b0f2e451430385b50aba4adc58e8745186648643c3849b15321aa472c85771b85432e21c81a90e7e45f454c90cb11960c048c88b1ca2fb0dfc23a917d25fd371610980070b9237148d98a99217616dc8a28b1b060246d458e51b39b8a084c00385c907e21bdc2f88173230646cc90c8a8f0e3a49128d9c3f1000e172437b82130be205cc7b951838f2a3dca6e2c213000e17241f983f11b8a132c3ca879725921c3495c91830be205cc965518395e62c7458d848308a241e26e2c213000e172496383f31b8a460c8d98e3725de34ce6998f80a3671c3458d84512121460e10985c902e617c40038dc507e24c2c7b9d2c924893a5e2bb86069cb32bcc58a8ad5032213d423f92f89b8b1bb471b92b89b8707944ea4c3789ba49d40e18f66842717240038a810dee0fc453b82130316064453690bb14f24adc54283018f2a4862109c00707e229dc38e85c915021bdc1098a850e5e229c45487d522f21f2c32a92bb14f230dc53690bb091e06c42db81dd228a2a0c2f79183052a1ce491983a70ee61dd453f83db060204145394c3787e229dc24187a307ba1de42ed82350d521adc0e88a7301b20d94246833684272a0437b8795243229b438e8731114e45e497b930b14f1001e2e483f11b8a3a5c0038b8d031e084c37686f5176a38dc5cc8e59176e287e3a2876e842737141f88007171a063c38e83f30b923a5c10986050b6a16dc39888a722f2370c50f8b3323662edc7b98c36a36724f44a08c33236611748618b989ee71c7424183d9074e4bbc8464a1fa43242ec50f4dc38e1a30da109cdc507e24b1c2e48e97000e370c5c6818f0e3a084a6e1c5fb0bfa2edc90c8b328427181c2ae8731114e1eac03d89ef0aee2ebc27a8dc310ed001e1f883f3258e17246e28e970dee05c40038f7304261c542d4871d257a1d1461986070992126c2ae876f25de2d947ad834b23ca27942bc8b88a57b1c347c2421387e237142e48e970dee05c40038f732432084c0c7818d16514a9637b9244800f181c2ae87190e5e22a48708007033e1eaa7b9cb910e3a3dca74bc4cb0f2a1e5c74b86f702e24a94958c71d0e322e42952d2bd171e3dce0c782129d2f2e349678bb7176a063c37a87390e5e32ec4538b3322f21f2c95d92330ee62e645d786b703624c0c5b74dc58b924b1c1f9816d1d2e371495284cb0f2a1e5c3868f731b2e499637a92649ee70fc40b692c707e646d49588d59036207747b981ef14cd3dce07b80f51b2234343678f72a54b371474b85c902da4b1c0f786070c0a16dc85d92a514a210e47b852a5a43215dc98786cf254a3e0c98acd930d72343a987c49901ea077a952c6cf1f06498e35b86b51a0d48663028e2f8b6a16dc7175205a4c61cca8f3c85305c1371674b85c902da4b1c1f881e31802479c303818f0e3a37146e191bf03de229c50088770aee13d461151e78f2a1e5c8abcc27236a3092436c86d232d3a5e2e48beda32e438445486f70e69287e5cc92bb176d1f1e2fc91568b9317243e392c707e60fc45f6870d1d2e17c450f8ae715b61bcc38e92450382424250fc3f307e2287c68c871d031e05bc2f8857d1b8a3e043998289114e22a471d887721c2481274bcb8114ea1bcc7c28c3783423a5c14490b097db17242be87c707e60fc4303855d17da2dd453a871d031e30dc4f1807b1a722df42b98b7b09ba142487b88af237d34e62fc84f5243130de2ae857d0af215dc5bd8b7d09ba17e427a850321ee16ba5f6c7c70c0e15748a285b70b6a17241f983f11a722fb48f38add186e1d143c38c331c5e126c546876f0cfa19240f2870f139218942bb86cc986f1c7461b8ae8a3cf1c7430383f323ce07bc0b785f1237e) (ReplayFast.packedGroup 6 0x4fd615882e0a51f03e436585529f131b2c2ad4e5184f608ba47dc797228a16d430393e90aee3e2472886270c3e19ac98985c70032008400383ed011623ec118862d0c3e1a841b784d107ca165a7c4c6270e8a4a3c3c34e518f2e451431393e90c0e15dc72885c70c5a1b247c4800711f723ec0f1891a9f13187c313866b0032008412c808b0042189c12c82550032187c7c4836f06d208bc9b3897b8d721ad44bd53679d223fac12e8fc29f130084313825904aa4d9c35a8f88a7d34fa447b81e911b14fa60f181e511a94d9e4a681e312293e267488feb04be4152728c93903c624322cbd3e90b2e3e241308e50a6cb4d9c9b253f3883617aa9f8c56d24e94fbe3e981c88ce319c4045807f1c714fb624984d0a05b40b47d353eb8e9617aa9f4ce671f4209747e853e784fa4f2a9f2c2d10d414f8e24684d0a7c315948d5885190a21b729efc0ed0a2e15529eec4f502de47929edc56f0db1103e14d822705c1103620785db08191d9e1a986d88ebf1d7c2e78766a7170294344938a87b71c740c791bf114e45e41ed52c3813e4b0c2468c34a7b3006c067479d809e192c3ce53d794aa11d452541118022004c08853d5813e4b0a9e9c149019d4f4600b80d4a79f013488253cd813e0aa29e5c647009a08ba9e4c6e103fd4ede01c93b6a78f191c14193ab808e08ba13bc27727554f1631186a0a78707ac59153c187921dba9dfc1e312b54ef63318254a77711dc54253b98072024c9dbc0b704310936313824d00594ed632f8254a76701940308332a763078c58653af89ba30529d0d3a118314eb623e8d3ea757197c9d4c06504a94e9e8e591aa9a131ad468453a58cc609429d1c06b049d4e66032824e97832f045e7847f18b92f062428481178120b64169398a56711c4235846517f902de95980b6847b120c23b8c0680b7016c11e53a188ea359a9cfc66304a54e760308110a737044c068539980ba0c0c11e4c3f987e311c23e8bbc847b195c11e53978d2618da9cac9cf13fe078c4f45393814a1b429c8cc710882317a2d6c1e315410f5e331910a87ab0f5c2d683d4a71f029418e82ac80e301c40358554a71b1a0c16882eea51319f4331854b25114e2e19282ac8b2712642c953898d761dda9c3c6e707394a3e3168cdf251e1b2269bc043027634da9c2c67d0d394e0e3229381809213ba949c74125254dfe0cc849503bd4df635a85c90e3e491a9bdc6830c9a0b54350537985a6013406a53338e324cca9bbc30d05594dd61b084d0a6e73e941638ef0a6e33e8c1638eeea6df19441e4870ea6db0054068536ba6d2402c7d982b520714da69b482b705823e529b4cfa105763fea7c6c68925353bce7798fb31dfa0b0c81c4ef39de63bac1608ec49de70b1c1628fa09da301140454ebd9d7a3bcc80082c71da13bce15d82bd1de53af67c68fa7057e3af29b3d3671f620af477d5367857e0aec7615365a0123b641638f92a6c704f40a58554a6c3004c0118180a6bf004400e8180a6bb007c01091529f3b3fd47ce82bb20654d6e0239104a027404c20584012015404e83a840520254d662b98600a6af194411653559f623bec1619036a6a7001c1fc535188163bda9a7c21f07f14d3600b80ce986730cc2da9144a6970c3434482aa903706ac97f847510354d2685e932b019d4d16326822c9037206c412840ca67f17d405a81c8870b198c1c2533d8b8e1812992c7712591487e37a8b00a2e31e2c3c687251b3d381638c91709a6f026c0684d31840608041454d1980a2168a68ac05100aa167266fc6270c5a1b3266cc621002e18cc0bf870b102128d632c866b130f186c36647ab8ba614fa327c207040a108c4be421f87e6001c2e386050f2a087c5c183f3000e171c8a2821f1702001c35383f30b8e45143028795043e0fc432787ab0ae62dec2f98739000e1a9c1f985c7228a18143ca821f07e2193c3d58573130e22a432a875d0dda262e2cd881100a64a024c3c71f0e651eae353855d0e3e1ccc45389690f961eac69a86b509ea487a4c2c5d70a7d1eae9198b7c8c9f2b6c68c8d1b0e32193c4c28d148c9f171c353855d0aee28d403d87330f5622bc0b590f70b3a136c284421f800e171c3028795228a0fcc1f8821f15b6346468d81ef0c9d261638c89868c9f1c643538a350aee261c68a421f930a001c2e386050f2a132c35383f307e2087c0f781e525922ba454692bd26861bb432793350d521ad4571810503ba26060ef85e70b82156a327cae90aba2b241a584812335087e00385c70c0a1e5426586a70aba0fcc10f8ae91482262c4c481e31d1615dc5fd8d311a6e4c9427a850d19be1ae4907421f87e6001c2e389850e3a181426589811392078c4fc92bd26861bb495b9335146e1adc10f864f144d26064c2873907e6001c2e386a70e3a18142658577130e2b8c4c089830e66078c4538bf50f964c943ba848119b1261e88d9232930b001c2e386050f2a132c8a286a707e60fc45738987130a357469e818f03c607bc2fd8bf9147e4c942bb8cdd0d9e34d424086b709ea381490252718a1a1ad429392710ee542e62e3933b0dce42e499e464f800e171c30284cf099645141f983f1257a42ec0d8933f2686065c0ee8423084e03ec10288850dca187c32786510c864d129a3c6e726831924385421f800e171c30284cf099645141f983f1257a)) (q (ReplayFast.packedGroup 6 0x13742f68590a9f355042f5487190d621c43e5885d29f21dd2aa5cef11cda045479555498e4e128c92d5547a38a46fa41fc83f098d551638e9182864f505c193943ea327464c182554384820a2a8d2c56b234955063a890fb085254fe34685188ac7158c86e553d90fe1cb2a9dd1cb0a05489e43f9226aa7313d42cc553786962b3a294d5230a5154d63538b0890bf13d4286856b1172230c460896910be215444d85410a4e46ac36e80d9015a01d419d814eaa67186436655318b8e2042a97c21b07f554b6084832e9a771bd469d523d90b2195491e552b8ade0d2ca3752d98bda4b648f290e10b5222a439955298b8e4caca695507a39e541a8e0c87f23961cd48e08502aa4f1c9c256878e8b4b169443e524b8bd2492aa92c57701e5548e26d95218dda5002a8fc5770d4d18460b88610aa3b0ad47dc551b8f324cf2a8cc7390e7e359aa8bc6410cd554562869456aa271bcc3b0551184860a2aa87c7030dfe1ff2a86c7011021542e24f8336aa1315ac36d47d78ac203940e887d71ee5541e3b786fd218d541639a91a70da9212e28689691096540e2d288c8a4c31884319870aa1c7186493048299052438aa80c61f0c621c2aa59c6192965517631386310e565172973c20325cd53fe31086290cd553f630f86270cd534ee3798d3a9f13189c26b862d09b23e22a7dc07d0ada1832a7cc5d70a4551fe39f947ea9ef2abc03e89d4a9eb1a0c15854f389ba2bfaa78c07f1d2953be32584e8a35b1c643a0847d235953b61c19150940f1bdc0b88a070e6953ae1e394e980a208c2a73c64927c9539635b83410ef2538e8cc86d6a9c31c6495554df8642214aa6ec0512931536e30d861d0ead536638c91aca9af188431786a0a9ab093c128806f0521534e2e3881123ff47fca0c54d1915613b2a67c561090a5142a66c18d0345532e05582b0a9931a0c157452b8402081417045258a4a173429554c781e2090c199530b8f2a4c2aa62c34b2335530ea0988c0a983058c1de839ca97f1904a599150a97b28540f48ab2a977193411854b98d061a72a5bc64324c219b2a5ac6410cd652ce311869ca963186c315870aa95f527c9a053d7a7ae11f42418a42a60b1ce498254ad89ba2c72a55c795041f125c1074c5d8e3a1c6462e54a98c3618ac38454a7a93e523aa52c7270f194c16982920aa9470b7435154a18c92192c2d1549f8c3a18ac34e549da86a4602936c5fd24d9526e34182aaa933193411954978d520cdaa4ac0f902a9524e14f8428a923194411852d38e324b4a94ed29d117d523e3248708a91b40447ff82c11f31522e07c8556a9130a6c19854878922434aa42d2b915cd520e23e8e04a9031244916547f8caa17cc379875ca8fb20d42cb547b88460f8419850fb8ea243ec21452f78c364bdaa3cc49b186551de1478412a8eb111ca39c6f5286a519a421c34908c21ae426386db1136210aa0fc6f325fd4ace23484631a89303e959941f181d51c622386f50ec151be35c8f7321b21b627b9c6b91ee546a68d48732a8db0d5c1a8808ea4b349643b1546b912a225c3e588590eea49662e79258a8d31ca427b90f4a8cf1bd43af50f3895a43ca8a6c7912299519628684f52889518e30185b30ab1518638e87191a9d517ea2f86f50de634a2a2fcd2b0dee360a973c629040a18bc973545d89ae16142e2545b8186031c0164eef9dde163c756467b8c3619ea7abcf5709861304820d035207a163c7aa4f57a8b213148238f570b1e4102a2ccf6520e2163c83c541f88c6507a044c06100860222a2bc57d0bda21f2a2ac93d128200b2492c927124a00b27a0c7191e81514e2f984dd0de618263048502a8a31c64a27c6b50ef2453c7b952ff8bda1374901d2030e6949b60d5926ca2df1c748b792fe81ff03fc86d54498c0a16d4a24544d894a4312a25cf8b03bd51263a284b10f11510e2b59442a88f1bcc38c847125a1511638c87410d6a48fa0e6c5fd0a1a13d4281884d12d221dc0e68540a88717b426e8733115222bc87090f7235e51060d08508a87f10c41a884c6a87b15aca1dc50d287313d490754378be613742a752dd82e24b72a1ac8bf10fe1cd2a19c4f50a1a15f42f684dd0a0621344b4884b0a7e1cdc925543183be16dc301542f88ca117c5c851d583324752a15c577285650b62d98602a85703e43638558a8531ad42b086d8a84f17ec3e588770baa4742a12c5770c0616cc2db85550bce0762a11c5ed25b150863148203040a18bc3648330a83f117c2328c04a83b136ca0053358e324cd240dc37f10354c362f9930ca2fb06ac8be52f1814a4bc29f2c68327c90936101824c847b11ac11e541b8e3e22da0c9c19303b14a36251928c911307b444447b38e721eca9bbc68926ed4de604f9378957b066455e47ef89421fba441c2d1110550662e3859ca5d30f3497454178e8211948e8488d871e2232a0ac6b5130a1dda997c5590aae13e4997541391361b722a7c6f324dd029e2f580a70a9d504638c91870529503e03384fa913b143444e540d83624faaa05c1b103b1502621a930ca80f01fc9f054058f2e4cf2308c6f90c221652982d305119549c62b09270a807232c32a8294a803171c2cd528f89b218b426b86270aee4a3c2aa53ff8de642c29fed1eb0ebd4fee30f862d11f61a7c34e84d509b24fa406593f98af214ea9fbd33d0301) (q (ReplayFast.packedGroup 6 0x15ac3a28791223e181c2da85770f0e2c1c354943a8e37078c002d50b0712001453d818d140e4c4c2bc8e8b0f221a9c2d98ba717461c642be871b170e53c4aca471b831a17f424191bf2b32536445384f50bb61f540e8871b1741281ea858a7b031a17f45cf8a07174e1c649518ba10aee1a9ca218ba2a54715ac2e486b50a1a13d4432923f0baa21ea860d1130b45281ea858b9f07121e4499e86070ad62e8c2bb85ed09ba4a8c5d048b1904a104a002d50b299a29ec5bc8b43031a56cc5d387190e66229c4588969000a281c5cf85790d4e01fc8608ba2940f542c5038ba30d4e15dc2e48ba0ab67542ca668b79071256ccad68b9eab6729ec5039211174553c60b892f4a99b542c1c485fd14f62d0c0c6867300fe53c43c88ba70e321ccc45388b10f960014a66816b0b3e2e8c2be9443240a2e7c27984f51742557c87886a901f21de42428b68a9e34cf498994f117462e7c4b591b0ab2f01440c3550b83ce565a8b2c57722c90906120950aab630e0ca8b55a58aca210aacbc38903d656943a28791223e4c4c30385b514fa1e1c3549596a38b4714399440980a61022ad7c24700e556b63c89312ab572e3426e8b88ab5316cc2aa41cd89ba0732ad3c4f50aca5562ad2ca850e3211c439988a70f961de435486b70d6a29cc53f857701f2518aad1c38b219153cea798afa88d311a42388b90ab430d8c14d832eab1b0d8cac6559f840e080c1f5559b86c6053aabec14f02b203642ae8540a2df1bdc8b752b388e24acaabdc3872af5553e88f85b5229954e63769530870b0fbc1c25447844a0b82933c25f00b543e65c18171176d30c61038205084511561c383ce8713511c22a83891615217e28183c5a1f21cca1c4d5390de6162c22a944714f60f1457683890e1a2b7c0c19266878b1154a238a7b2a721bcc2f7871d0e5a22a48708655186207043af438988aa511c1e293130f323a2c2da95390de6072c1c48b070aca567c42f8af887133a2c2d993132abe43c41c4942b0f061b04abe5539878a1154a23958716110f1622a9447078a2c12a33c5770c0522ee45d88ca8a0b13d42af8504a41f43dc8d543c5878a1154a23941f16110f1622a9447160a511c22a83c52a35217e251925b10671aa4a8243c58d4e15742bb95390be629ec58394670a1a13d442f84db241e20cc8ad875f2802506435c8af908a60f14567957f06b954e6376940109b6519e2f98b0725471434a9c5195866a24c60358254925b064423f919490672b7c22894668f93192c324859a8e7b1ae4aac473b83461f248d5471b81b243c222ad44708aa078c5d244fd8096060222ac1e308a913862b284f501ca553a22ac18d288e17f4acd93130f3256841ff8e8b0b8e2e8c37985ef0afa24b449885b70b6a480c39a84e11152438432a923916f21d743af873d0e7613f490295990e362e1c330928d10660acc22a44fd89fa13d4a82959317414a36251928d070e496c0da83eb2546108aad0ce8b0b8e2e8c5c9959f8e7e1bcc2f793070e695676325869eab37511cacd8ba30de64bfc5cf559ba88e06342fe86a72a3615742bb8b9f174217cc28684f510be483c35486b916d2166426d94010dda1d742ea87372b32549c5c355998e3a4812acac3ef16f1564623c8cfeaaf3188c34f554f88f21ae4950471389ea1c4aaa0c4e70a7551d6227875e8c2317bc308515d80da4572a23c1e70a9e553a96cc56b25b1153e2a7877103d6079c25e951b288e2a02a09c04902b148eeaa087328feb17cc91d454f8fea07ac0f381ed28ea17f45428a77137e1c740c894130af21a9c3998a81114e22bc2be88771136153c27a8a7f2856557c53986a906921b6aa09c1eb03ce29f4a0995990d4e171c2ae95952a9a2262a09c1eb03ce07b44df8a7d11ea23dc19d941306a20d5c1a48a712af229bc53984a72afe0a6c170838d28b603c499354138be61c7453c9409107f1f1445f47f5ab2207ac0f381ed28ea2a144df8727107e15e474586a70b6e2a042f786f30fea0e1c251925b07de0fac3548a6f046a1cd490188af0fe6226c13185010db51fd62bc86a7150217bc0e58a7907121fd453f88c10aca504a41fc72714fa20fc251925b0d52565c3539599a83e2a02acbc55d0aee50ec53f483f94fa17cc53c8463086a20fca0455958aba1b72ac9c6a92abd5646ac883ef28e956460f581e706ae29baac7c18d03222bd2ac6c29b05c1562e17f8298a4ab495429d55898b6643c2ac3c5790d4d561630f802cab070d5c5a4558189b6480aabfc4a71b8955e6538821b14dd0e2674585b70b6a16cc2d893130af2143caaf86c1285654949ef87830efa17ac0db83892af155f62db85b5070e0fac1f7910aaaf7127c6e2557987d60fbc1295577a656034292cc7cf0fa621744629258a4af157c92b55758ffa549aab9c35b0692271aab8c5ef1861185e2b286da81c3038430b556f89ea55b62be9204aad743443af454f8bfa2a0453b85ef0e3a06442a784fd240955a63869090aacf17bc3fa55658bde5272ab1c67320e955864328544aabf15cca169200aabb15cc30144e589ca5002aadc4451735556636d90d90a89555e1438672aaab15c42b289d2a2d316748b48810a8eb51d40f3955183d629d2a3ad4752aa1554e2a885c4aaa3079caa7c1eb1505553643f91c10b521ccaaa0d0d126194eb624193ac8b23) (ReplayFast.packedGroup 6 0x1244534848d145e117451e87d5114e476c3768e3693ab27bca278a5b14c6124453489d50916291c0c7848f1402123451787ed119a393c4458a1094c728f44f7946f140206c47c581da94a317dc2298762947b294451e8a669423001c5084a51a89e1e5c52d4a3da89e296c3ca8a690e7228f4523871d13de1ccca6c88a7090612043e58a01145e48cc0d8930314c528f64ea89ef20ce101c50049ef947a233443f89ef239a29a251ec9ef14d22944a278a5b29c228f24f7d44f14b627bc18095e31401584e0038672abc7078c4ea54e1a3220fb45234a3d947a2804a37d06713a928f6a278a5b060229a44f78a3d289e296c4ea8183236a05b45338797000e3d7c0468e3aa24f06a421e94768fab1f2ca709179289e296c38c91d1253e1de42ed873714a251bc52387d51402123c0d889d5224e109aa37d44f14b6122c1f6946e8fab45e43ea81912bc60c0c0e854e1a89e296c3c994e114d148ae39c922aa1af06c486b5611a37657462f48abca1af129486b54f7814e1e3aa50c34923353e9e1f78fa6a8df27bc4ea8a3d030605b47ba544f93aa07c44f748298e7e0dfc21d8828a4871294213481b886e206a8e4d1531c8d419e0f189ee9f5311ec90d4fa7a3921c9c1eb83ea9caf0ab424682ae908f395c4234f61a942168c29c92429ebf53dc03f95d09e87107c3094ead85661a821f3c5b707ce0956004825500de1712416c48d1b89085e41682169d53153c4f841cd8afa0732753cea71e8606fc0e08ecd04b63b8a753cea91d4e070c79f4ea99d52070c7aa825b1e8d3aa6756825b1d513cf679e90671ebe0ecc1d28f609e8706fc0e08ebe9e7b3cf47a18fb7075e3e9a7a1c3a7076a3ea279ecf3d1e7e0ea47a14f5fa0ce3d7c1d68f6ea0cf0edc1d883ab20cd138e01f84e2a60712649815389a29e4e227d5c48126f93d8e24e8c328f7f232c32a930c8f4f0d24a3745a7820a47520dec50d0bee1ad439c85fb09ea172491f88630b4e216432a887d0a4e06f43b146fb8ac2513a0bbc15d0b1e1b840bb87a70df5138e0bb87bf09c53d16b088f631e8a0e9c7d54f6387620e947b156119f723dc41d59068ac1f0074011810aac0f004cb0354518ac25142b06cc4f18a24614626560b98f231dc8c28c7aac1305840db45438d6a150a72cc6f91cb1581e05295d4ac0b02941584d1b8e321c7468d5603846e3f9ab00d15b2bff22fc43f92acab0b0804ac28230abfb011cafdc647046157e605282a8abef16242c18186abeb416436990aaabe703240ac54e9879a53a2af8c061010e004c08554f9895206c43a894f8a52b029c94a55ef86ba07c45a755ed88ee5362af5c68b055d150e4b487cb0a8557a63ca933cabcf154c2ab84f9020d49ee1e4949085230a4493d55e58e8a1e443b755e38e3e0f723cdc68b055505d63cd8174a95b52b458955e182c205faa12c46f25554d3e25e8004a48f1c74496521da69e0fda8e4c7270f1d150e2a285430b5248728e0c39107c200b410e828a9fcb03dca124c95890208dc7f24c8f8ea21e1a17ec67905fa0a4a646c1f506b9285e50b81ef169d32268e08c950e32323455a8c89191e15dc3539443192132262b587190bf6519427a92a31912491c0c5818d08ba43145e851c1991a47046498791223e1d1499e85b50c0e32443c3855d0aee13743548c8f24ae13d48e451c1991a17ccaf08c910d4e4cf42e3855d0aee1e54647835d09ea14342cc84db2382500444c88bf0dda1b74262875eabc3507c64655df8d1a0ab2abacd9f2ae9577635a8d66abb7007c0128106a8934d4c1fb52b38f2251227b9c5611ee5303e9598c0ea4a31c8c9284089827602220c9c1ad0325532e34694caa693160c9a44cd9805233628f2c56523c947a62af91e8a7bb15849ee54098be65022aced59d0a7557665ab878cabaf129c92d47118ca21c42aead4bb05c103fe27b80feaba701f474a55d180f62842793c7390ec53a8675081291e4d573e2c48587073957363638574a82b1de42d49414ab97193410d86a0ab9316dc1f555a3ab461bfc31b87032b454a662c29298ab8f0afc7ff55c58c3e18c4387457581f215d4424c50f0aad1efe3df8848ab87139c2ce55c1860e108aadfc08d0ce6165a2dfc5bf00e556f61a593daab770d4c36e55b986b256de03e8e66ab6b129c8bb44978e4e125c3c64e899d123efc12e8fe898570d9c61548b19162232aad9c3452335539627b85c4a9c7113499f52478d6a491c46452a19a4e10e46b0521b8e825362503d133243600b238dc6b517410016a858389000a281c38d92a115be4c4cac3879116122c3454fd1970dee1c6454f52a1aa161c6c1c48a072b6a2c349898e8b0b6a16dcadb94e515da1a6c1ae92a1159e506c35b834129c54a86adb8389140e542c002871b2b6a2c3498985791d1616d42db94e515da120c0c8874b0b62241448381a707f60d9cad98081010644cc30985eb02aa143c06c8b070aca13d435a92a0a9cb1c643b683870e96241448395a30d360d743338acf090a5392333c49f0ccd56de38d950b2b6a2c348d68af8ab6b281cad68388ab673a2c2d8857902ae056407880c92266184aacad35f1da155f60b78594a9e302b4abe4a07800a542c1c4871b160a15ac5038b0d29e22c1c2bb86a716121374a77907d038607042929215284553c62b594cd8a1a202e27a880a940f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f441ae8797267a4c4c5ed8a8897a31c745448bd117c61e4499e931317b72f7ca218bda97a3063c38e8733114e1f2c4b4846b17c22614a1294270d522f745e884f322c9458e8b18b23151207bc4fb5163acce324e0f2963e96bf286c5a981ef15710626511818916be324c61c87910e8a46ec8b1835d142e0d248d190592a160dda8d1c7452b61458e1ae91a3164538ee6658ca786921ae4ad34c9396c2324c8ec835c99272d843cb8ac72cae3a5c99e93131996333c9ee8cc496bf43cc5b090f3158e078c0f78be329e228920c4ca2316be38ec6498ca722c60d740f18188a2c7324c0f88ca6930b13d42b286b5130a32f271dcc93194e53c471d8cc90e3245141f685c7143240a43ea4e3b994e07bc649cca7192653c44ef807b03ea0d743cb83ed267a58c40c18e3b07e20232649cca7164607ac1ae8797267a0fb4649502982da590a653ca71194e0d7481489c529e2079c544502994e2329cb314ff1aa9a2192653ca710f2e0fb499e8ab7153e2b0a1c5c6ff07152d7e5118b5f194d33268e3835c994f332450b8a71194e0d740f38cc2994f332450b87971d2e329c9898ac115122afc668c0e5299d332653889c52cd60d7465381e51511329e3cb8a170d6e1dc424a8407194e181c55d961508f6426a661ca89158a3f942b28ac096bf2d7c50b846f19631adc5f04b5f94462d7c1ae83ed14460d743cb933d192758c40c4818d03c62d445ae871925e92d7e50b86b716be324c653c797092a512a5afca1716be157435b86070f2e324e1ae846f17c31c6488d94ec96bf285c35b8771080e57e4562835d0f2e12543039615213640a417382f720b63fc48b190ae958b11bca504a239986329cb178be1080e32c45628b5f03e207bc1ae8a2326fe0c0453194f101b233446648c930e82484e27a847b0aca484a661cac5198658da666c57d2b31330e562818f0e3a330c51181ef16bd330e7f28cc90bf213d4661956d1999330e7f28cc90bf22b14ac38cc3254633441809632a1b3446c65e48c989ea157c1a486b92a12436446454158f9625a435a8569282959c618c8376acdf158439c8f270d6a27bc45c48818e721c642b0850d24661ad42d2923e8d63220498645a58b4a232a355c6b10d56211ab36c10523e155163799544acd7471c53848a1809622840c0563f83d229c286ec50500ea4372b18d63f2c6159a643b886b0b2154ce33e9533249142fe68a90beaccf277c0f189c4accb078c5a9513b93be07d45384291a2760a42304c4dd0abe13d4304566383e60d72b30c1e317bd597e2c490caacbb063c445565b8e8e1dbab2cc09b216958deb1b8b5ea3d313748f45657958e2d840f78a24ac6358c45a8565584a24e943928e46aca709449d1824f0c4e00448725651804e00ac0db9298ac9f1c7493b564da626592e0f787d48c1b01fc0b7860cac9307943ea564782de4b92b22c1e90fa9590e2f892a4ac7f05b4b1f43d383ca27120d1c3d3034559060f78b60ac5f58bc562563f82de326ab1ecab903e22d4ab1dd5e9000d58e699e9448ac6f078c5f056358d7647b2b19c35d03e22d7ab18c17102da2d72b17c1e316bd579e99e8006a73f075c05195e702190c4e189939ea79305749e4415b8136056a728c0471ca158b60249280ac570f24b14c2792689443631586a49147163c01f815d0dc20ebc45148938b1e00fc37083af112502ee88680baac4f2c4c0f88bacac4b50d48ad562386be0b82a3bc43128ed47b68f694229a33015468c5621957a17a491a54f181ea475286ec4f50a1a53c486e456789ea159c2a252138d76484a968c6f30e324b421c5c747071553de0b791aea24f11ec89351ed90d625a492b48c581ea478c99588ab029d217689084a90ea2170ca7b81dc8f9f47b43b145298f9e1f4c42e88c50ec61d7c2eb8528abb306c42f54c37986e5762b0fc01b01a158762b9853aac371e5c30345638bea02c42b147d18fa20722939c6f324e5586623d88cb104a449ab0bc6c70f151a1e3438518ac2b152c36754e9a9d211e423d8bcea9d32f0c2428c688ca31944a7455ef96822d3459d848509022c842038b3eabc7578c2208b4d08f62ceaaf1cc8708f63112abec1b10ea212a42145579850e19baa76c7190ef1538625881050f1e17942f4855b0b820782a54c7590a9d2f5e035831d049d062638c85fb16462a24a028bdf0afa17c40b792a517a60fb45ea818f248a1bb43cb8e3717ae06248c85493a1fa1a0c8b982aea8df15a47a051cda7b64732913c207040a10b239ec0df0e7945fe426884f12d219542a085cd2301174639f86f5088e0dfc38e917f0ba23aea8bfc71d082245fc9138826a39b47345fc544f9dda049c73453db8dea1bdc61252d5823a045c70c51eb9dd6049c73351cd8de62fda833c6192af13246a548860956b2ad43ea4c898406081419946859c56049c74e45498d0a152428c4ab58de64b5250bcab5191232449898a169923322455a9067192647346489587142d473655a86f30bde1cd445490e12afa2d3a833cab50f2e57ba644cab51912285a7c5c64b0a661a8c534d28109d2014c99e8a678eda54c2531c0f726fd296e379915b23d655c2523c1af03b128f63a294ec945f12446194a11805a44cca494a018d6a15a439c93db112a27be4b487cb13ab23242d487728fab2754533944f14b627bc531848b148e) (ReplayFast.packedGroup 6 0xac01380210e8a1e44b2891bb1b4623dc49284f51c1a37c60c795989b471e446d14ddf89aa243c8588f810b1e428a6d1c4332119342e26a801900565064a00870502fd1ac639f85f90a1a1ac267accf505cd341635a90ae99eb470c6754cf1810e01ec74a4ceb929a07c448a4ce588c251da660c55f0a1a13d492b8ceb0a812636379960085cf0b9c4b1ccc111d50b9e1738cf519ca258c1188cf1131a15948df88af21ee46ac03f890699eb08c44d882e712c6006431686270c3e0084483866d0d921ad4045807f1d2133c6316862729e21b34b104ced8de6269a173c2e7120d33ae18182f505fe3f22673c16f14b50b9e66088eb05ce339217cc7452ca10b9e173898d031e1c741ff802b0c620e8411885f90c5a009ca7e84f505f20ac467392051c0237c42008df685f308c466088eb05ce263427a94fd031e17e417c897301ea0d9c673832f046a063c38e920507b6377c2058e0099cf1174258921b13610be64c6871d046218b4313802105c6095c36686b90bf253f48118feb1c1613d42b282f910f65582173ccc111d60ffc118862d004e189ca7e8ce529e225cc15886cd0d72408c147835d06da415417382e5212e0f947f54ce5800a254a670d41925d25002270c1ab09c133366d18d389983241c0f78932936f110498649a383da236246ac1f311a924e623287778e821ad43bb490d83e22502118c231134624e448649b58e9619c249cc1f11271263e223861093071a9c2ae954c92af4ab437988a90caa559a338c1b1253108c61188671136e1d2c4869299127206c44c1467192721d6411884d5121a19c4a8081e32802255c20394488ce324341188671131e101c4c1c1e312ad19c626a8965121a1c7459c89b48463243433889b7127233344c7871d0462260c26a8b39136a2596a0c83cb280119c6486879700560064313861f004224e4660933d0302001c3388964999b08c41f68982846318c430f83a3046226d466694050e15333626a9400846300ac31883a3073e0e8c2c595c5003200ac30f80070462061479e4ccb850657f2664c4990215330626a816b02de50644da4cb38d064e3a3cfcd810d7233fa24ec499093a32cc3cf8ccb146532ce6648cc10f3e125424c845d199a28a465992d119d532ce2b887971596181c702807b119a21fc8e591bd235633942b98cb2997f32fc5184ccda25e3302664ccc90f3e12643ea8ad503de2dba665cad903de2dca660c48f09321e7c5158acd03de2d9a0d1c1a3284528266608a08998b2dac26e8b6e8a0b13d426e850d0a0a46e42a04cc1954207bc59d4cbf96e207bc56b4cafa4161bcc8fd45af8bf216ba3cfcfe5091e125424c849d08ba1e7c6708ced19ce1d0435a8cbf0eed1e7e3cf8caf0932127422e8cc10e3a2ce46628d0f1993132c99e4cc588ba330e39c94d899832dcc38f911b249d1e7e6578499093a33046888fe5228a1e5c68585c72626343c68293dd16e516be2af84f50afa17b426e879f10ee16bc42c884d10ce4372660ccaf091e125424c8cc119c233d438f91450f2e171c9898cf3288633c2660cfe50e82125424c845d23a232fe46688cf10fe219c2659313196617248df8ce4996746fc6734caf891e126424e8acd15b23f945698caf15ae1e5c989860715a21574a324caf893a126456c848f159a1254565919111961954539844122b64c343798ad12b0e2b520fdc1fb0cae1982656ce4104be3e1a651c0f523e6164c98783691946178c0d785b70b8609543118663055e0cd2651c0f523e6164c1b4832f066e06bc8924be3914e46fa2e5c5cb11992f6e0e181c11d652d7e83d81c31e191dee5a9877b080e11ec5aa49ef88ee1204404cb5523e62d3a3bdcb5329e22d3a0e6c6b513dd062651181cd03122d7c3bd88091fca2f6c989879706ba2d6c5b086b508d62f825edc77b10121c747f28bdb0f2e0d7439988a70f96328c50b8be3284a15946654ca3a3e62d6c2b28ca297b71dec4048fe50c0a181c2db855d17b6285c8f98ca396b62d545b0946516b12f6e2ae8be306ba42ec6518fa916c120267f292b30f220c0450b931306ba2d644648b5a8ef73f945ed877b0b6a202495987910e8a1e1c989953290133f945ed877b0b8e16dc404835d0f2e4c3c9898a1719463ea46658cc5199e4f745634ca3995e32cc7d58cac90131c744048cbf1965202638e845f194647623bdc6030aba45143bd835d223e1c747458809197f11ac651c733114e53644b487cb0e822614657480986ba332cb13873309ea17d4464850d114e22a44578a1712d2216487b8367235601d44044bdb9fca47cc5ee8a1717be0d745ed86031d1615745f1cac519962324b134bdb97be0d748f98a1717ba3f940e585b72816036471d81f119852d7e0c481cd14462d7c5ed8cc917bf45142db90ba97bb12a4aa74bdb99920c045ed81ef157644bc5634bdb943a44bc5124b5f94462d7c3cb913b06b92d7e0c4933d0e3a2d7c5388b5d28862d625afc9df0c0e157499e871d0ae629c45ae8b5b031e01ec2be8d38831306245af963d06b92d7e0e6818914461e5c1808ca90e324cf46528ab916be4c4ca218ca297a302c493a41cd831207345ea966515710736511916317a200143cb8e97267a181c989855d0e3a2f6c5608ac3039a2afa5edc71d032217f45ed8cbf198213d46664bdb83c6510c5ae4bd18e3a)) (q (ReplayFast.packedGroup 6 0x326a0b2cde11bae0b046f385870b0609d46e8825b011e0a240038d9906ba00d425f8dd922ca378c17892670fd61f7c10890b702ca0e8c31c870f1bc945963c191638f3209de3ac818884eb375c16085e30bc209d404782611b3209dc1f283e11bb210a46ea84bf074a10041ae83ed192d44f633e86cc9ddf177c2c1925509d53b9e2d885ea9d0f444c328859a92ef589c6bd454d8aa64e7c2a649758c32186c36541078042009c083454d8b7215342f5460b8c861c3a14bc60b052d107620e93f292e73bbc773492183624a2a47ec6f30b212386005892112ee25d42b986070f221e542c2897311fa07d447049779242002c26a8019004244f488f87910b8e468c30388fd12ee15dc26e88e1010e01ec743513d8c3e18b489e49219f06238447e81ef1241453e8a78973069623aa8a7c34906b623821f3c5c307cd44963a895b4a1f7026cb0350dd8ad646f2859c4f523c9243609a890c85270adc14942f9945e0be2451c63b114518262f68608905f0b5441750a58996579a84bc3af27913f2633e880c9f570a240464f899f12002a7c1d28f00150b6616c93e69e1b0b7c9e74e3b815654fa685c0ab2bbd34162f6852099eb157ca194cf18bf64a8a425c5f9109533ae24f947a99bf1584a324c2b8e4e4a324dec0df2a5526e60da90fa936b020461546678e52199a4d9c471275926c63b9914f0acd268e021925c933b2ba40b78b8293331d4c92849978086027c9e9499180a20f1c115497b896a127425d4979809e258e29c928087af0cac1eb495b89021bea4a9cfe91f7e096c82749518bd616f40ed4927840a004c01380a521c924563cb95e692272ac40f78b4a921b04cc0938ee88a8b0c949c9429385d619e42028292871311bc91542e78d8e5382118c5792861002e00582e70a8a08c40f381e5071223aa47dc48d06d21342477c7192a791616316861f19e9153e2be85f909ea59a22a2c23112660b9c005854f12890b9e00582e70a8a23ec4994545801623ec0f2800511d50b9e00581e7097a00144d142578b6a391a118d3fb00170b9c11880190c5a00ac313800b04ae24ac2c288ef1a16265c0c08d0505ce095c481892b11de1e5c2a248ef84ae0b9c0058585133a24ac481899911de4c044cb48ef85ce095c118800b0b0a267426a94010dda33c22c2c92b12060c042a2c1f11329095e00584070462002c0d8858504ae2434180920d01b223bc49389130a8a2452493c5451299244e4d985458d6a1512477c91311de07bc4a2491b8de64cd2486c257121a258a12bc90d0462002c4bc85c30b6e3a2c8f98cdf102625ec12b943d1341095e8f980190056256c0c094490042189c12b94fd07e6254448d8927124208dc7f54951a9fa3df40e09088921b002c0d88585132212f411884d5003218b4318802b0c4e187c1fb89650e121b243cc818112a6243435a890fa1662544852490d921a243a4c8c00b03623c324bcc00b2242002c0d8858528ba171c4bc90bb218a26ac4d389b108ba4b422a2c4f51d0a233c43385650a8925e6005945d0b8e06c42c28231289a431422e897908ba12f44a980190056009c01092d1121e07c4a2a49798bf2244c4dc899112f235744de857d031e1aec27a887b119a53b24aec865119a26122cec71d031e21da1e6c59b079a16724add0bb0b6e13544da85a112b613542cd495b879616722d0c4d5003200ac0bf95010b41254e67589b092a3163c7c148f9902622ee2e191208017002c3dac953122e07c447c45238de61c64aff87b48017148c4ac800b1a16256a005c52312b21354a0094190c62187c3ac800a8a47245c45d852312b522ee2c5891705ce254411880190c5a00ac3138797145e0604682452385ce2544118930b12ba1ce445d92328377495c43188590bea14342fc84dd23da515c0dd852299eb33d471d458589b216149f54f938d6a1de2071c8952851038607180e09e1b1d4494c4e3b89aa13649fc4e0b836248326efc8fb122d26ee3a09224936707bc47942e785ce08c400c802b004e00844d989bb28aa342caf4894509aa5004376894d19e31c648f79232937708c417389b3003218b401586271bbe33c4364890b137206044dd87970d6a3e0c700c1c1211d242e26a80190056242a678cddf04620b9c4d98cf107fe0c0417c93be9bbf08c417389b319e2377c18095e903c625626efc4410e7e13546ef94010dda58926efc5f71376451c9194cf189aa243c47b94011a161bb4489915b0e7e22e43e592252bd224524d9c2e704620064318802b0c3e162c0c089b30eb21cfc379870919e223dc8ad88b90f96489448a879529fa377a678c9b30de61cfc173823119ce33c43ca8e0099e31d64316861f19e21a724d9c0190b1600ac0c082e70462382c71d891302de3c34a7e856527ba3dec2bc89b29e1b07bc4774e3b8032162c015818105ce0ffc118862d0c4e1e5c17c8d058d9253f47c0816f1a0a2452705c9450f2e33c449b8e0589aa53f48d84cf191ee006401094fd0aca42ac2bc8cf111b138064a686b5266533d6065869e85f33d8c17c4941a0123fe41608f92924b1bcc61648d583e61f52173c2e70462135400c802b19ea2354485d41928020f2c0bf48d5924a53f4318861f0e1225040f8890f122613d42b294530de6242c854857911a925064a289411b471bcca1a9566924b53f41ff85f90032) (q (ReplayFast.packedGroup 6 0x6ec24b85f706061d4439b8bef1a3a1bd42288761117e21fc6ed8c070ea217a455e91db1a7d376e0f2800514992fbe6ed8751092e0c045f781e315b9376e0dd849708a217dc3a887370dea1d8446191a1232e376c18095e91815376e3a881e32bd22bfa6eac3f114dd125e6ea849714ea06ec3a88a790dea57a4ab28a809bab125c1818a7a892f0c0c24b8b790f2a06ec3a295e90e1a2dfc379821f0ce642c224bcdd5060237540dd87450ea2376c0c1870d1bc22caca2483d103d2125c4f34de18e8a376c38681831baa06ec39b843b1bc218445994de188761cdc90c84970c22591224bc6f50f2a3a5c9898f8502e22e345d78bab092e3776354943c9bb757a46eac30307ee574459681e9000a27a2415c171174506ee0dd87451baa0c0c5d283f110561e5499e8a8303061c345da81710dee37663398f7e9bab06ec3a283031baa2e926e8c00503ca2972321c6450c86166a0ddcdd103761e5424b8dd5abd251226e8cdd51ba20c0c3a28dd783c6305a6eac3010bd22af41fb4dd1837620ac1818745161637441808a9a9ba31d143a88b0108721cdc3ca849722fa2bd20ddcdd106061d1458587370e8a1aa43be8dd106022a6c0f28607267a275c2ae85790aee2c6c58881bb162d374618187450ea237446b283011ba7078c6064dd18efa4cf43be8183105610e40b683030e8a18143868dbd1c5e58e41f881e30ce64f6c7bf4dc783de078c5014dbd8e1a517c7b7482b86061d14695882b06022fe2415c7451702078c5734303860620ac6ccc5e9198f2af490e482b860620ac3a28b8103ce2fe2415c82b0bd22af41818cc729522c9a663c303295207c4546498f83063cf2181c3030bd22af4415430386061cdc4c785f70dea331a4c7c3031b321dfc39b933d295229b44c78b329b33366418184470e8a1d3437a90790e16190c83a4d999b3217a44158abd06061d446e38dbd29522cac26181f50d4e276c2ae85790ca22cba6e3c1e706061d442f4882b157a07c42fb8a910dea52726ccc5e910562af418187450ea2060c6cc870d1b8d36666cc81f11532118c57f4dc7888e1be47b7817302e236f653c846314d936ee2e391689b572d542308b4e9b332e642318b32998f50d4a38483da026418a3e8c5f703521f448ad48358dea17dca4e47e583ce2012181c7e503ce0c0c3f28745100b07c454d439bab3a1a8a181c7e50ea21d1418181f116010c0e3f287510e9a17a455e839b0e8a10bc181837f03e22bd2181c5e9157a1d140f88af50e9e1d143a8873708be109482f88270f0a12c4727906507aa2b5c18182fb1e5a581480047e58ea21d14217874d17361f941cd8b8f08be0dfc82f877f2c711f963a287510fca10bc3a28b710e8a1d445cd84610e6e0d24263883d1046201483d84af07ca1e1459a8fe1211e06ac17d8412900b1d1425e85e90efe1f8c59a81ed000a27c23f2c7450bd212b454181eb0fc62cd2217c42f2ab51f7e225843516ed1946a6194088c1707b459144bf894a494a20bc18324f10ea666386b5199d0e9e19095f8870b311c2418bbc86571d6434b8188844f1914274421d84b219ca108d35b1b3505965a98b6109062c8a05dc7830d9d01061958663070a442a01ac041006a371c78682811bc101060b28dd7006a371c2f185e10b0636ac108821d00820eec1e48dbd1baa10ac6f281c70176160c2c78b990802379c2658dd8843b08442c180071b3200d46e38165238e374c6eb8dab058a084410e8227025212f46f088352286378c6e8839fa3ca0bc412f8804843b471c6e980351b8e023c12f8de11ba2191c32f83ed250a08ba108d1c71ba6375c6d582c502ca00d46e38211002208940238221011e0d746cc825f097e37846e88dd907ca4ed2108c5830b1206046eb8dab1b7a071c2f18165006a371c2f0858307760f246ea842b1bca02ec2c788a3173210d45d141658bc617842c3858902ca10a421583df073905961d48589006a371c2c195971b56375c2c38589073e37540b28dd9080236f40e383a716ed05962c38589073e37546eb91c71ba600d46e38165075236ac16283e51ba2084402380511b3236f412f81c7074e2d4410e8b3c842300d41088dc682cb05946d583a9806a371c02682119bc20a04afd4165806a371c0b28d99008e09fca5d4165815a161c2c4839f1baa375c8e380351b8e08446e8816504d20ea402895d513210ea601a8dc704d2471c6e98dd7058a02b46de81c716a2575400893b51bc1059601a8dc704d20592108cdd70b0e16241cf8dd5006a371c2c1821107524dbc6f24211a38e374c12f8de1006a371c2c1864704220a0430594eb1bb631343ef8de4842300d46e381858b061f020b2c0351b8e0e9c1d48dbd0ca2379205dc7c11bb5010602385830b120f1c0c240359bc201047d58034808300d42c193831bb618fc02081650566082408982111b56105c6de8dd705c20ec40a0814d043236ec6ee87e50126147c05d44178b0616240228180842300d42d881490c0500d66cc91c71bc2374c01a8de30cb2545a01ac03504c208443ee912d23ca105c6e851e585e2499a108c165056642dc108863d074637943058de0a3b30534301416582ca471eaab8de0a37b16c40a58602a37316c43025165899e181264dc76d19211fae2c385830e1d182e2c385830c1505960b28dd28fbf163c6de42758de6) (ReplayFast.packedGroup 6 0x133cac394050b8e0a4499586a313170b843e494b88523262cac3940529a60a441e5926085230a44ac394d3131643041e5921c8ba738ec20e4291ab0e534c4c595e91f061a9c2bb94050b06483c148922f2962174a917d58729a60f2c4c54291ab0e534c4c586e50e0e0a44917808a85231a9c2bb95e90c32262c38386e50ce643042e38583052227d2907c49523c5262e2e3958713151b96860821e8dc7444c1e645d38dca30fa1f4c5d3247d0f9e90788ae8523165c1f3829107d21b8a920d23f0ba64902a32c47d0eed517603f91aaa1835014ac383a328b93656aa688cc9a2334246ca86b91a21342635b8d089d0f34547439491218116964dd850d0b4a5112a2ec5c728af52bc4c554538fd2179c24a81991fca002c74593130af216d4acf91e3019214ec02484cf02b14f3e35c943ca6e30814103848d084514d6a0c8535242d3e163ef937087330e741cc95cf0dd2576213ac6f504e910be223842e8fbf1f7c5c084331a4120ae7c2882b14f54dc668e8d2b08822de27d1c15700860552079c0f30a1e509a764cec91f460b041618f009f474dc481e4ec99f6e3e8c1628ec8a5c74fcc81e82b5201d0ed679d83b51f4525062c1932b1b411cae4a0872b05764b8a395d3cf1f611b8e371872aa8674e8c9cc814ea8533c341f992e0a84f004400d80d4a7f7398415d8e52a7f33d5415a8f4ca7e70aec16083b11e954fae2d985b50cd10bd680682f51e414f9e3a5842aa7b73fec77582bf20714f4e15c82c520154f469e89011058a3b829e8c2b9056e3c0a9e7c941056e3e7a971d009056a40da7d2d48d1f4a547481f4fa5a5c60adc7d2455389ae13642a9800aa7970a049e553c9871e51229e2c38d220d4efe04f82aea76b2e245c5860917194dce9da937305820b1476553b59e063ee4161903ea75b12145b1539f804a4f429cac5f92a294bae97593951e020ae48075395858a0adc76f53938046005406a538f8b0617aa9c1c26120b14dfe319872326fe00b21cac39507d54dfe1ca86eaa1bf05cc8cb90df29c5405635b9014a6db05cc0b68afea6b7040487253238ad6137429252fd815245d67739144a2b307bc5204cdb99b62d8c0b78ac8a21706a445850bf855257e47bac0a903b122c63a0828f08f622c494f4d138f2e4c4a669d109217e166a0b3c167036d326633e91589907320c66a847719a5320e23d84811a2531960b78adc8ceb00540b3867498a3008c00a80ce989b01140bf4c47867604dc08f8ea09887186464c4c3f9972578497e4c3d86a628fa61dc6c30e4a575a5e5c1e317992efe56b8beb03c62dc212bc2570c092a1e5e78bcd230a2f2a3ebc1910fad287e011936c830f4cf40c34a15912a1b62504c423143e10a2489c913142527d65df8aa303c62cf207ec4cf267a27d407e836106de0daca248b5f14121c345438c3b18a2321464386f9212210ec50a840718d130ee23d8485187630f45e5840718c930f63798bc098772f342038c6697831adc99a4a87954230ec6238c45188605c48c24a09950e133c26480fd06d60dbc1b089f5267a51245af91450b6a16dc3b782d10d2e1c3c31286e707d6108c885944b29d22822543c4cf01fa0dac1b089f5267a51245af85e90fd22a1c3a594e9187d2a1e5e094e907fe57bc5438c4d190a46d46414bc197822cea543ca87179e078c5594a87890a1c645438b3917992f065508c47188a4c046214b5f837652aa4fac36b06de0d8426784c913ea237250ad4bd179d27d6180944b0c0e585450484ff2645237e0f78a1481fb0dbc1b580fd11bb23744fa8a8691bb23744fa89c291bb07a49ad438597820e1461e40fda6fe0dac1b083ed18ba03f45508aa502062aca07ec3ed06d64dfc62e836f06c2133c2648a0901fa07bc59f8b4d0207446ca0d40fda57a237446f8a1513ba282c35b848116be426c83d86cf0382512c07e810322ea3dd29bfc30106d60dbc9bf89f593ea07a40f189dc93eb27d40f78b20a6ff270c1808a8726b70794537532395664bd650a81ef16992abe55584dd155d4a8e1d1821f01194a663cc86068f7f464422087bea52f11ec83b5295a8124a3eaa688bea51b15bc2ec528b8b9e4cca942d22924f3466436a527590b23412933c71924a31f144ae5167a2ce3a12915c5730c0d48362f792058e721c6449251fb8ae21b6a0dac2ad1a160aac0da85eaa3df51e451782aaa3db0aac4dc82aca3cb16ec94a48bda80222f4a984921895224828e3c0a5021545f653986b914fd44b615e82bf1b9541e630c93c48f9f078c5b145d98bb2176c3e78526a0d3179494b86029b3315dca454bef863a053a24bd3390305084e7398e55081639ba0ddc213092e06ec41a8bee977b001c55743038e9a1d3c3fe9322842736645de830317de125c0dd87950e6e41a499e931315ca084c570506983c64cf46738bf6977b125c7968497198e2a322d6c5ad1779379e83d8de720d1419610182050661404e008922e9e5b078c0f289c89bcf102c8084cc783de27e2181c497060617a46f38adf03c6331c5f84de79e5a379a7f0d33d03053cb61e883f69bcf125c0dd8bef08820c0c3a687450bd2379c7968dbb1b7a3e160b9816d16113cb60c187450e9e171c7458e2f8f921a7265cc0131971379e6f28abd15da07bc5224de5a72a07bc6f1c1e5152537869a0900e9bb707940028a3897df)))) (q (q (ReplayFast.packedGroup 6 0xfa42fa85ab15321f5c58a8e9719091f5e2fe850d0ac21f5c58e87410d6a5194440c8cb119e21f443395028faf30e4619947915e611743eb8ad48b570ea41f485ab2c951b96314862f0d9916ae3cb8e970b56337c5fb45ab8f2e3a5c5fb87970dca095c61c86a924ae219443f91bf0b5506e6561830107520fa42fa81b915fe2c6c58e81a908821efc2fd930d15e622e40cc84950f96077c9498ad5020a220458a41b995860c0460081b91ade35648978d9683730ea41f48ce92c961ce42fd83a907d217d47f28cf31ad61c6444081b924e133ce1d483e9035217ec2fa87bf1102355a674c3011ae2356c2208ca098032b0c18083a907d21fa40d281ef0faa3f94a788ce91ade30046cb4ce98bea32942fd8ccf110235aa667c5f5088217ec98688b90f964a4c4408d06994b364c9e78d0e98033f9466f8d9095872b0c58d8aff08820ea41f4930d117e21fc60091bf15e530065618a9915fe2c6c22083a907d24c3445c87cb2906211c58e4ac383c63094605844107520fa45618c0119431c7491d4bf783c6308a5bfc1a70352302a561c1e3108e2fda528c48128a117562f285e7084d16ae0f18c00841f06ec1074527816a149a2a0c0d91ee50ea62ea83a90a822f7c6898b332c962a622a0c3a926162b0c2a092cf176a2edc3998a5122cd15062ea83a926162b0c5bf90bb1c1616dc06c8e8b0c061f542b985410b564b3c39c8b5f03de2c525bfd2cf184e309439988a710fe1f2c4ae8e852b26308a561c5d507524c2c2038bf68bab17546898c848bab0ea498585d5176a2edc38c8a511d0a233443f9149237e2dfc1f68b8c94a31aa435a955f175d17561d4930b14a2078c58d8af30baa2c72528c3a92616078c58d8b1d0e721c646508d8a8aeb49446b543a987522bfc5cc85751a26592a2bac3a915fe2e646b785751a820fb40c18d1f0e1a4db493245758e3a46fc45387cb03de1f5498987951ae2506c914857519e522c69d3895c907f03d4118454183de2c6a20ac5650da90ea620a8541075222c46528ac30faa4c4c68987951b1a365c52892cf107d2b0e56181ef06022c72652c8b1082a15041d487710e8232943ea8e8b1a2616dc6678ce923224c3c9178af2999f232c466865510fe29446ae8732994b1d040f79230916315044588ca515861f5498987950dca2c72652c30128a6592c58e48b18a8210541d4877111621f546899453235a2fde8ab83ed17ed22c64588ac3a18607bc54c48b18e8210f40d48199092a077c06c8719116207bc56a810516be2c521d4cac3075232948978ccf0f2a593291fd3130fa90ea60c484410752333c3ca961321190ea6b3081890ee2110424a81ef0faa53c47f28a170d9e0ea494b45418a8246dc5db83010f2a2ccc9898c85a1861f522a0c41516ba15046428b3321861f549898f5f8f2a46b45db4c858602066424a87e9176e077c0d287410e3203644588b6f29e204143ea8baf16bf1ad44d84541886e1502429d61925251cf61a5873c882b10544298795000e5124339931325463d7c74a4853882a211e1f68b5e882b211c20a8bb7163a356c38e8007190a43043718d92882b211c20a83ff247e46dc0f787d506de15e47c19313099648bc06581550a5603d48f18853019948fe3a09231abda2bca917d1b703c644bc60051b7a25e2e32423c3ed08291d0e2b894c4882b1054a2445ab83de2c7220ac5ab26261e5c0c185ab108e0dbc0658d8d0e1a1d0ca29857902b2055403091570356001c045804705c23cf4146837d082a209446591b703c646b458e51b7a9062eda8abd1571665211e5bf8ae528a64c422d5c7d50b561a6c3a18846a18707a40f28a80908f001c339808d1ebe39e23a1c43908762ed22d5cb7f03de2b922a0c3ed16fd109623d94c4881b4af408081de87ab0dfc21290c3081a0f542eb87430b56211c2a051358bca14ea674d191252633a284dc10522693e9e24c84d09b1b1d0439f8d969b170fb45724d89888210cc6c145758d521ad42ba8d6a8e2703943894d77880e30526b4c6b717d135463a5849f070e199c21182a72b452d5e28786c716ae575a697c6990c6d033606694469a070e1c3a88fa6998703148db4c778b82462a60ec29b2af92eae60581e315fd2c3e58e8a2f15fd0fa61f48b0e8f471f1442043e998ee0fa43ca926087d336349078d7707d2362c5d591b51a5e1e8c1f68d508f47363458787a3183a330c23b84811ad2340c8f9964a99870fa46c58cc31b1931de58792610c0e1e8c60e8b0f18ee340c24e944b01ea362263bc7a3183a0c046c68b0f2136382ca258d69092a4a4c6a888cd255e393c63b509b8f4630741808d8d0d6e0b8cb0a922f1ad2101c2478d510902426a917c7a3183a0c046c686b705c65854587929308f6233484d8e4f092a35449578c77acba34bc1f98c769b1351dc3ea47a3a4622c3a2eac7390b961e8a1f4d471183a48bc6bb8797161e063491f8d8d0bf651ec3ea8e971b121ad42b284f50e32257443d85d507d151c691f8d8d0e3251eca3887d4a8f72c3ca3bc1ef175551c67f292511b1148fe587923f24c335dc0f88baaa47f2c3c1808c1d2463078c5d551e5836212a491891e521a548be0f38baaa41f2eac0f88b0ea18307bc0f187d51fca309a743d4b521551b960f18c268dc715941e2945c8523171cac386e505221b8c7434291a67a) (q (ReplayFast.packedGroup 6 0x2b541a4872515fe10cc8e2487d83ce2a649598b1d23862bfc8f988d48e4b06c43a58791095245348f290d30b6a16ec392935923ed218e2c985410b3a2bcc0f38a9910de2c740f987d51fca53c458a8ad50b4b1594562459d83e2164e070859316121504b258d4b0e3a063c2d2859d1b0a078c60a8fe519e235f22cec71d0f22468c399856b1c22383445390ab0b3a15dc27a8d7c8b4b16941f447ed8f22181a2d2c1e3182a3f949898d7d0f22499c6c245938b26038458485411ac607bc0f187d5182a53c467d886f1f5236122c0c7410bf616922bad1210b6e3a2a2a0c5750a8203842c08b1b15e6112c38e81e715321fb457f81f30faa47cc56a834908ce47123f6cb1b03ce2a6438e844b08be07cc3ea87a3098e0d2456a87ed0f322c7498987bf241d1fb67f28b15096203d441f81df03ba0fa42e185e91bba1e3a2c0c1f10aeb038458485411a96360c2ba8d850e72160467d848129b116060708d4b2c96078c60a912f23e6358a2bac0e10a822c242c085752c96029e25481b10ea24be489088f90b6e16f474580a68aeb03842ba458181c2360c6a58b091ac636240f781e30faa30547f28d7d0b0233ec3d5c6b90b5717e438e85650e6613d44538df112d21eaa2c0c4b1107e32841f4454181c215042c087ed01c215042c087710f3216ac0f881e7080e2a622d5c1f115fe505c4658655281207cc91f83e88b031dc43cc8b091b0616ac2c08d628b57078c60a85ab2c951bee2b8895d23961cf22d5c1a929e23f949898ccf07d115062d585410fda101ca5486fa8b5715042c9c0e116121606b2580051aed15d62ba8c148a83038443180e10b26150446a80e10b2615042c081f1163916060708d890b0216ac0708581095e06646c4930d29e23f9445c81df12d203640f88ad51ee62c522c0c1f103ce2a622a0cd891612360c6c2930d117225a40f787d50b0230540cc84af29e23f940ef8cfb0a8235f22c9c0e10b26218e57f81f11ac5212e1a495a68fdb07c458d473d80f646aa2d5d4f11fca3434ad28d908b270fa407085931b0a1e640f9923e8b27164c2d587d503e61f5407081ef16111cee27a873c8b9312bc0cc8727157a58840ef85e30bd215448dd85ff0b8916ae07083e90b5636242bc85c90e76118437d84af20e51cee37d94f103e22b522e4c5c905c6118437d84af1fca588433e86cd0cb241d237dc1f1153117262e494f11fca159468345c997d250ac2b28c228b5726944d38c150af23f940cc8abd095e58846be85e703be478c35484f50aca036406495590a760ceca09459383ca1f5407080048b0352a42bac1e31611145e92c81c888270d1482c43a9936e22e446088231136104c36a82eb0db906e624d961681c306e40708301176e0ea41f485171c16101c06c8b8d0e3e15d45b786b72836120446786fb11362ebc7f285808aeb038428b83a923e6164a28bc1b901c20c045db83a907d22e6428b8b6f0d6e4a4c4678867113615d42c0d5bd0fa915d60dc80e106022edc1d483e91fca17245d7451783722e640dc80e106022edc1d483e9236e337c96591d481c306e45998c8501c21e5c0dc8a811666063474b8baf0a2e2e645178e37176e1bb4477895c8a2f0ea41f484e119be2dbca3c8bb681c306e459980e1190906ae2f285e7258103860dc83a901c22e64599887d03722ed40dc8425176e0ea41f48a81031a15ac0d58b6f0d6e49e43f641ab87520fa40dc856b084a2edc246871919e24a145d786a90aee03e46cc833502aa3e8c28b829b01a903860dc8b33190a06e459983a907d206e42b58bb501c22ebc2bb8f5f1d0d038627a83a907d214342b581b9150206ac39f85f3031a24fc49d8007169201fca2e884d0e7616644b4926d109600fc26f8bd90afe160435686b301c113fe008961e83730ea41f485750faa02c40dc84ff080e2f7c0d883010bea15bc2d58b1b163a2bcc39c871f24e22c549818ad506961adc240946b0db116ae2ba964a8b27123c86285b703624c0c2bd86028aeb06e427f8e0b01b2101c0d8830107520fa47f285930aea2c745798b1514a22b522bac3a9037213fc0d8859306023f943678863091e43140c58e0b080e0fa42d58007274615d46838c7d192a355a27fc9d509fe1e5c1d483e903722a641ff8b0f190a3a5c47d8b1519a22b524eac4ff03720ea41f4964b0f2e28bc74b961b0aba23ec43181e32876308a431d263262913fe0dc83a909fe2a64b248a9910c62b541f48b1b0bea275458e87390fda232c46686551c9e1d8c2288ae507da2bcc9238bbc93ab109443ec36f0d45218e58d8369084a2c7439c8a99236a5364572848307da2bca212c795084913feb2581b907520fa427f879503c630946138719037a15ac9428c230d5235a42bb80f91b3241a424683691f46055419a85df053636822d5d0c1194915d638c8cf089ff06e41d483e92616078c6128c27037a15ac61185771d0d06f62b081bc884b124426841b9837216ac180842515fe35c438c964b1fca15d2212d61b0aba1e5c18083a907d213fc58e8cdf162a3f943ea87d7084a2b523ebc499020a512a27fc1a907520fa42fa964b228a16dc3cb83011fca4c3c36787d71b26341c23d84ff225e12546ab47d7ac3615743cb85f90a1a1f5c3a086b51c2621f443188cb13a91f5e3cb8d0f0d72584c85745ab83722dfc5d587970752) (ReplayFast.packedGroup 6 0x274c27a953b12b9209e1ea806d0b3e05f42e387050b36209c6ab8e8b2501209e03683d50e0a171c2cd859f02fa3284940450380da0f542818d8d104d140e2e3806d07aa1c142cd84db242207cc35389d90aba15dcac39627163213d44648ad90a0653c487b92c9115e1cca6c6ce871b2532860d88e2098ef4afc21443d583e20f546ab8c770b8e079c353855d0aee55344ae8a9698ef01b42e3911f07aa209e0f38a9c87ab31dc03685c707aa2b842b58ca11fca2b8c88f84f50a1a23245749445159247cc56e43d598ee32841ea84458d4e15747f285c72a9a2b14466895d282e2bf48f98ad287ab01b42e386a70aba447c7f284452c4e2c64aa68f5f1192210441388650d662b648f994f116064b2457b873308be229c8e9943f22f20f52650c06d0b8e447c63b85c7194207cc353855d0af6553456288cd138e505c08291f1139931de63b85c71d16355a63bc06d03e6561c0f88c768a7f159427a8bd9227214fa63bc4bd0fca276443783f68fcb1c6439988a710fe1f2c4ae9417284a274c4e689c70ae6143c63b476380f605ee03e8aa680db01b499e817b097a1e643b18005100a1c9c2e385830332365c2e2406da952112c353855d0b8e36343b18e8b0fca3634a54806d03e22a426c6c17b267a1a9c25e85c90f311e9e2b087a68a9317ccb3741778bbe152201fc03f02ed36162a9932e8fbf1864976442f885e1f7a568c49915a10e9e1d392f0961f1d4458742578f22095a4d1c13b134534c616d962a994717c4a7b4ba381c22e8a64acd31238114a62f98528940f30c45034ae58bde55120bbc63b02ed2b46a788ca293ab080cb2949118abe49ca484c171254905ee484806d097a05ec0028ae50d4e561c2ae88050b8e24443f2c1f10fca2a52488c1f11b0905ee48481f303e205ea2e8c45f0ba124260f889090d4e1d8c2bb800b097a4cf43cc958700da15742e38af511aa24445808b112a9a2c5c22f88411192474c56b8d8b1561242625e933d0d4e1d8c3cc958700da15742e3844b03e227540f8844b0bee1a9c2bb800b2b0e15742e3871d192a553422f8841117e131c8e99409069224245688d8b1555325657e8d8d15f527565758aef0fcb4a3c986476383e6325403681f313aa1a9c2ae85c70bee07c44e6954d0e7e10b645f876282f7275ca5489c080db4cf4036840702f6561c3538577097a00143cc95490d5207c454a8f5f152d05ee036840703e63fc4036840703e652a40bd406d885a01b43f24ff19406078c4eb49a59ed606fc77e442d80da112ca5485f703e61a9c2ae842d03e22a3c54a89a50e3a15dc54b8d8d8e6614346c688a8885b52a42bc817b83e22702036d33d0b0612f4036885d0f3101b699e86a70b8e55742bc879900da1d440d8840702f6448425481dd2172065c8e3842c82f7160c42e840702f53e8e85e95769eeb371414d838d1a3e0cd2719c1b322664c841218336823304647194d8583ce2a425f4d10919c101b65f484a903621d442c1806d231205ec6c24f5f8ac2171c7f892569e4712c41814e878f22485c3828e598a665002710c74b0b061c14338c459280112fe45684be80db160c0d887510bd6144428984a9244e19c42e38e11115a00b48c5806d21ea4d74383c70709c905ee25281b10ea219c491384a50362171c2c187511c4217ac7088513115a494c0bd8e5890bb06c442e4e59871a05a2710d0b91c41231607a8d6b118938863a884a7084d384e321866a9c2305f4ae14e0da6761b9c8aa91689bbb15e42c1850f231254940d98cc32a8244ca6cbc4af033258842a881de9b271c14a00859f02fa4a026c8c72929c90c0e18191769b1b216432a85212a461d7a6c5c4b106ce23126c4c5731a69300614d8c008c2f1ae430b488d911a1ff4aeb4d85ac1e433a63bc4a5020a31dc2aa44bf8362129491384be9afb2c5c5888d7788d64df26b8c5830f9244aa6b7c555001535ae1018205065d35a634993f49ab744a434f4d598b6e07626abc1f1134914162af85049a97002c9904d41a9de13748404d1f81e24c84a2d82252b19343e0f989c8976f162c5db4d0d8da63b62604c4dd1811341e0f88b1e99e707c44e64ce98ad21ad4a0a8a1499a315cc287807104a613dc3319200999f15cc9004ca584360a6cb114ca183e6276264ac1f113ad21260828848990b07cc0f889d898fb06c425290d4933b05cc4ce47e389561f8a610d2e51841165696b8594984f13d42af896923f9309634c939698471d1434a876f0d1e543c8e44c01a32a52225fbc70d1cb12fa625787270332567c1c38be92afe21a2389c5650e252fa60cc8d0323192ef61568013045d2ede0b98cda975712c417392bd00164d6a173c4b105ce04142e181de96ff16d42db8e20963b4f4481f4b1b9c8e1a448a948399e4620e47f94b1589620cd2587c4a9036210b2579c5bd2179151636885451ee923ee31288fa8ffb1b1c00587fc95cb10cc2258c0c95ab4a0c0864ac3953607944eb49a583e62692528c1f103e6275a4eac4330896294a4d2c1e7138124ee233830491f718ac36648ef8aca517246ac43308962c02440c5b1231117ee28685610bea1adc2fd81a925261d0444045678d72037c2b3487d8ac23d02431c5c90c05167607780728b2712a497c4541a7820a2a081c5410b26218c2ce871d03ce2a6443e8ad508ce23540818b1c91ab))) (q (ReplayFast.packedGroup 6 0x27462b2899d8e3e1ad427a9240906f0bf4036951b0206060ca2f870d02de3dba1ccc1ef14710bf617e875907320622414c5710e322d7c4ae84f51e82472c08f85068fd355347d4895d1ac118564bb86b91ebd0e661cc86150f2e0d847d387e927da320a3f4c79706c24f8a30ac39900da2c3454990d70c2a27423f1d2771611185603694f1139e435c57c87410e32475406c810515a50e66036839915261e5c54e8a8b0d6e423c64c908c87330e643cb914517be171c07081831ee22edc4ce81731f522b721ccc06d159e2c3438c839915f2446c94f4399880e0fda17ec2fd14462b1c8da8ab685fb1fa41cc82fd105218545488a9b106a2a3230ac36129e247543f18105034a20dc20680e103061c3430a85f115ce275c0b992b9232e3d7443a812d27dd18562fb87390c2a2b8ca8988b90f9648ca206d1d5020a002c24992bd03320d842e38cd92686103487190ed26563454170898b063a309439183ea906f3414574482980da2c2c0368af915be079c28bc8c32342465c41444878ade4a3428b42fd8732101c54d8a9d151a1c6439c849f0536108c1c983ff07a20b8c0368c850dea121c14a8837117244643e5877305fa37821ccc39915b62352578cbed01c12b6e6418ca1194e17dc39c8af101c2544c30a88b915b64ad456e4ca796022bd46558ae695e3126495e93430dda4c9439c829511721f2c3b986a913022bc48c891b515b92bc69198af09303126498181051301328658f8b0315d217dc9648eba91ab01b4a8d945f0f3255a214ac5f705290e6614d88d5035612342118399151e2a7438f8a8d217249dc0704399a3660e62569cb5f160d23560368b0d15da1c7c56f92771053546c58447e9905233cc03688d515be2a345648add15d22b9c3f4847b035a2b4c68383f491ab33cc6508ca70fd206b468288d516022b5c3a0847b23a2232c46690e110fe465c07093430dda1cd2683c6ed26860382682cb1f106a2c0a650c06d15f22c2c5678ca1161933ce6798407151933ce2038ca795362a7454585f70dea0a5445c87cb0d6e3a1246ac5f70dea5042414c8d510522742641ca8f153a2a346558a90905320a46418aeb15962b6c57a8ca188f6321637a83f4990732145648add19062b9c3df8ad307ea2b8407086ed0e863282642ccab243e2c04566848107e92b4e56e8caf15cd20a658f8ad915ee2c0c57485f7035211cc37a882893a301b457c8adf15da32ac58648d593a22b4c46a4417882e0382569c48f217646cc5698b1985225122569cad316322bd456b89d709020d2c83d84cf20652c66a2485f70b6e2b4c99c86ed28212b4e58f947315d10fd62fb83f4952b4e247b948d595362a3c54e8a8d11aa2a2a528c0b118d527460368b0b15be2b3c5768b0d11ab17dc37a84812806493a41fc71d031e119c1ec4805a716054a321c7190b964aaa291c00b01ee3e22012c025269910ce321866c83e7004c71041e78bee4602036c1e700d907c62f885f507d101b6402806d020610cc0f9871903e21ccc38c88a7115221fc3e5885912ba509454b8a8b0aee03e430185b323ea155454a850b0ad6148a402c43303e6355a291c4dd1a0907ce38c81f31fca07c42918733114e21fc3e5895d282e2bf23f2c5651e81148e7f2871923e61ccc38c88a710fe1f2c4ae942515a5112e43f895c83e701b4081844b11aa07cc0f88d8d0e321fbc4e5846b0fca1ccca6c89d11152175c2b584dd24e910ce03681030a46112c21988050f22468c0f89313152a1374a7790a2900b365c219c52308962014219883f0f22468c846483f88663f94225806d020617c40f88b190aca13d441f9627295a4c6241fcfe5163215942bc883f29e21b3c56c86b9210920fe3ac8af72592117c39988b30d362114a1f8188900b148c7f2844b100a1e445ee92b3262607c45668afd11922bea402c80503e22c0a402c52323e63f94402962703e22b644648b18900b148c8f98fe51d1616dca0580d903e22b646538b188a47148c64281f3107e20140f8844b2566270241fc44b10de355a402c805086607cc0f889c72ae6272c2309546900b07cc679452383e207cc2258d5717ba2762225c1e70a462014291883f14a247cc0f88fe500da040c2258771097a2c5c58081a90e82505c4659395162233d62bc9298930b1bcc2ca48d583e22614687483f8a46294441f844b0ee212f43cc88d503e22a6c7f28407162e4c4c58085fb162123562258771097a1e640f88a9b15ea3f949898d7c907f07c456b4523889601b429181028f5b117c281d1bf0f5a474a225c1e7089620145288d0711aa112c2818fe5096203d441f81dd03be06942e181f1162e2c442fc8cf491ab2944683844b11aa07c454d8ad71fca06642579621162e077c354884b81b2212a46acff1089607c458088d515ae2bd422f871d06924712528c44b14a1341e2258d069eeb0d8c7ba4ff383824b627f8c1e7089607cc0f88b1f13ae2a6c8f98fe50aea2b5c58b88c916213a1e2b286dc8897112c28186f32ad61cd2710c51324a91cee2b4873a9b2f07c454e498580da209e5f681028a0701b408144458692509423791d687ab25a43e5898480db07c403683d50e0a140c41381e703e61a9c2ae8ca1088a355c5488a950aee06a42fa8581152d111628181f3104e11146c6d1c313993286353855d0b8e166c26d8e8b2aba) (q (ReplayFast.packedGroup 6 0x2c4243429580da378c4e7416d82da3f8417e816d052a3dc40b7933d00da282469442fd82da14a414a416d881a0a5417e816d07320acc29a806d0f2e34b438c876b0eda54c469485f102de17643ce8f670bf602b46df8613034a07243e287cc8bb305bc159806d1d5e02d469285790d1e3da42ec8f5505860ae43698f6b1e7e3d347b68ccb100917660b78dbf056617647a682bd2c523cfa2ecc06d292606d48f987d0873305b4206829500da1e5c1cc45958a2243f472b85d48a6b14d40c1416d852a103417e85950206060c0b6876d130916561598a670a6b171c2c1876b0eda1f24a00934302c211643b4440d8b2a235414a840d14120bf414882b3242e2fa47dc85351972488478182bd0bb24044a00868310c114d6159921728321764781853501a5176605780b50a6628ea24ac49509a1165614a840d0a5305b47f08f70881b0bf414a8799081a0a440c180e10e1a05bc7b781e3239a3f9429494f126a514a63678f6d0de63442206c7990fc6103407085f102de07bc2ca440d8fc624940b5840d0d4e15740f78a3f147617dc05a85290bb110363f1879903c610345694925856634123f1c16d124a060c3f180e10e1a261637b8f6e8fc71f8c492c2b30d461a9c72c82b319e51f8e0c1816d00da36f2206c2b30b8e557420647d183c62fc22cacab51482165451f477383c647321fac7c91ab50f568da8a0287a71874886429587a60bf41fa82950ee61e5c1ea87d1280a2b846a080e08fa30f546898f2c8ee70a544928c83052207948da89d6852b0a543cb8773151a1c645ef9145280a586c56e85b70306442c7b88ac9037e4c3c3eb8f030a6e15ea3b9c29507ab501458c4295852a03842f88c83240a2b9a14ac2b30d460a442e3829515ce272439c955d10522b8a14ac2910b8e1dcc4eb86f5052a557445c83d513a51dce15985c705220d4caae95550ee61036679840c8ee73d0454b43f595b60f4c1fa82fc8bf7137469245179f6a3bfc15e900c87eb01b45498adf0e321f8c1fa806d0d4e157428b8fe52b0e2c1ca668b048a2f01b42e386050566334c56f89cf0bf602bc1a98ebf1dc6145c3b687c927ca4cec78083ad1d79145eaae85168ed344a435045fb8b8e31449a487692685145e3f28b0687eb01b456f8b0b0bee1ce437a85170ec10f4e17e83d315d20fd43b98ae907ea2c7c4c28cc887a72ba417e85fb07a61f4407081730be22c0c8cb81a914b621d486f8b1f0fa62c4c0e48d13015e27623e8c3d30522171c2fd82b3160627648a280af163e1bd43e8816b1a0b54c4679d4b110c117662ec933e9993038437c81732ae2122445f94748bf70f4c2fd8b1f0dea50d4a3a45fb97be2a721e9c06d16190bf617e81e305fa0f4c3ac818915b61e5c6648cf31a0a50140c184171ee22b7423e907b0926336c0f289c91a263a5c57085fb15c534163cb8ae9130a105a679ccc90f2e122c71b907b0d2e501420b870f15d21b9c2428dc51591332690e87738f2e1dca642c5831f452b6e036800503ca273a1e9c2fd07a62b6a58cca9f01c1185646380e087a718541e9892595ce17dc39c8719163224940704b1985223cb21e9c6151632288c2fb87390dea1d8446191a1232e038414883d29633079458c8c8381c21c340c1817325723dba58cc5c70522275c642845d08fa121424189cd138e272c14d842307264d0499d4adb95d20bf430a8b1f03ca27641488ada930b0a440f289d88c2b18543f4c06d1bb5185603683f50f3237442fb933d020605cc4c243f580da4ec217ec2fd07ea18543cb940514111dcea0284168c2b0bf4036861517e234b43b98fe524ce349a3b9c06d0731185617e806d0c2a30646418b1900da1c642e3873310fe2574a338c128c2b209c03683f70b8e101c6648fe529e2561c353855d0c2a01b465387190fd21d046ca87728fd31fa46774cc980da0d741fb83fd080e01b40f78a5f149a1c643a0873329b23ea4453887f08ba28b43e5895d06be32f452c86a92135331e03d807f141d0d561aa8e8d075a39c2655c5f50b0315842c04ca78d6e1ad467c4ca1abba358230acd810c2a33fa58ccb191829320e03681ef13fd31de27a8df0906f1ad42d543f585fa0fd441b4bf7a1d231da445c8cd1c9e222a504c0e1030605bc7b843f587ea28245fc8bfb0bee2fdc569c291198d28261fa8a0918522c64070829103de280a504cadb07ea0a448da81ef14090fd650483f51a7a48742038d210e8212540cc81df01b207bc51f8fe529e234d49098cdc885b11ec3a1440d852254c49a18cb92026064c66492bc87eb17dc504842d080e07bc1fa80e102de261452d8d2287eb125495e840705224d0c50c8a41146e1bb41fa840d08f6289a216ca0915a617dc2168bf781c205bc4c2442d8e72171c353855d2a9a10b2569cd1b16720384148915894132b4c5048a2295e30a6c8e34a0983de28245788bf701c22c6638c902895e329ac1488af094132c64a2485c705221a9c524855d1956294caa6848f036246cc4668a0928360a6c5184b1994d6357493b8b1897ef125495e8407052210349a18a5314621bb43a086b726652d7e5248cab14a52b4e0f78ad296330a440704ad395a6101c8da8adb0b8e0a443538a550aba4a3c0f34ad3a36a17dc5698b1925be3aec52a4ad38bee46cc5698adb81c2060c5fb4ad385224d0c96f86ed2305) (ReplayFast.packedGroup 6 0x215c0054c27a53a456a3b2c5f30ec91ac62f986b08a431c742904b7f83de2b7a486c4b10d8e041461b489d8b16512242bc6c71d1917b626e85ed1139158e2588b7f0c09153e0c7871d0a9d047626e80b1121a158c08e8c2710ad35f603e8d7c9bcb078c60b487780da3792290c50d09ea157c43b88570a41046608c8e28a4eb1ce43a08b9a9057162c036816f1055227627a889ca4e71c644844327864e489a936c719288549960f48b22a4c7072c46a52618af6181a92cc5c71b0535fe5d8806d1afd305e60b806d166943462568302981f1bcc2f792ad21a24c7211ecc0f0479493e39c8828a46f1aa42d54cb7a46e32da033c06721e1451e2f79146a477171c455923b010d4906032808aa47f1b1499b523b80c6019c87a52318e32242437b928a9307171c4c148b18aca22c28e9c6f323a5459e0e59166a2ef2df43f28b829e832cdc7a08b30982b137478743e787ce46fa4cfc06d22ed24d64cf806d12692cce60a806d166548be0368b2aa44f293403689e693ff27fc03689daa43f07bc58f521393e607a459b4a3b9b8e28ea88cc005178930a60f18c289c2b2be48c88aec90b7216c4774ac3aaba2c1a51dcac315051a1651d91188247048c96a8684824704cc091812d1c29398e23e847b17cd329e30d932c8f3f329c3cf41a380fe068a70ece63025a04cc70e4e639dca049c731520f82960dda902c005182126ce57c847715d908f611e93a11a9d0fd62c183f4847b26cc11e51fda4ce2e823b0c5cd0ec147de35c8cf69baf375c58551e9a7164be28f2c5f92add475e0f78af8a3a74ff461751d1800a2cb28e6c6f32c49472695e935aa38f38442bd51c59d0a1aa44c048538e82214a8e0c5792be508f611e8bfea36f30ec25390652bae1c84612518180da0d441a48b4e9ad712c407a91811ad6031c87247a781b21e9a439c71d10e5468635a8a7ea32f01b44f681ed16614656036835706b627728c1c06d03d62c928bbd177166d2bfea0f8afe9ccb15c403d800106ee39928c0c0f52b3545de0f689f2a2cf01b425e80051111456644c86dc864f119419351578fca2db28aad155150524362f691e8825f2434732812f1c3145560fa89f0a28f17cc1f44f6780da3d9a098c1250262385269dc6ed2a6234ea74ec12b1d39450e8968a5ca27f1214969513988e22c92896cb0b03de2e92895c103174544662f79512a21b01b40c494a916453f6e7ed9082a217193416f86a4a183431c8604bbd8d060b543268bbc9e433c8415e8f1e99b7442c70d4bb799b62edc0b88a72a053401c7a6858f201d1e163c29028952f2a5c0a7510b9caa0af47205101a0160af47d942ed9ed6163c84542e585ca0bb480250ed85723bea6b7c4d709b235ba77cc6831df2526a86fc5c10cd10aae24584930555435620e83369e03372c6f482c31b613be63a581b49d5f3abc77c858f1e01430e01a912d1b61430601290c901a542fe7d98efd057a402a7b8cfad200a0af477b4dbd8a6e36f2656cf71195a3f3258dc697163520e69d193a505d30ba441c4e519ca240e284dc01127b116fe2e185bea0d3027c1699100a05317ac20e80a90da13fc6516806d13c1229603188a49fbf0acc0674f71995a3dc47cd4e2d9c5a3a7c08e8e1a905720ac56f40718a1e01c2129c4eb09d2004430c82529fb741fc2808e789c5b045c0938e2c9f6b3ecc73c825d1fb53e8e00c8f8301a13dce5a58b71046e2e3a7b8c25d1cc13db603d8a849c770eec3754a978036004c04545d39c76174c54b4f6994822e927b3d4a913b53d7e99e870e9e670acc1554f2d915a0782781c4210dd20e82060cb2501b6278205ecccf0b664d62001c0bd00060302034c10900d244fa746c4ad294939c637980e09cb33f7c7eb858f1e8d0bc61788cc48c8f0a04323914280d301a408442f59bfe37d42c78dbe85d30bd417582e91e6539467d982611cf132b6656826104b6392a710c2791e1902fe15e80be9bc719f4168830d293606d43a5875112ea1a7a6f0c30d0d12378205fc039017d3786167929a9bb709fc7864dd1850219ca6dec14b05ba034a6cbc2b304f208ba6cac64d05b639426c6c9e113da1aec4f94d7d93ba01ec5374d5d93fe0d2c5f34d578a9643aa06ec0dd1501350623b907a9a6b03d4258944a9a371ad45cb471b8e362e9a688cd11285e2e742358b8486f70acc1bd4d1197262e9c23b8b869a1f34446878b6708be2d92688cb9316d211cc5c34a6794ce3444230846f173934465b3846516e5343e23084671709341e6838b6906b62782683c34b069227a2682cb190d6a1adc5b64cf380fe2832665c9cf00fa2aa2664d2d11695320e5d6855f1765037654292d11505036e06d80dd16d9302e59784dd166530266048c0a96332dcc35c8bb295b713745d64ad3857a3c0a55ac68329962a5e8b982b094cf2da45c9847b174d1be637c909094831bcc5d14a3b8de650d2504cb2d13d207a453d49278be63c9a444c889165a276c0fa8a6c911322244f481eb137d24964f986b713c123564f88b3503d22a0a402ca7d165e07a44f547e3a80214cc35347578c3a18ac34f468b8d161d5a3e6c92729911f16a788199217d1da60028c068bf701b42fa85f71af117660028c168a6b00145494529a75e30420e4c5f12ae221d424487d3117e07242ed9512890f17dc8a391908733171caae42fd8bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc61040dd81ba01bc1b784250522038407283ed03a21244614816f0be21c643b99244892303847a0930107ab078c5fd41d18e1a07445b88bb917021adc91841d18bde07441ea9273164d0f562f7871925a224249d641d183062dcc87c8d3b068a3d72072c06f0522038406e836f084a0a8407283d51852078c6018beb03a259721ead30103c621e460240e581ca2cd45c78f7316e22ee4241887303a3393c466941a81cb0a4407080e509220a4407087390de64b4465d8a1081cb2dcc59b8b91248e45e44538a0281bb01bc14880e106de109406e85f101ca0fb4206929f151a07445739127070305cc96641d181c23d041ea8ac881cb01bc1b784250522038448a806f06de109406e81a715362b5c58f8af52b1e11fc92393251042393c1c088cd03a203640728b170aee518c3548778953701bc1b7842501ba0a4407088c715b22bdc964892d13f345e445392ac81bb0a445368a73150a121406e43d5890a4b42037ca9b178207bc5e08a9b00de08e41f681e3140a0f544fc4bc1953601bc11c83ed19a207a459b8b35164e2c9437a8bc099a3278c4f989db13e244fc4f04a9b80de08e41f68a8b19a22a6c2064f4181c236360c1926a99a333440b64a9b83ca2a365468451153533464e4845113ad2a2e53a8a8314da29cc89f8a84922b2a7454589149993037453b8a6d08fe29ca54cca9913ad2c6655992d11561280e95892ac921f07a459b849196523c24592406f854201bc22e849109964cf4070890f111607bc265933d01c211740f28915953a4b4454d490f81ba0b3446888d503d24b4459b48d193e227944f08f0913e5222e50189d925a2275a332cb8125a22e0a166ccc9169901be998806f059a19941de82d108450b361dd82cd0845199603784cf267a038419d93310542199412893a51886521c1e7837d1116094411a935b2966093c008933d04a2310c30c93a519a213bc303890f0aba2c644688f408ccb4cdc03784cf267a038407e82a126161994445c6731a65199699e833b11aa199433994a727fd199633986070aba15cc36793671b1a45f40f48f4085a7454c916406fa6620a8416983c7254619cc037859711b901be128824f001219949af806f21e90b4e15088dd266e13443ca933105424d4c128824f27460024332806f21ea038493183bb08460b4c091888b1406245498c89f0a4c70944127806f0012199487a8c43079e0df4931934d03de07949788a9ca4c708d448a935b11a229b41ed8b2891a3498c46881e914ed4d6e4df83db13c94d4e1509331266e4d0a978c7190e66229c3e581ef25e14d364458a0382de078c50291851405222e4ec89d71396222c4e353438ce6165c1dd82d508454cde951933185420fe2997c61d07392a664e589d9138e1f5424092d09117222c24092d115314cb651880e1264f17bc905531993ca3c244f053098e324522905c719261123460c8848311a245ea445c191111645ea545ca8f09022a2a784d65d0902393c466920a942312145b2402388a2103200dc0270036004c0118a109b8f13fc9de952c845303c4990945b04525632672c237068a3fbc2678fd094630d8498c4753868a0d6451442a1800e171c8a282a086d717cc3ae42a1a14a001c1b5821f07e60fc485c842305360a849938a31217217540d8895123661d4c9a0934294630a4448a8a31165229dc0f489e49463235437a873919764b4c2408b24922b484c542436b800e50148528c31122a0dac10f83f307e2001c85c86a708460a6c14f82a1264e103422885c70b420a4467281ef0386371c85d92f914d628c452488ad2c2a1adc240932b1e11339654d8b1f15ea2b5c6728e0b0d6e1204b0a9044a64f171c2d08c310f2a48b43e49152922b245410f83f3000e078c0f2963b081a114414889d6a20f4cec8839338931755dc4c54f89820e3e2298cc29b105a0efc1de83bb0b4625e41704a119862284298ad3d50a754c4633e86c8a61b1c7495652f1951e506c54552ed985e2aea972c3590696310296bcef101a70acc06952cf880e2912965c49923914b065248caf14954afe0239584a5730c444ea4b5f96be28fc2208a3696bf11445af52b58382070c75b4b5f96be29aa8b4c5b50e4245a240ec33f10394aae21c8d64a54b2b742208ae6a53f2c7c2288ae8a53b12042398b02a5371204822529780da2be42208b0aa51b01b49c8528baa5e0f3a943c4a91f4547a60368453087a359240ecad71562275c40e8af49073221c41c48038696200a7d1c8f923d255f20e6c56103992ede2c58bb68f0b009c7d1432386461e122cac5130b29449e2c592b892d753444b5509b9ade4cc22f6c741224d157e2af85ec8f8b101c3e2419b833656ba079c0f3213500fe1d7803e88d301b42344b3381c22cca61fd5f7187d38ce8328e328ceb008c33a454d8a9a155a39ec5710e794a16318937e9a07128c6814101820a002c08047558eaa4a1a93ed4c91d71462e4e586438902190a672cad70696275a401c35915410cfe9d1824f032e462a182c367264d0696147874108c20cfc35b92931196233c412880319ca0c140d2927c952f57e415493cd152d0cf659b806d1831098e19e823704c549e62408aea9cc711947314acb88ee11ec5654d879b0e01b45dc50d1a9e2298c5b64e8d80fe098a61bc341069e3102587c207040a2c3c4c94857a1a2) (ReplayFast.packedGroup 6 0x25244f98b91129a2a140f491bf166e22bc96587f3044a4a4411a95be8867279c5cd8b9d170a12441ac91bf28de229c5cb83d78f9647121eac79509960fb403783d707aa10cc12c84fe886708ec23d8b6487ab09645c883d516e50936004824d08664fb422b449194f2279c0f48b2a88af3e9c99e84d101c21c3422e849b0cca115c5cd8b8f22de2cd222bc49108761be2219c009049a1e542078433177227c4541835903d251bc59a85a7176110ce004824d0f2a103c2e984330b5a148c21d86f52ad64c22219c5d308ae096438c869708761bd4607903d01c2438c2e3843320711a5e4f18a7503d22c9ca3791d5020a2df222bcb830876115a2e9ca7913ce2e741ac81e928de2cac2d38b968b5b0d644f9452386b2278a27fc673208512465ce8b8516ee49d437a8735114e1f2c742917b244a12363548b2b13022e5a17fca8b19a207a459a8b2516562c9c17f8b36849b01bc207848d207e083c126841317363ea45dc448d8f2a12345cd8bb91f522dc2246c06f04b2104c8ef445784b22e0c37a903d296e40e2209c413049a10ec7d48b8288272e745b38b7724ea1adc37a9332881f09641fc43e384762d9423d8b9087af09645b38b8507ab08ec1744391888209648f042ff88f64b4a174c2371f9e221c9d293a31fea411417f8f2485bf2e3c5c2843b16e9040644393a5274604047ff42a191a226fa126cb6716e210ec5b1423b847611cc2408b9c84772d9c23b8b728203416c17f8f2a80d3179c16f853a80130024080836f00d207de24581aa83731db4268406980d206e4376800902020dbc3a58a2f05420fe438283bf0792038441693170f2e344c74b84d1228a181c36786910b62174c170813f03ee07c42d682e90382317492241f794de2d1462e944280d306e4376800902020dbc089874b145e1d6415083ff056612f41fc83a30e0a0f2c1df83c9105a01a434d8e9709a2451430386730d2211742d885d305c205242cb8e51046a115c41887db1a6607dc95893b50e62447443942398826331485141b9801206e42658e36845315542ab84f7047506e6004810106de06ae3cb84d0820300243a5810107da06ac26484cf278a1a6c71b8d9d0e064f9421141ab82020fb4004874b05421e5c5ef869b1c6e452c1e583bf079203844168673254653bc46e95bf1ca2093c27f92b523622012080c0092662122c08084cf1c6e501434b82d10e1e0e4c2114101a662122c03484d080df0d141ac89e080d31e5c004c06f091a4dc40d5829b06c2108c114806f06c20a6c246842300d20eec17082a126e206e41f6800901360e3411c867d049a040408280cd29661b22126c2a111ba01bc246829b08460d840d59371049a08a62128f8304520e341dd8d1f1eea0b84ad0945b0cfa198ca9286c8845301bc1b08425091a0a6c7c1842326e20a849988ceb07220f8419790fb01e208a4990945b2b1a4e1495f91c0849b01bc246829b08460d8415081b900d20fb41c683bb05c2002404d808904720f5ca3e423985363004a4494b3019a0932034c239037201bc246829b08460d8415083f9080e33ac1f183e10d520cbc87d806901c20cfc1ea923125890f566148bb8867f2a0c58f8a9f15cd08e60dc806f06c20a6c9b8848d054208e420381b11c160fe43aa91b32606040406694b30d92300211cc1b900de123414d842306c20a8411c83ed19d60f8c1f086a9065e43ec034833f01c2246c9098f4107a90cfe070891b067d01a62c185c70d4e152c034433f950a4a7c206423980de06e415083f9047228c4070932d142207a40f78b3680130cd419786630cfa00249de86c921e213fa11cc2a107f24cb454e89d903ca2a120dcc06f091a0a6c1b0937105420c043a88795187606e411c922d0f16006c1fc800b0e421afc3fe8d2f1b8e103a037c06f217616dc70580d90602101c15083ff067e148c1488fe51d16038424885f10ee605bcb05881d188a321c62d8c7f18ba256a40ecc5d16711dce558920b1565148e037848f067e03f47058301080e0a841ff8523103a03842488913103a03844638772903b101c15083f9217616dc0d886a712ca14cc6b8477385420c0497a45239562270c5598aa1154a200c35b848125a2411407096150d4d0cfe03790bb0b6e459403790bb032e16dc8d9848f18620a84203833f06020fe43b9881d0522148ca2d8e8b23c60894a5f94a70b2e01141e78ea706fa2e3c7b983db150520763b9806f080e0a8424783011042207465f89090c8607bc5c749098c862922410ca6b243e2ee23b9c06f080e0a8424783f92176065c2db91b318620cfc70583010ee60a447f2852328b63a2c8f18225297e165c0a1804512a63a9c4848c828ee701bc20382a1091e0fe485d85b71c160cfc0d88821122a1dcc150806f091e382c203833f217616dc1fc8821060206c43018d710aba038450881ef16e60d0c95891a8942327cc96f8b388ee701bc85d85b70ee628441488e8b12112846150806f091e382c203833f217616dc1fc88210ee606c448acd71121303848a3920a90435574af893428ee701bc24782a1080e0cfc1808ad915ee19cc6724385a34e1cca06ed4fb162501be15083ff00de0dbc21280dd052203842488385179603840f188c7179d0e165588291070a0fb47a08aa2870b0a44070838516311246af782cc83a32fd49ee8bf281cb)) (q (ReplayFast.packedGroup 6 0x28340f78aa681bb03740038101280a0fc400480070d4e429410f83f3171e0b7c0bb86f5256255ac8a4410181ba001ca0280dd000e1a9c2e390a5043e0fcc1f880092172168466c8101041e05dc1bf92af177210ec37a92fb0e3a476c82f8b371d7622a411d85f3102a47245d6860f02d6570a0bbc58306021e540dd87890f1645a465c96090bd614b40bb420f86fe2a0c90c843b14da417c18093ba82032e6c4f38a790dea57a45ce81e925a64cd4595823b0d52260468d40dd80de00244ee8b410202037459f820f0f2e093646e80fd0929083e4238b4d0e320fb459e8b4b0e7e10ec37a861103d24c24969933501c23aec59088a708ba11ec35486a70b9a06644b481df167626042ae80d917b22d1a080c06f00122d0446e8301225e2d3206ecdd5167d01be107810100de037412f81ef0f2e0fb4004824d15d61d04a6c8acb08fa0d847d38a8e849b44bc3cb8259001219cc951824c84bf0024080806f07da083c06e825f0f2e0bfc89781e31f52174c24e937514510bfe004810100de0fb410780dd04be1e5c52181e30c8627f41c88a2a84bf273489789ca81bb0404037820f05fe07bc080806f041e0bfc12f8259280a19cc07092a300fa39e40e0869b01b90bfe12f83ed04b22764525818f25be586ca02855d0ce60384951807f199a1834532857314c1083e080879700de0fb400482ff041e0e041f1879707da07a489784ff165251bc7d48b8b0fae2d921f1cb850c8612445b3839186c23e9a1c0ca77225e29e2107c20f13cd0bfe080806f04be0fb412c800913e62e7454285ad00f219cc9518e6709920d841f18e8284bf1e5c1f68259186651e4b2a95e509920f24adf420fa25e2792037c20f02020964004806f099e0d84a02867301c2060c699825e84c305cc21c8f6a84bf0964046825f04c23e047d48bb684c327cc5c18a851eda05c471c425f811a279c126c7631d2901be080806f041e1e5c12c83f9280a1344339818307ca56fc9708bdb02d901be080825907f21e5c12c84d1092619cc0379058841f04043c9824c82030964004810104be13242678361041e0bfc1f68a3b060227541c8826103de2c7c57a8ad71596580a17fd33d049a0384174833f03de28fc21c841685d317c46908d730dee0e02107c10104be133c99e80e106c2002410783ed05fe0c04174841303de4b244c64413a5be2632174c43303de2c0c174927915990bfe8e682fe841f0964080825f041e00242678343267a03841eb840f9e8205bc8c28d22841f133c10743918722294a12fc1010012104c12f840f07da148c239469783c62fe4332c4390819148e1f6840d072210e40f792a488e728fc5298457887205b2207c25f0826040400482610722487c0f787412bda2bd21c8c1ef160109865358a49225e294a12fc4130202002412f83ed04c20d0c1c843d780462b721c8c3ed081a11440f78adc84bf040422b839108ae0024080825f081e3e9c1eb440f88ae04040f780090202104c12f840f08ae0f5c23984cb1202240c8e48615044a004c2e3866488e707bc58144578202104c12f84571f4e4cf426880e108ba222a22bc0090202104c12f840f08ae110426584730a46174c0808441241a03842e3896509aa44bc47291c900260894332ce111315174e89789fa8a47132c12c93d72ac511ce52588f111e6276438e8b39184e0384376953102fa078c8e48a0488af295439c8a430e3e46fca6c88a727ae1f2c4fe9229244a1aa44c08a4e84c30d0c51b845102d9097e08084130012097c1f68261068711040b64261881a114466a8d230e721c6435b90d884bf104c08082590012097c13084570882134422e897b267a0d0c41c80e11f9a07bc11b8caf15ed115e268845d267a03840f782e9a5a22c0a130c25f081e0964219844109a211744bd933d1072038454c816f258208dc7e68f47078e4d7c7c38261233e392a12fc40f09960ba4220825f08ae1d4c81981ef15962bda22bc1ef04b2200c8198acb253a2b6212fc44108ae097c2398a2908f6292a12fd03304be0d140709301146511ce23b84731465115e4ec918b138d0ba6265843305d207bc57542e9886607bc12c8acd1606200c24082e8886727345218a551e1228aa209c10108260c0451d441382020024219841284bf37cc12c85c729aa3f5412f92a31ce510ce39f84410f2a4cf434280e088270c0417fc2ff07af07bc0f28a9085ff27f40f189cc85432d9c53c84331739040600481010992133c1b083d7267a038412c82a105fe0fb429189d507c63f9c2e98b73046e2e4217fd33d04b21c340c18673011a3a547c0908d21620684209948485430bfc1f688d50542243c66443d786024cf40708259041e0fb424888d50de61cd4453917907ae115c5928b2914da08dc239887288af07a453b924714e50f5e4f089e5248e276a1eacf03079d093612c820f841e0fe2080c24d07da00241ea810109a2117424d845724ea5362080c3d5049a0fb412c800900de0f5c268845d12f64cf408080e11fa608dc5c885d3a5a23dca291ca7917362e745b384339e122e121ebc06f07aa0c0499e80e111aa0964379905d222a41621eac24d07da0024265879507aa10cc22b83d7225e2e3a1ebc3ed25620f5c89784ff86b227921ebc3ed09fe44bc4f2946f0e662e2c1eb88a689ff0fb412c84ff08fa11dc594445784b2) (q (ReplayFast.packedGroup 6 0x93619a80db81f2352a060c0c101b6037c59841298af6586a08fc9cd137e115c4e44107abb6041c56a4119aa96046408f81291d4908ee3ca840c84733cfc7d7858f1f6d08de2ea93150845087e8749133005a109c1cb8bf6841f278c5c1874316c5068e0d185c109f2439a0d1d0db0ab6179c79641778d6e4aa48cc922881fb5624aae40e595ae190c58f40dd8ea244cc214406f955e428a004c06f00120336148800680130334037829101c20dbc00480dd01ca05bc07e87970356344c74b81e302020c0424a849d02e2508c43587cb27ba3164a0d8c8082e331d463d8c570e822742080cbc721662f2207ec06f019a0024072836f01ba0a4407080fd03c60a44070816f020205c45438fe519ce4f7463f41718602339c5e64101ac160c045e340fd82de15e4065867302aa05640308ed117b63daa072c29101c203943cb8d1329de19cc8d88b4481cb0a440708b4b01ca507c5a240e596961cfc14880e126263a2c3ca85b70d0a0b345a695e308fa4c3c59040dd8522038453780dd0f2e344ca778aab155e3a5c3398aad20fe070485940dd94de0a4407080dd04be0bfa06ec29101c21e549898aab283e2ac2004c0cd00de0a44070836f00122d04553816f01ba4c4c2688c6103c62f0c1808fe5093a31a4b1a8c6281bb1e5c3ca8c67260231a2066c06f0522038407280dd01fa0fb42be829106de03343cb81ab1a26586c0b894ef08ba1574339810103c618341b781ab08ba344c0bb921b1aa905de03f8d13228a586c339855d0b6e1e5c74b836f0356002438e818f02ee34e47d38c1a820346c490d8b12819b04040b783ed06de083c67380cd03464b646a941a3831e068c10f40cd8af2032c0aa815900c23b440458225019a2f5c753421fa25e363a107c16f06021e5498981e319ce300c60f818f034504061f6836f02024b244c68af5225e2c7a080c2910f2a4c4c26886730936083c57a8b1115ae137411b834502023f42107c20f283e2bba107c71d13190406129904a81fb03741f680e500de0a44070857d01fa1e5c689961b1d2e53bc2ae8673020205c495881d123622e220e8c18f00fe34e48978bb282ef117425d897b0d9e1f8411b83dd22f2229c39886ed1d021a440ec82b127463f2c7f582eb1fa105c68a2961b0ce616c43cb83ed06de0024a3c87452bca59541e48ab50b2e05241704101a36229f207ec0fd06de04040b88b8f225e2ee20b8c36f01fa040414880e10bde1bcc39f93071405040614880e106021e5498984d10ce6126c0808b8f177e2cd47b9871d125a0d1474687f3103d040637985ef2b0208e207eca7715060a4407086f3256e1cd454288a90f2a4c4ca3f8a7c81bb0394037836f01fa03741fc88470522060c07081010f2e344c74b84950ce6078c13081d082030a44070816f03061c3408081711a7a1a5c7d494f119b905c667380e0820310e44c240fd81ba06a414880e10be20fe4423818301fa1e5c6898e970ce609845718ae90b022b8207ec343067d03761fc88470522060c07080fd0522038442381010f2e06ac6898e97092a53bc24983e50ce61b3c0bb817101b905de7ad8f791e920bc47be4101908e0a44070870d0ce604045c086f702e23dfa080c73f02021a14531843b01b9040639f86f30e6a1a14453843b0f962e0c4dd8b7c81fb29d437b8a850e8246b49998fa914da1ad486840e580de0a44070836f001203f41f6810107da0a441b78009041e1e5c0d58d131d2e53bc22e8673043e08ec0b781e301ca0f2c0bb8f5b068a1272072c7971d2e002c8a2961b0ce616dc2da85b306de06ac22e8d131d021dbc39b874701ca3e9c0ec86cf274604fc334852b218d0396a6c80e484772bac5818afb26fa2bf210fd4ef0be20fb42be8f632bca0f2c0bb816f043d083e1f68009041e0a84126871d031e21e48f2823b1fca35b2150cb03118e2c02126cd452602350a11dc16f25e6374a107c3ed0522002418087952626083a10fca9115d62beca798afd0bfa0644290420f841e078c606887917f9083e57d8aff1601040614880e114f22e1438e818f02021e5c6898e97172a16bc5cb4101852203845cd86f3170a1c7439a88a722f21f2c0808b9d05421ce448d8cbb24661232080c3010f2a2cac268892d09362d9a07ec06f052203841b7800901fa0fe40c1884702021e5c689849529de19cc0bb936d18c905de7bc94f303c63022080c29101c20404174840f01c103f6037829101c20dbc0048b7707f229e44238171173a46145cd87970356344ca7784930ce608e206ecb83235a2c9a037c06f000e501403780070d4e429410f83f307e203f406e800902ee19946a291b51a8501be07e80dd00de083c1f68a0b03de2a92107c20f0f2e01bc12683f8841f03f406e806f00120b7c10782ff04760fb41b0423b80de037407e800905be083c11d436183de282a17fc23b07da2a9216fcc6718a60fb44238c49236a31a207ec0fd000e501407e80070d4e429410f83f301ba00240bb845707a2040420681ef16bd04061eb8b0081fb0bfc06e810105be01bc07e912f11bd03f63cb89c3156611dc46e80fd09a21d0c24e42ff85be01bc7b188dc85bf03740378101041e0d8416f836105fe237a1b0cab115660bfe39f8441090d0b7e0f78a1284bf2acc23b8b18847705b42208439189d083e180806f11b9040606e806f0012) (ReplayFast.packedGroup 6 0x240478437040a0804103827520023e3c1d681b9201d09d6102820104ea102c7ce82b51f5909d6100820720590096004808f040a080c01282750c9e0d74619839706d2508407c832e872f262431782050c5225b4365828f08f640521aec00904ef18bc310869e84eb132c004808f040a08042648fa4804b238c1ae827712da4dc44be88e30012023c1028201040e1274491802504ea10f405793511d7909de1cb827712fa123c327439791c60d764a781e911fd09de004808f051e09d64718009011e08144918025087a02bc769424f8d36023a0adc619130d041e0058205254d033e5b1806d19ad01ae127943300d6509c29b815680571d2c3cd4027858e3e52010c51b0d450066226816c8017242c005802100da18c430f80cf0e12189c00c866b2161002e015802100da12f4318861f019e1c24005862d09ae1a74013858504ee333c08382d705ba1b1c3c1957d0032341c470904708c224aa015c0cf0055008601080cf13560024015c62d0c3e1a7a010c0211ce233b4010c61f019e18b4010869d004f033c005862d0c3e15cc34f800925310086318861f019e1c24005862d09ae00842c2810704ee333c8788027020a0c0434f93d50f0609d416e957d207a411c7fe84031329009e318861f019e1c24005862d0c4e16140838277121a1a7ca8b827505ba415a010c61f019e18b434e4019819e00640158027004225143799454819f002c26a80190056009c313861f0042033c2b9866b06ba056c1cb9455126e1374851879703da24ca1cbc3e302b7002c067857302b63e0c1cb840d11d90f8e0f2835d8c3e189c00580cf0cd6056c2b987851f060d7426a891712b2236c4aa80b11829033e0ad8f8306ba3e246b78553064a0c6406787b502b63e0c9f440cf8032009c004808f0f2e033c17c435d86ba0024005862d0c3e1e5c30385730d410d760058fe5072e0d740f783e286bb002c7f28397126607d447b42f986ba2c72083c00b0c6218d426b861f199e43c43fe810682b7187c313800b0f2219acaf286ed081e0be400c8631005618d426b80270042515449992ff126e09dc66790f10d36056c3fe918120b1103e7b18ddf05f30be4036800b081e26842b987ec881f1e440368e05134d103628d862d0c3e002435043e3920e01b447b439791b201b4475435da7a2571c77842778016135426c961c84eb23848a780090682023a0b2c2d72199037e3b6870c811f023c06f8277144605942068023193a0e5c0c4c1c12309059613b816501be023c036835d2bd201b41ae879514461c3413a909103c6114455b416584ee037c0478a2303121034011816508822f4c2038c968313062406f808f00da0d740dd83e329562f521f1c08f00da0c041ae418984ee023c036835d01be0f440b281892c9e0e5a0c4c30117a50596511840d0882062206fc0df011e05940c4c06d06ba0f8c55c8c9f03121c5438c8ca90f2a52020c4c18916720e5a1f1c39703121bcc38e872f07c61c7403683970afa06241ae88a711521f2c870917b1d0a23f49768c2f15121aa455f90bb2abe062c3e38ac087c701b41cb818906ba0f8c45490e125da30bc9858ac687c71c740c492ad072d05961cb81890de6339c8ad88bf10fe4c3455c40df811e01b41f6835c811f29c40b2835d278605941ae808f01be0f8c5a9846708be20221f1c16506ba023c06f840729e236aa0b2c08f01be059459183e316c21dec1f18b6101be059459189ef011d0f8e0b283011645059604780df0396103c5a9816508fe11d45a783e316a9103e06f81890eb20a4453883ed07e2060cb18870d04ea37621f1c3690849023e04780df03120e5ca0f92d116b22d843ca9312811f0e5c2be81890de60f8c5ad85f914e213d46f8873516a622a445790e121ee48e44778b5107de023a1f1c0df1fca001459140df81be06241f18b610e720e5c38c941f255a2d64453955f0f961aa465e43e381be44ec1ae879503120e5ca0f922b16b1037e4ef83e306ba182c1f1835d0312037c5a7840f22c612c47d18b551b460e5a207c0df169e158c5b081890e722d6c41489de87c706245ad89df07c60c049278b6087c7277cb1f8b2281bf29c406f8b6113be49944ef83011919037e5ad81890e72277c35d80df0e3226c21ebc2a5097d0e5e1cb83e303121d642e38583267a1a9c2ae83d71fca3a2c148800b06ba1e64036885d16b62d6448e8b551192194450b8d8b28d90f5e1eb840f06ba01b44ef440f87ae06243ac8301081e286401189de881f0f5c1808a250d4e15744e2840f143a44bc1f68a1a881f06241808a250e720fb47058a1b133a53645108481020a285a1f1c39707ae44341ae82912cce27da1eec56521050f5e1eb95e906ba01b46468a7087af324c0c4857107ba2a2456383d70e3205dc50b83e306ba01b453843e3820a171c0c48e0b2aba47545388abb157e1efc55c43dd83121d6435185c72aba0f740f78b5a87bb1becb2043d7958e493c5604397872e01b45ae439781c20d721c8c06d17510e064bf806d12450dfe5a387e516990dbe4b0806d12310d8674a825d1fdd0d0e226843708862e4a19fcbc500da2c8217fd5f5215d0bc6620806d16750bae5b48ba7090a2cb2174c2b705bf3aac2c78ed685430b1415f8f4b0b1e3fda130c3410d6e0a3c949847b2325097e8258f5b0b1e415a129c2bf1fe9)))) (q (q (ReplayFast.packedGroup 6 0xadc15a8dca8c1b37a415d8dc88c1714dc77945fd828e2062265c2b317d10ba617482c5056e385a0bdc17b1399100673f8e5f057e38a2174ce19057e394a150d2eb0542410475782b91e9a163c80342df801244c4004910505be0024174801329910ba63cb8e3685bf132c00482df08460eec9a242df80120b7c009910485bf00244c891030b46038426585fd0eb2023c32693451e1a08bc9d583bb00220b7c26782e885bf168c0708c3300123a0416f945905ea4514b0d806b225216dc33981db0d4215cc0848e2d27ae26944ed42df8012023c16f84011dbe3ad4785860d1c4d10060e182bf1ea2397480b90030342100453c42df81c2002404782df057e0eaa16fc0e105be182c7588f051c3e18360e081a1080629e2305c0e10b1e19cc75944cb801226448818759011e132c2649345220a0f241dd8013009a168c0708e3729920ba6975860b05430a8417489728c174bac8208eaf20c20ae47a69007037e228a2fec3ed00124d122f6c0c908e90f5e34481708017002c1eb44bf801612fa2edc00b2a0d087e005821e8347002c0d145d380164b2a169c00b05a5173600595748b5f002c6b545ad801646da2d0c00b2391161600590c08ab7002c8b8455380163c8a2a5c00b1c6514ae0058ddc8a47002c6c545218016231227fc00b184913e60058c2289b3002c58d44d78016330a26ac00b1aa112ee00592528607002c181449580164c7a249c00b115912460059124891f002c503448d80163252244c00b2b45121e005950e890b002ca2d41958016065223bc00b226511d600591e286e3002c872436980164a0a1aec00b239d0bde005918e8523002c8a942658016367a131c00b21d1082e00590c883ef002c8634171801618da016c00b00590406004808f1d72133c037c2f720223b841638f9880d701ac037837102e2586c3cb814b0ce6423433981c31e3501be004806f020215dcb0d86a283a315ac5974101820201ac1b8836906761b3c0b887970ce6455c35b90ae82e301bc1ae410185220384542806b06e22d3419d807f00de2eb456d856b01cb2144284406f80d6133c989406b852203842be8009011e001c035806f150a2d3407283ed25622e440c7810100fe476c45388a9115e1f1c87087f3176616441318bad16e63a2c2d991f4820301bc03580e507da2e44958829101c22a140038b4d0afa1bb43798bb92c361e5c71b855d0aee07445ce40e580d601bc1488007169a2a140708009011e060c5c190f904161bdc0728f3f26ae3dba072c06b00de2e0c14894490012023c2278437177207dc5ce406f80d60a44003806f0e320384399887f12ba2d1c2bb961b264e2d2a037c06b0522001c070867308ee01bc07293271505039682c84cb0012023c03f8e670e321ccc45787f311363a34132823504124dac77986d727aa04eca4b406f8522001c3398477020101ae07282910f2e001c339806f00d504063cb905880df11dc82c406b81ca06ac14887971a2653bcb0d8577000e19cc0708009011e01bc0b781e302022f7c5688495093a2a5c035817108ea4f74640417182e2318223ad42310d6208c4b485ed1982318a072c291000e0384004808f08ea03945588c8702de1214268931318f2078ca118bcd10d64c6c24e88230bda319a242c291000e2ac40b78c870012023c265823b2c1a0fb462d81e3179a2b447f28c451a121b3c1a0929a81cb03941ae447780120d3c047435d80121a8a072c47708ea0a440708009011e4c4c11d80e502de0d72072ce8b0b6600240478ae707da0d3c57a87e501ca47d458b435d8522001c004808f06ba19cc1a78f5a86bb002c98984cb0522001c339857906ba0024047899103064d7c1de8ed107da470472881570b2e478c0f1843d110a108c606447788ea0a4400380e10012023c58f816f0ce601fc1a78f5b2b2a399a23ac009011e114c23a84770522001c004808f08fb19cc1a7903888ef002404784530522001c0708ab302de078c5e78fe519021bcc617887509121f4c45f847718f615e433983dc88ef114c99f85db0ec911d6148861481bb002c06e4473856e38f2219c78312e901ae9cc806a884b0024047841788a605b21dac3b51f3500661d180188827113c2218ba484770e8c226823a881f30440368b2e881b398cac88c188817433c8c6938687c73c74788858f1d6d0eae8158f530b1e406a1cbd3410b45074e97c895103a643121c0cf97058e3b7217bc2f705762b4a17bcfb9057e3b2a13ac06d123d06e63938203040e12bc0cc83ea804b009431982010052005c3108207070205fc79e870b0052005c0128381040e08040bf8f3d0eda06e20c3c205040214ac75c808e804b0d7401284c9030d06e631986211ebd061e004808f040a080413a8eb8804b08141038423004a002404781870372113449441b9840a081c2118c33133618bc31482f70d9625bc0dc86b720190bde1028c3304060bdca10832f20ca152cb0d42f7840a081c2118009011e080400b801f06d20d94473895f0416240404280791c8106e610282070846266c31782030c521b2c4b786b720ee0bdc7ee41878012023c1028201040e06e40c38ebd04eb535c29b961a830f09d40128009011e10dc1008029002e102c7d684cf0756061c7b24275804a00240478437040a08040148017040e40047c783ab1e9a133c0c341b9804a) (q (ReplayFast.packedGroup 6 0xc0605287d8841f2b241078a27019e335c03583010f9e2f922a2d423242a4c8a107cb6303de2b220d2c6831d59033e03680cf2aa22c9a067d21d1246083c0cc806d097a033c5c18407123e11943a094f103be2d8c06c80f70d6e06945be86cf152a41dc5bd824f1f09033e0cc9121019e01b40dd9235041e066425e891f29e22d8c230886f085e15141fe9005051e0db2067c1992242253410784bd0b4a53c406745a5897a247c1a4846120661e447c2420f80da12bc2558b6308ba16945be8fe500da083a2d2c06d0b4a2e0a2d7c7e1032612522c6c3630b5d002e102800a8183044c06042eb870e0baa266c4cd0b190c160788304847708ec0044413889a104a2cac595001106e60dc86928d171ba434543d7840a0f5a155c2ab0011214642880088f431e8400442e19d720b824c4c2070dce05c242dc56510b5152e1b3854a8ceb162433a498780da07d4540498580f62c1a4c0c07b159d25ce6c38973174d25fe9fd8e3e92fb06041e7497b82062e62332c11312b201b46be4131826219924bac06d08a6113469540678a1e019a011c3a3004525ce03680231a5925be039802c87830f0437c496d83ea27724b0c06d16fd257e2288c7092b72d2c2238b4292b3331c665468b88421a2a48ec3fb07fa127c3fb42cd80da0b321c3c06d070e44e45b9488980da460c53945d5800a29b21c3c4bd08da11bc19e42cd859a2d2209bc1f514e504c61c385d4823704dc000811b026238aa09bc91d026d0e561fe838707f5041e0528205020e06541ca487790ee222217bc2f72831255633c80992b15254e23b842a92a301b45b5494f9bda17aa218c5b52b9104c6623813087af19641eb43438686247c21e843116f109961a981130a1e15cc471806780ce32dc043406780c2019a092c2650f1d046e092811b1c312476090891c826f3a8409b8e9c816f02dc85b494d837646ea4a4d537139d25161f083df066124ce49983349283162401649378522575a499c3e5066524b60028bf092574a5c53d492380da29d40fa89e2923f2ddc0368d1c923b311c75081151dd1246e326862c8b3b124c2ce802c92332e841a48b6c922b05a4ad693131226245248bc5790a2124560b48201122a011c16d91c0922b1e0c23a443fa3d210fa0b4c1692625244e32688f0921f09fc46f490d9e1a203a485c70507ed144629d864d0a2218b20b4c06b0f3205a402680470af2093c8e0815101ea241e13c837282d305a43cc419b8c9a08ba0b4c2010af2180c23a85b10b6616dc3f0824f0c9a1dac11781691dce241ca0681d7010226d40cd84b482d31bec2db87e10402179c0ec80ef02d1240e3348170887f240c5c9843f174924268198ef705724012483d65f040200b426b80550a7505a601683c7077605a2481c44908622e6a440c8812ab918564668e4f0c292406221824e856712ac2d04021856600822fec2b30bf923fe159913091fb0acc9df402b856600aa47bc2b3241d23ce159928691e30acc8a043d385660f4a13bc2b304ed176e159927c811f176c04748ed9ad2023a10fc21f011d01a6034808e91d7479c047401b8036023a004c009011d239e945808e91cb0acc8334819856620622d7c5af011d16b62d6808e87eb0acc1fa48e385663992470c2b31df10aae15982aa91bf0acc9d5459585661652403c2b3100d1d5e159875691b72bc404748d9856648823e2c2b30f89228615988a08f9b0acc3e648d185662502464c2b32691231e600808e918b329404744ff89fe023a45fc2b31ab522b663e808e89b3136404747d985661f62451cc1d011d222e1598da0910f0acc9c9488585664e7a079c2b301e521d6159942690d30acc9e54861856641e2428c2b323dd211e1598e4c807b0acc01e4839856633820dac2b3036920c615989a2905b0acc66948238566314233ac2b30ce9208615991ec903f0acca49480d85662032108c2b304210e6e159839a903b0acc64d481585665322404c2b313212016159899690070acc65947f3856654ca10ac2b304291f6e1598fc88faf0acc92447d3856644223e3c2b32ce11efe1598f8a8f6b0acc64847a18566395a3cdd0d7011d1e2e15995ea8f0b0acc3cd448d891a023a3bdd489011d1dce15995f88ecb0acc68547538566218239bcdc5011d1cc6abf808e8e5f0acc6154721aaf6023a37dc2b329311be615994dc8daf0acca4d4677856619da242c485011d1afe15987a08d770acc9e346a585663e32351c2b326951a8615993768d3f0acc9c5469b8566497234cc2b326890e9e15983a68d2f0acc9744693856621a2177c2b305dd0836159820c8d230acc8814665856643f20fbc1f7011d193e349808e8c6f1a4404742db85b6023a112c225011d08ce159823285bb0b7404742d785ae023a16ac2d5011d0b46168808e859f0b3c047429d853a023a151c2a3011d086e10d808e845b0acc116422f856608ba115c2b304550dce159837286eb0acc1ba42a985660aa21bbc2b306ed0d8e1b1808e8c6b0acc351463385661a9206ac2b301a90abe15982ae855b0acc15646318d32023a170c2e1011d18b6159869e86db0db4047435f86be023a14dc29b011d030e061808e818f031c047429f853e023a010c7590041189e32587012801032e065808e8c3f09e416f461588d64aea308d0511eb20edc7cf460f948e00b2306c0350c1a) (ReplayFast.packedGroup 6 0x220497c819711b50bce1e882f31216579221ec7d5023e57943768d17148a21bc43b42f3949a297438e89e9023e0bcc59c87d485e7047c43b8a5d0b8e1c744f485f711d24cf46138ebb0dda28e4a98817d0f322eac1798a2d14ae55743d58a5884c327a408f88770b96297c130843d244d172e3c895e510de4cf43768a451a2e1f521d4c5f1248909864f481a910ee047c3b8871904c2295c2fa858114b2510c89787d5148a160c2e381991b2249fc7099577075109869338a592aba15cc28785b30aaa03640828a2d04c2093a21ecbdd0362101c3a58a5f148a10f452b8881106e296221ec407148a063c5ee946114be10f42b58cf1235229641a0966d145910f62038a4517ba518452f85cb0f36101c51688b714890ea647483a9087210f451c843b871607da1d4c16d1dfa0e2c05a81f685e70ffc3ac89e9136e230444d811f19ce1f5443b933d0f321a9c2ae851b0af61b541d482e70dba0bcc51643a985ce28b4353855d149a297439f89e9087606a41d442af855e0d8c15845d18fca34b20d7c74b0f1503ee0d780fb03b10a9e10282a7126d168614887868aa3370c18493e68a2f3f8c12e8e8289c7114c5a144bd8d163d0a24ec08d12b20002176c2ed20fd116e066800908b6579449186052616181c2d885b50a6e127432684bd0f1a13443518026897b0024264849b129a0b8222dc0cd00124cf430385370f6a18142da933d000e4c2c9898009229a51e436b845b13c1127631688f10e9e1e1a21dc06d087505ee24e817a8943145c78082c5058e372224ec76319e5112e4a1806d135110ee913844114b9109e21d845117250bd648281ef125d064603684bd023e27c439f843503d627fc17a8427032227ca213c06d084e27c2215c5c71c19109e39381990d0a1f5487a91d50aa2588217ac4bd023e01b44f881eb13fe10d446b89e508be174438e907b243a255c3ea85c70d4e1684708879905ce15ea0c8c4650f3241ea08fc427032227643ca811f13ae00244df8453124642320c8c2f5139e002408f89d7032210ac22589d311721f2c08f89d71d0a1aa417a89cf0012047caaf8634889710ac45c87cb023e48cc4eb442b823e275c79385f7137d0a3e2b992988323114c4df411f884e10ac08f89d9145e2734a3c89c7051e3d8c4e08c39139606443c9874511a6206c4e495e50c921bfc066868f05221e1c1b484e113a5047e4df806d139e1e5c38c811f139a1d2c4df806d139e181c3b786ed019a15cc396844b13a5047e08f91ad1381047e08f89cd137e01b45ef89ce823f1dc421583ff05ea273c3cb811f137e0fb4429843d139612746a0442b8012109e4e782f580da26fa108c40713c901de710827900ee071e34c82da80ef09e42c187c10bc617841d183c707760f2416d8427006a10ac03b806d038e12846fa82f51b6237bc6df82110c76038463780b502ba01fc27144a180da160c15f843d1b66369c2c780e11ac5109e32682db045e004c2f185e1177a2054184842680ef1934117802f0bc6160c3e085e103fa0a3421584a11bea0bd46d88def1b7e08442698b49012e057403b807f02e912862c182bf1b66369c6dc8daf0b1e10145cc41c79b8236e40e38dfe873b178c2f085870b1210a421584a107390d161ab834516d1281e08195831745078618b81e0940b00d45028db1056e36b2502c2bf057237a2501c0e1161201b454049fd819e2b7a4e2c2bb1b5126ae4d58f91058e271228bc5171e0127ee1ae881e93573dc415f89c484a726ac12949f79dba3bb415b8efe93df3bac76d82b71df9278e48489ab1dc927167b88ed505763b0228bcdad058236a2094d037058e3e7a066c0090c6a002428b86831d5a27149bd80cd13c613449c681290011278e32486411c6e00244418ef28c3f4024876903687e3193430f801500120eec1ce83f10d31187e004823307e608ba28bc61f0fe50e061c085168c3f002431a89c5019a187c4f0c2e109a2429416f405185c2002468c805500a20a84070438187020afc15d8ec68357468454240cd8012034c066800910c245440d589e128520024961936a8357278400481ab0c69278600486351b7a586a4eace450576396a4e2c0090f2e18d2239c97f058211ca4e1c9d5138a270c0d0847388e638fa4eac9d513c206849fc49e1a7f6277e15a8e5493ab3cfc0d08e40938b0b0415d932893873cec15b8f38936300d415b8dea93570b1415b8ed4934f44a445f8ead0ed6184a4d1c009099e1e5c47289a1aa2e4daa11cc2b504711e163c7925b0f0926762808f0e93371e5403547cd86164be43e6499780121e5c472915093231e2c2f5496f8b7a16e42c4896e80e716cc2db8072931b3c844c6498b9fbe027485e88518ed622fa3f9c7f3099e21443f9800901a6052c303485180122184a8b800910a2009e85f8027057e262a428c0090c6a1fcc9c681298d06539c4288e3700d61a8c40a9145025216cc86d47f380121fcc17086831d5a190477947f380122644069800900d6134424d863504ae3a5c3f949958c921f5a4c8c0090f2a01ac069498d9d363a6415d8e9e93170aec762494d8eca107415443d387a6523a319c64d0c650aa63b2878522e60aa2491c8e52a2d247e0678b78882f313c20b8b3c8f9f03846944027804e3b6a115c22b045a005499746e9813e2062349c53701a516965bc8f8502d9))) (q (ReplayFast.packedGroup 6 0x114c6eb43d3a62626543b7423991420f4c33e9029221608e2248c2b9058655f4056849300da171c89587910bb212ec29a42c385720b0c2da85b10d4a25343c242c385720b0c056849300da47cc24885c70a6a176408184bb88a605bc0e4449185720b0c3968602858708143a887910ede192424893d485730cec3a8818705721e443b7864909220b0c8dc88e085871e4419d91a30da10ae619d849305720b1415b82c305c218d448985791a1a27da161c82f0d060cec2a442b98676124c3a884bb05860ae428c85a505c218d42bc891320121b4c80645a58d0620bc25081b48a331d4425385190d0620bc4068fb289770cec24987510976129c28c8683105e15264068ef28a3318d40c382e10852244c48b81b300aa093225dc33b092612ec17086350af2244c30f86d31dfd12ee6d887510d0606d2249c8f310ed06e60dc957d124206c425487510b0642e44dc85eb278a1d9434684bb05ce384428c40e3839a038a245d11f10a50b0639080ce82534d5409482c1058a3b0a23ac76d07963f8201ec60d0079113e04f809d0c1a184a217c5870c1a0814341817080e704f40a38072884f3e142178426889b01b4950439387264f22210c475084110de249940a816f00e405b443186d2390a213c42725562e92212c0cf0b490fe648382da87331884317869c86cb033c69342ab828e0dea116cb45168e2d2c2a48b4c83ab07540db40cd8c921efa003c36508b6001cb0d80cd103a15cc155833b22ee207411d933d0306116c95a816c800f08ec99e80e106ca1e5c22d806b00120e642128c3d1a7a28fc003822d0fe651bc6c4860687332e049938b8286cb00241b2844d086e113c11d845b00d6106c1cc83f9080e10c471b88d4886308ec24584d1267a1e5c22d806b00121c3438791450dce0dd4ae08430883708ecaf3436584764cf43cb8009102e207447f823b267a1e5c00485d30e1a1fac38791452c361d1c3c586e70a5a45d49778027103e238420d8365060e10c41fc45d384764cf44c78009047603343038533103a23fc99e845b00d600940c1800707f219cc1ba808d07c2015c7da85d311b923fe155881d84761e4c06642ab8f2e002411d933d000e08b426882e10d060aaca244817800e08b23dfc6830c591e5e32687968f431d9498a47978476181c00480cd0d2a1cb4320908d0ea73c6c1638fc68e231efc35347018d9e0e043cf806d1a091bf62e38737268e4cea34dc2c51e35138e2718c7089072e9c5c384831659165684a90930a023a0a1c6c38d005913962b88260899f10744c8449b8c361e8405480ab0012253420e85eb0936536a1cbc6fd0e0205c2150c09b0d3603bc016423b899e00241cb84e501c2001c11d82e10c9a53ac34888ff054108ee3cb80cd0476165434184e5000e0e5c2678009132e246c305839a89cb033400487110d061e5c316875309c91c4600480cd072e133c38882e08fa73fe415f8ee88e231a9c29988388def0d4c09746d193de4f4c9ed4697879e0092210c69b06e10e5e06685370c0616c4004899b072e268c1e1c04d0c9a262a1cbc0cd0a6e14e411d84cf001230d43419429072e266c3cb94190c06207440680e1000e16dc1e78f3d21764b6c4fa86f3069e415a1cbc09f0012266c46c42539212094c4f1423b84760eec004823b072e1a6437d8d19000d0e5e34b86e707861db438887d3072d08ee11d876d077e4d1a20bcc350842184a1f6c135023d0d562f485e3083e207a11dc7971336116c06684cf00120fb43f1892301c2001c0c19449011a0f842cb84170dee08ec76489dd0a6e0d5225ec09f19150fb6267800907da0fcc3398ef30f2e00243ab80cd1336116c29b88230c060e842d884bd13450ede1db8f5485630ac43688816926f05649ce81549253078c55449038b72161c481490baa321d046b248e98f02554a0b9c1730205236e1838bee8f2b0a141bd445b8f2a116a1ccc06b173a23a43cb88db13ce00241a987e507322e5a474c0cd00d6279c0048353173a1f945cb8573242e23a21ccc399019923a603589e71252038446d879711d21bb4b2d8571019a082c05e85730cb242aa474ca7913ce1e5c97f857100f62e542b980671d1d236e0708b9d264e2e6a308c28706f50d561aa8611026a39aa1aac13902660d523c7c13b0b5d00de148878e806700cc01b8eb091a7040c5c648c180da0d245b848b794a2283a44ec53510ed10ae207800510ed002e0d884a5278a002c21443eb87d61a9c45b8d8287d734ac5d283eb1b061c34a2f81731616060c44e8f6f11824aaa1f5cba516160fdc460842b1bca1c9c0dd8199246a12bc0ef928907d523065d284071bc922de6958bed1749104e4ba8413123d12ee24984ba84570f84134822a91032b3c57c847b1619214e0368ea88053081c00b802912f920de0f78196903736f430347938a6e181a3c5d2f71d5918fe31e863f21411e264d58f708ec70d4c1a882608a2f145c7dd472d8a6e18d2345c26b275117be2f792028b9715946bf412982523ba221ed0d30f120bce33e829084c321dc0cbc26105e6297c4f481970faa2974980811e85e7065c3ea89e9087a297417986f3023e30bc87088a923b64b3a179ca4d032e1f544f48a5d19ce047a0cbc2f3032e297a179c77104c2546a0cbc5c7032e218c522419785e655f425481b10ea2160c42e912111e6) (q (ReplayFast.packedGroup 6 0xdec05992d681c7001c1fd80071686038c5a68719045a2c84537844505e253c44b6422d800e2d0c0f6934f13b9038e0108791147a4232010c007169600842d2873f06ea1a141c94021800e08b43cc8007045a0084071857716862d341478471242e0b32147cb21080e0ed2116c007076e001c5a194a9169504167f280fd83d60cfa071c007004233d40038b4301c6131411640e3968e2d2c5a6873901fa038c5a240fd800e33d4010c021000e2d0c8ca837e8043001c010828f1689008600383b5168646544ee8b4d169615bc0108a0105822d1c36c80fd0d6e0bc4082838881fb001c1da8b43232a27745a68b4b0ae203f45a2802105821b721efc1f514dd0e260f6833e8583001c5a58b43112a225c3e586550712502449382f116820b7c16043b5800e05ec5a58b43076a1e645a6846b25a24cf45a443b5800e05ec38e8b4b076a16941ba8c0f07250ed600383b5076f2c845a18a6f12da001c25481b116863f948f98575168e077417887a716890e4e00383fb000e2d245a583b51642101c2d283930d4d0ed600394a916850eae00383fc8727001c2ae8b43169229bc5a585c703ea4a544ee857916890dd600385a5251a2d0c21a8b4a86cb47c461a4327a06e398428090348637001c13983fa860b34dc139833285bf001c16f806d12bd0b7e003895a84df001c43b423ba10239fc280908682f7001c59f806d18a90406003841281c3001c1fd406ba6e60b843b680cc8053001c1008205005101467df8dcd116900260e181c11b4e06d2003c00708b601aa003c23b01c204040bd830b060e132420d80510012001ca2588dd103a19cc95187531f6905ee080841b01c201442688499063656fc46e4101903a001c1f9810101c2014400483750f7e1344250849a82030024070802b0eca4bf43ec40e180a22074080405184de207411d800908361a4416f883901c21934404822f11be1d5c3da805107e2132421183ab07c6100415f8de702f509be20d82df105d09263a8843c83c3027c2fe418186ba082c37f876e8033006440e80288033093c014801907e619cc01340738b1206b44d3406fa106407415d8fbe805300f40f080c5019214e42988537030201bc3b5876d0d2a1a3c00c824f2bca500401486031dce01cc016851901e60f3c12481b708420f7c1fd89b5096909261c9839502e226d412486cf27d507860c08027049d0606339828700de1dac3b6803d0032093c170860d0ba2113c29c80c90c2653fc03984d70ce6545c24a82490cba16740db81e10d4e06020f0c2e11ec20f3c20c89c30a6a3d5c501407382c219d41e7406fa62600f601e8607007a093c29b806e807b093c01e85d10a6e152202fc1b1094a10a201ec24f007a1524170403d8f22093c3b588770ec61db434a868f003214c44118519079e00f485e940d1032017c395897f13860fb202fc76306f60ddc30883ef00e6212402f806d082e07d4036832713e5017e3b1819709ca017c7bd898503422c344d98ce880e70ddc3e38317286100f62de85bb0bc618341bb803d0f8e078201ec37b0c421844137890280330edc1b28633049e006401e824f06ca001c01283f707fa01cc170860d01921db43b586130d1a578426b83b51e7a0d441a083df060a2da2039c24f000e00f41fe857906ca18cc012836704de110c745958700e6060c26b876d0ed619d479e444387ee1c043b686a71fca060c1758f3d07be1e221dbd313007b1a5c1b28007049e1db43b58443007a1d8c1dac3b525c64fcc1db4443800e093c3198365092e0cec3ca86110d4a14e400c844304c2238c53d444388863f6a352c007049e15263088026807b00f41704497849e001c2e883770c660d9400c85730bfe00943b6876b0a6e14cc2cd8549116a12440d684970f2a512402b82b2892312448fe8ba68ba314dc1704549806a430c15f89c4873b13dc91f43658d2e001c319824f06ca033c48f8d2d02da0d0c3a585d10d4a0e742f3850f0852349c2a486b507010e763a78bf1073a50323a7c7e9123d1a9601280c9027a031421b892c8ba3093c0038633123e05b41a180cf13fa0b843068531281a1f421b2c00706ca033c1304365849e001c1b2826513f90d9600383650c66093c0038763019e174234bc24f0f2601ba319c45b0c651a3633a81611e7918ce31982e10a6e1fb2319c3f72b5a18ca345c7450f220f4e1e982568c67093c87983768c43081c34b45d392c2247a2d2cc5f00da2d022a4c31701750ea61d481028a331a9c27e44bb80120d7c24e4491a32e499c4cf441794fe1f94542435586aa105a1d3c0770c9a23843df42c385860e9c2808e5f056e39b21d3d04d056e406a161d053056e408212dd03904b63eca15cc23b0f3108ae1dd822a84ef03dc07a8a3484d7011c345826b0c3208ba05ecc99017908e611c835300da098211cc3a7057209dc1618539124615e40648239087e01b42e3912b0b6e12ec036834109222eac6778ce7159d12ee03685d91fb62eac3c78c36892301b43b485d919ce14d21d3c2b90c690b0e15c833b04720b0c3a786350bca15e41cd42c3874e16d41618786874f171c2da85ff02aa0e9c75c86350f82245a161c5c7058615e40f989130bb50b0e2d8881f0cfa18cc75c42b98b6a1d143c883d30f0d08e63a885b509221e1c161957d0572124c03685c722564c4ca7783d30472) (ReplayFast.packedGroup 6 0xd1607184af0332029c17a8057068a06460fa8190868b001c39f843500da07d43428ff113da1f5423094690b8e384c83a40e3895e066405382f50e7e10d40368fe529e25844b108a3501c6171c2ff83dd0d0a2eba17ac007035a01b402b8b8f033212bc54181f513e23f94a78962103be35fc46086a901b2569a11cc0e32c4106b60368057035a08e48aa8007176a15f47f28d7f0bf213d46f88a828473001c0368057035a250c053845f07fe171c353855d2a9a210411c84270a06131c010835b1182148c4f84239800e029c22f81ad00da015c2e386a70aba5534420943f1132250c0ed88c116e2185c6bf8fe522a9076e99e85c700ae12c412483630a4106b638e87a3014e06b4010843508be131c0ed80070e3a255c03687330692341c4548b6f2b0e1954a048b6a83b7015c05384b106a20d6c83a8191051216320d6c4350f5904de7418e790806396a071c1df01c6076a02bc00724225794324879110de1d1409b8fe507a634d4989954f223e095c31b925f0b6216cc2db86e511f61b343f0870f0cc61a1c2f581ad03ae015c2d783fa80af1f842ce80c7044a0f2c02b4137800e04dc3c892112bca192443780a707fe065c17a8553068a0d1c12786d7007a08e49b743478f22498217ac00705e90d16af2864910de08e41b4825684731bfca2441378f224cf443794492bca19243c887450dda04dc2a991a3014e0ffc8468e0f156a0efc813840520dd04de003806d004a00a449a914b25fe24f2053c0a717ba08e2053c239014e01b409b834522a908e600380a70472489c03683468473029c09b806d173601b47f2886f04ae2e5c5c2923714f1029e00381370472065c0538d651fca21bcaf28791267a4c4c6b08d3f0dda2be4895854f1abd08e60038b0f026e08e41c4800706ea2c2a1c4c1ef000e2e941bac22d0e4908e60038388826f001c11c8137244e0dd41c4d1d717250dd6003813700da08e4913834783ea29e209bc007047255f4490837d071201b4203813713ca047c38e818f237e229c457917911360f642338ff105ce0a6c1ba89ec826f101cabe813711e60a6a09bc239071201b409b88f904720e241a3806d0d5247ec44c887f03ea46fc53b4389800e22ec40986a9032e0e2417183931a0e15c436d8899080e21fc8df8b868727001c45d838905c6204c35481972afa12a41c989490ae21cec36d8b0711321b0443f840725f22bb46ab930d2a690e4e00388368713001c0cb957d0712124c14d81ef159d0e26003957d14f62da403d82e705360d4c9f08ba086ff15c4855436f80fa008211cc2390eb20d16254957d1fca15d497c88f9296643aa11cc0071fca0d144c98b931ac213d42b2836f1a7e0664a7884af2c22588455e87e103be1aa42f180d9287a23a4aac8d5f067608e448a85ed11d90dbe003871d068a3f946b08b9313262be42d588790dc61ae48958c5f19de171c29143459fca01b45cb84f50aca0d14b108b85237e22bc87b889b0a0e01d41b786b916ce16341bac3511d0d0dbe2d58a78868b3f940368b970aca1aa4a1e8b952b0e25ec3799504867f0b84326869c85bf001c16f42f18ce6420a16fc34500410b362bc87a1049d0b0631392170b8e166c29988bc8017167c3a5817d00150ace00387990b3e05f41594249800e171c353879905ce471c5d5422d894e1e44af28649049105ee376876e81fb1ecc0c7861481c7178c4744021800e008403680e301f9041626e851b29de15140e0907e81c7001c071802100da1c640828bc51fca49446364105800e0084036892881c7001c010806d18e6038c339810502f61a9c00380e3020a00840368c730ce605ec1168c710b0631ac2bb911918da53e42d2837503520a3e6fb86b0845b001c071802100da31cc3398105242205ee0038c6b0ad631bca0f84dd18e25794a7786ed213a18242bb8c6c820b001c010806d01c631ac63988b7141e0414637941f18e2579437693f0820b001c2e3802100da283c07188b718e619cc332808d1c4639e464287450ea24a32071c007004201b46398007004201b407180fd941e07bc55440e3800e038c339802100da57342bc8aa918da17e42b284f5000e381c841802100da42ac6f8879102f64a3416f84e30e42312a071c0070ce6008403680e306f215e411690830aca31b47f2911881c7001c01080fd00da19cc0718c7118820dbc0828a0f0af22aa411690832072159436991d318da42245038fe50f061df42958bc520ea11e42d2422d800e00840368aa90ce6038c946857522bd04160038c410ae24b9439d904f0ae631b207ec00700da19cc071908d251a03f4507837925ca416207ec00700da15d48b040e3800e01b4af2824f186e0dcc81c847503823d6a010c00706de2d0c01080e301fa2d140828b4d0f22093c51e890106a2033c82c84f906e504165378007168604144b640fd800e2d0c07e83df13b903f601080fd0f222d345378105800e2d0c38c873310fe25740828b4681fb001c01080fd169a579437692ff16921c141fe40fd800e03f40898b4306b615b4116800716862b1433982f120b20a3c2d2846521320c3c18a831706123fbc79b90af0d56409a147c00716862b1417880210e9622b443b40fd81fa27742bb856b0ce642aa07ec00716862d1c35a8a6f24ae35dc433817b119e24e45a0840701f908b600381130a36))))) (q (q (q (ReplayFast.packedGroup 6 0x6c403688d701c6129408f81b913e6002c3a589f107ea1cdc1be80fd0421002e07184a50362171c92188ad00be23241fa800b2676102c416830b00d50fd62e383f48373171c3a8822d037222b2071c0e30b3a01b44f9846f124a2f82245c06d0916276a3b1c76303d6038c2da476380da470c4f94761864a0c64170474f849e0ae239ec49300da2cc2319c37d0c650bceaf286490f22453417987a48e3729f4036845a8e2714fc282870f976601b424d4709a2561c042d491470de61c64372470187fa07bc22146e5a4de491426e845b02de105236dc3fd0886078c19e4007800e4812155c007055512460038490807b001c01e444d800e113236cc00712151096003842487f3001c1fc46cd800e1c02308c0070c21120e00384828857001c21546b5800e2272358c00711011aae00389fc84c3001c1304265800e0992352c007123d1a5e0038d868d1b001c48e4395800e0e522eac0070ba91a1e00389728687001c1a1440f800e103a342c007123119d60038f688ccb001c495443f800e10fa32ec00711ed1036003840c85d7001c1754633800e239a19ec0070679185e003871a8c2b001c6bf45fb800e305a2fbc007105514d600385348bdb001c47145d9800e26ca11ec0070479174e0038e148b97001c3cf45bb800e489a2dac00713fd16a6003912c8b4b001c49a459d800e3fc22cdc0070bb116360038d5c8aeb001c687454f800e34422a6c0071a0d0a5600382948a93001c5334529800e14a22a2c0071941109e00384268a7f001c4bb452b800e1f1a002c0070009149e003945e8a47001ca304521800e26ba28cc0071359140e003892e89f3001c4b8437b800e0dea1b9c00706e50de6003837886ef001c1bb44e5800e2412271c0071a9d13460038d4c8993001c6bd44bb800e35d225cc0071a4912de0038c10896b001c6a344b3800e2e8224ec0071a4d126e0038d808933001c67c4497800e2c1a249c007182511d60038d4888e7001c5844461800e360a22fc0071af1116e0038b048897001c5854445800e2bb2221c007161910f60038b928843001c69f441b800e357a20cc00715f1105e0038b86882b001c5cf4413800e29ea200c00717490ff60038ba687f7001c56f43f7800e12e21f9c00719f90fc60038cee87db001c67b43eb800e33ea1f3c00719c50f8e0038ace87bf001c5b443d9800e2cb21e9c00717fd0f2e0038c06877f001c5f343b7800e2fc21dac00715250e4e00384b2871f001c25b4389800e34b21bac00719fd0d1e0038d66868b25fc23989df1c810c0e10182010517165c145802085fb0e3c4a942f5871e108a178c2790d2109de00392068493001c2e94239800e2e5c0368d608397001c0e581e3113908c603381ac83bb001c1fb41dbabca1e443248302835b001c94c41979876129caa488c681af001c06b80671411035e003806723a1029e38986b912d2225420a4067800e015c07181ad174a076c5b48a7b00ce2e842b2873b0d72065ca1e85ab173e2e1cb1095870b9228d447d815b14821c248544067800e038c0d68a7b03b6029c7f281970ae201ec0ee8b9f0a1e15cc03380d71d1e1e0c3bf854c83bb001c07181ad032e15c40ed8d0700ae2e94a0f86dd174622642e3887f237e218c5c341db800e038c0d682e7174212c453d81db032e53c407a8b8703be07742d585c32495076e00380e3035a29ec1738ba10e7a43dc45791bf170e172400380e3035a015c5d28a7b05ce2e8439e90f7115e46fc5c387270aca472c44c95bb109e1954426896900f6044c25880a70e7e0ffc000849d097648ec1f7853f1482109c3b041ad800e015c07181911616001c02b80e3032208c46bc81db1a9a450c003805701c606447f296111afe06b49ee925883b7001c02b80e3032208c46bc856b0bf60fac22591bf114e22a44b4885903de065c7f28d7f27ba495c2868d830d72149c0ed8cfc8463001c07182310b6e07bc74581968463001c02b80e30322029c1ff82391fca561c3f08e8b0af235fc2e581030b6a17e427a857d1be2353425794f12c4208c41588277203a0f7420190948473001c02b80e32285079e8e681028323064408191cd014d064600385c7267a038c11c8197035a3f940f38191014e11040d48057049201fc01082f1126a351c6ba852323ee16aa178c6a70aba171c94789b68493001c5828b070d6252d46fb423983ce064499e85c7014e110439f80e300f606b411c41e7a67a171c0d680070322029c220873f01c6079c0cb81ef0473001c2fb8b0515da0bf438e816b2a7230b20f3c0070d4e15747f2819101c6079c6ba83e71a8d079e353855d0322171c05384410bee1cfc4db88c310aa1f2445e86ed0a0e16a461641ad833212bc11c4191800e4cf40718057014e561c0cb819103de001cac38197088224142b881ad160e1cec8d58acf109e19540f3824915bd06b62b980671ced064600380e32b0e065c2e3807b0322260439d8ac28323001c0719587032e01ec482933d0b8e029c2fb805710c6092457692c713f9038e0d6806d01c629dc25780a705ea10d40c8811f0ae20d6c2e4903721060a1c1784191833201b47f294f103be29fc539917d1095038e05382f50e7e10d40d6806d01c607d434289e5171a171cac386a71712157494a40e3800e038c25780a705ea10d402b8345032207d42b288431fe1) (ReplayFast.packedGroup 6 0xec02c900b03fa41fc2698279101234c41fc8699134a3dac17683bb06ca05d40ae9062837f0364326813927ca15e40a8417984f20dca05cc139016b09f4339403b8272386c2378cdb1caa193404b803b1c96099c404822f1c6a00441898e7b0cf202d4171830f04563954737821305321fec88b90971a6239f205ac13904ce0dca01dc4bf08de395466d8e1b037e39bc17d803b1c6a0f1c37c403b9cfa1b840738e750c761934269803b02ba0ebc05c858f0a3602d40bc87d70f8639ec33c81fa85f711bc66d8d31027106fe2378cdb027234c42378cdb078238d425f864d1caa039c73a8e1b027239f42c780b90a3602d43eb8e7b05f6168c5b7836707761a6205cc0e71cea39f4089809700761b7c41d87b7037e02e225fc46f19b604e4245c27906f511be09c8e790c2204e473c8683101a11bc23ec3670ce511c61b383f5820a0fd2237cd9b11c10fd609c93130c6a539c015876e856b0a1c77e42ad86ce0ab2073c71101cd0486682806d0b95039e073864b02721f0427784e9002614cc15a938d0d060ab4183812100160d9c01086731f6904862b88e77024215c4797436580f601fc005836700410ad609c801911ca55e401342a1824e002a090c121022a3bea0c2c5e10bd2214209cc1850272039e02785390c961e7444280d5013a028431a886106ba4e3a039c0730542055c29b872d10ea03543b58af301cd04e61fa83651fb6190409c87bf056911ae352845983c60eda09cc3651fb60fd409c818508b218a443086590cbe03240628531003232b49ea8c35035e008423583211d16152c773446b92de435222cc3652a2e3f6a1b2c3f50272061409f85370e5a2184a8b80052072423483f936b06a217fc3b593d506ca234429443f5830a0804026864d07ea14dc39688611d5a03541ae8ca71bf242f21fac4591fb50ad619383450e560fd428082b51f5d04e6005846b027111b61a9800a88d71a4c0c2445990d206121fad0070a0240220c2c1850da206146e882e085632184337418585621a0c1fa846b1fb6054c3258803014a0c040788ead0f7e20540d78459030a3c0222cc18708b20a2c02a8476820b1a0c2bc85ff1d5a18d49bd87c90ed61e44082446b87ea0ac42bc937b1de50fd615883f502b1102e84386d3211d0fd615886410d0615e475642ef85020082158c00b05de04cc158800a85df0d4c73042dd82660ac60938ee2854725344104265a9be0b820a7c14f04c909c646d831d04cb048c00541a58c82069212dc95107d9073e002840e827304e4138408b84b6022c0e7425b811609940a5867312f23f6a045c08b05560b72045c08d0116032c23e80208117022ca59825b22a240e212dc08b004205241ab86a70f3a096ca5f8a070b3614d483f800523a6302a12dc1490461022e010876d23be0d5c010814900863c343538979011649049af912b0ce6096c72c429582ca035431a860d0ed642f2138d037026a3982132c37b05b904e609c81331ced073e78681cf004209c465641cf9e1a394401040e78326183a04cc565096500ce35387c0801f3c340078edb05b61a44787864d0d32202475987bf26f61d6428d83c907763c644498ef4801f003c3fc87b905b60dec34882a31d463bf46ca8e2300b21a6404c811306e60b8c07381cf1e0e0c5c78b829512a9003e16d837b0d220a8c7518d951c46016440480331d661a6404c81fd1e1e134c007815d04c90a8e0a281411e2626747114295880a09961dd8ef4807b093c1328377067600f4186830904ae1f3411e8377007a0c3412b800b03ca1242132d55f2aba14acac4423d80160cf43f2873d04ca0a5453641d18ed60014082868f003215e474581f30b6616dc40a82ad289a47d419e873d0aca1f9419d8128820b001443094ef2a2e009c779833b03a21f1434182ef020a47cc13b85bd036907462078b33067a15ac26e887d213a15dc39e41058d063ccc40f88830f9a08f470140cf8eda0ac415188612a2e19dc0569531110e04141d08f3d079e033a082c005020a01b41a892b1235207442b2856b1fca2ea2082c5230e66229c454887f0f962164082932322550416002853f081e12d44ae941b1fca47cc68040cf819e1a943e7810509710a8e3b686210ed61a3c00c8695018a3a2c06488fd27aa16c4151800506aa3cf41e780cf076d0ac63b6800b01a600f429b86030b621ba41aa83530bda3cf41e786aa854701cc25f426185c2128447042118b0619c20c5c0e10436077208fc2b9267903f6a5c82e081c71dcc15882a32c09002e13080e3001601b407e871913e503f6005806d0e3a27945dd89f1080e3d9a005c7331166211445387cb023e01b407e87d50b8e002c2da848b13e611c42638f9324120d444f689f1267a5574195876d117903f64598845023e01b410880fd13e60fd4238846b03150fd645988451152216445387cb00da1dd42638f930ef2173c2eb89ed0d521b4caaf910f13d503f603688d7037208b407e4211823e01b42ce854d098e119c236818b93ca101c2da411f80da09bc00584070faa27940c5859d042227cc4908bdd06fa047c4f8871d13f220fa108c18b0b3a09bc03684070c8627920c5c26f00161f542be806d080e2794260944d2cda062c4f685f9037227cc38f8f93119a13d443d41b98ea223cc45640fd90a616d2005c00b01c716ec3b1811e8017)) (q (ReplayFast.packedGroup 6 0x1340168d8511164f7c3a4874509ee1b2a0cdc17902ba0dcc1bb813d0296066c051806e833709f400c8215100e1a042ab417982ba0dcc143802702f2057605181a306ce05742bb819b0ce6073e1339082833715dc07c830d28c505760d183670042066c00980a3028e052c02681cf060e057474441cf83460d9c0e780a310c245440d24295852a420a0d1c1cf0336004c0d188152cda09ba0d1c1a3194e08520d1c0d306f609e4013419b839e068c0cd80d310c20a6414ed517004d0a660e781a30336122a133cf13057e40720cdc0a306ce21848a881a50336009a0d2cdbd1e1a01ba0d1c30d061606942ac857706160c341848205034609ba0d2c1cf04ce06949bd85e50bbe222c05185472106028c14acfbf058e3c4a133c20506160c3418481a31b3209ba0e7c5730a1e073c00c826706ce1a4448642678a1e073c131c48b0031028e05185710015073e186830b0aad028e051856b0aca06147f281ce84bb00c412e85011f7a0aec80c425d93aa00c2108c30b02a106161c884ba82bb19cc65382ac81471574051815d0ce60d9c13e801911c21f6416680131ddd057634a80a322d600a40628147027a032416c896f003211f447040a381461a540c293128147028c3b693128147028c2ae95e50422098c0f9815d04ba01dc8c44263a37a184a0aec5650aba07cc12e816902b9097634780190fb20abc1b383950aa1028e34a855d0bce028c0a3853b049b0124115c6a709dd028e2f1868f0052028c11580190fb2378c157841f06ce0c1c07083ab0912199c39490de845738842f3855d05e214ea051c5e30aba028c85e8150843f09e400c42138c9a243a105c21f049a0ae4105806d0d2e084c1f986b7045617ec7f29313267a1854367845f08c23804b1a422b80da08aa109c24d041601b410986151fca166a126c20b00da019c2fd822b83c6112a10fc00b041601b42d44213841601b410984d1041601b4a78859a8427082c036844b0d2e082c10991f303c617ea109c06d0db22742105c401150607ac0fa85fb00163f9430a820b16e253c403391f3171e1a5c93a89d08417100454181f5001607ac2fd8fe50c2a0b8c105869711821f92105c401150607ac03385fa827f0404018404b853a012a04dc17104c60bf202fcc31043d012e17086230c5e18ac33e805f0096026c06884ff03ee082c58a813e8417017c311862f0c5603440fb84ff00960b8407a813faa5200142078b33283e17ea068c6231341026e02f867d0c5e188c17080d10136531c4d08484813719ec9b5805f0136034433e862f05c2121407893b302ad026e025809b0c5618bc311813f03ee3e9417080cf03ed04fe02f867d05c204fc199814901a218bc39684850486008433d82b904b90346317801d002a162406884772251058623583fa81a3162404d867f0d020344865838e81a30b84311862f0c56034402f867d066a04fc0d640d183ee082c443404b809616240b0912880970b84025805f0cfa18bc311861b01b6093406884a7162a084c06580c5085e06dc89442138c36188c317862b0cfa19fc04d82e10096017c06d8333042618d4242824301c1084e17081f7041610bc42340d185c2012c315862f0c4603440fb820b026b0a547d240d185c2012c15c93f680bf0b8433f813504261e7411580d126c2017a109c5c71909017e170809b026a09bc033862f0c56188c2c282b9143e19fc02f83a1042508ae170809b026a09bc033862f0c56188c2c282b9143e19fc02f83a10096013c109cf45283210941708135143e18bc31586230b0a523c27e83ce83fb07941db413585c2002c33f864f0ba2113c3958819026a0d1204dc67d05c2026c4998d371062193a04dc62b0c46186c31785cd0cfa33ac4a289330456026ca8b954281370b8404d867f0cfa18ac31786230042099c0fe83cf042616240b08613041a59640fb813f22a20ae417f42678c464544728422b8cfa33ac31586230c3618bc2e6822b09fe07dca5782b907de00848a8825d9d2a4e0c7e3422b806210fc3b68fa48427012c315862f0c46026c06d88d909fe42d20fec62b0c5e188c1a181f7084d06fe594806d07a505d60368a6c82bb001439e4145991e0e4c3c641398bf6114c1ec412b8826114c22540e78ea600c205cd13d10ae1b2202cc06d170900c6018813901ce555c7ed403b96da01b424c4031806236f409c403180620514013813900b200ec05c803102563c7c08a800b08fa04e41b982870062009c0a2c059007602e4018812b1e3e0454005814507ea016401d80b9006204ac78f8115001604e40a2868306ce0c1c0108fb50af208520a2c03b006204ac0738faf0a023ec2095c0b900b200ec09c812b00160dec08a82871e6104ae0a2812b02720574238802082bb02e40a8414582561a0c01d80e7006204e412c825d06f60dcc1838fb51fae08542bc85011fb104ae09c8059007602e4018898d022a002c15e80e7200e14049b2900b0c820a1c2bc82b0817301640188139271a02e40a2837b050e440205cc03102724e3405c80590076039c7ed93650c8204ac00583670d7e19b400c88e4817304e4073837306ee05141438fda80b304e415a813900623afc01d8efd22da3b3412e8020806300c405c8efc806304e401d8031016a039c09c8fdb054205147984031807600c408a8093017204e400580e7037e) (q (ReplayFast.packedGroup 6 0x2be03381ef00da110a055c7590147047c08140a19fca0284033806d00a22f8c17185cb12d21f2ca0d853f24ae126a050c57900ae08c204fc4530061027637980778416015e004824e80a3015c028406380da072a02bc057001601b4031405780da01dc02b84e31fca11d4291925080ef01b4105805100ee3f9423a8191013a12d42bc81ac813b01b40c881bd09c501de028820b00da002c03b84b50ade0644271852302ed01de03b80510ae608c203bc00b00da1cec23a406383de1112028c06d037e078c22240118022513a01fd28503ed00f621e81e3083100ae03681eb165500a60a9800a803304cc0968e22802304cc0968e24801300441098008801f187c3e982c5056e3b62004c00f00120064779400f8022003c7d540198022003c374801100ee0282008c00f0052034c015876d0ed600a4008800f00121d6400c844f0a7214dc00588d908da15c42f690511bd641247ac8355007e40ba015c029001e1e4c069402980120044170868300523ab4320802b04c100a6008800905c2003c00580290146176a014c009002200f4296802904c212840c3800f00165034116809e807b0024007805080530024057401180c6003c005800906a604bc05a80ab0052018c00480110ed600c41748a05001e002c04e8353007a157429688b5281a053c96a81d7024e094c7678403098208e41a385450a86285205ac063001200f4057c00f00160d4c05740ab8012018c01e800f001602741a980ab015f15cc09740ab8016027e1a9849103ca08f2028c6f70015004604f800f001602741a9803d00c60024097864d00160d4c2b9814f014a1a7c18088150212513c1718321047a004470e81e5045e08cc02883ef08d1027e01e8063005200243b5809f0a5a053c0528301102a0c840e9409f801e002c1a98063001204ba04ec791005100f603180090079018e00780d3005200c4007800b001202ac29b83c30ae226c2014c00f013a41a404e937b013a002403186fb0996004c0d7876f25de00a2031c00f001600240318673013d018e10082230302096404e800f0016002408c80a505de018a04ec00905f2003c00480d30a6e14e404e40ab801e41a2051c0a50245028600780d280c700243ec81af00c5027e010834d2b6d026e23b912901350276161803080e7407480c85011cb5018e1228540805f413c0178e6680a30f7c1538616805f14048254029a0b21a6c846400f801e00bc03980c5013a20540d7806300a2031401484950755018e0078029005e01cc04e80c5035e1f6440a8531013e125426b806309aa038204fc5890366133c9e2409d80e6003c01780779bb60062039c00f005e052402180d502ca376c004860d217a1dac303402f801e00a4017807326f2027c10681af0fb2205434180091d5a1904324828b0ede200c18f868b019e090422a83aa80e7003c014802f013e06bc3ec8815001214dc064815701b601462c481b30c2500a60148884805f003c4bc8031001200bc29b82c3005e006400780c900124b8434a89790eda01cc1e3800500623d84599886904be0d4415b83d903823d3a01ac5d500da14d2017c02f0062003c00480d510c20134a8b9368805f003c0048013018a04d400780c510c2002404e80a100623c34970864d2b960d748948035056e329c4a7400f805e003c004868b007a561c2bc81690f8207cc4078936805f003c004802f0d16001419e803d2b0e15e43e094950a761cf42858565101500f6326937b1d5a329c368402f801e1934004818701ea47cca78814f04d61aec02388df175616bc0b485bd0b82170c3eb866913f60cca015c2710515003e00482e10d164dcc08286a703a10026015802f0012087c007402f807a002400780191e1a15e4017403d8012003c05a8018805f028c0e7402b8012098c007c02b001e09e40e3400f8056218432687d71b2a00c400480f3005e08841b99151001e0afc0e182571cb6408c1b281aa805f00ac3268d96805700bc430800901e6028c3c8802b007a1b3432e951700dd00be00480f3103600bc366868b06ed00be00480a310c200f4017837a807b0d9c8a881a5004d00be00480f301460d9c015c0d30af64d92004c02f00ee03cc2bd820500120c240ed807706f6002c185828d01e6028c19d86dd112e1ffc01e820905960b24057802b092100be00480ab00ee0dec12c800b06160c1c02880a301ce4f940ae809f0bfa41a429c90ef11b200c40178f7b06fe3cd47df90a71fd21db431f83b1042d057618580a3007a3654000800b02973c4c08a8f3481cf081405580770146186430e864d0b0a0a52055c0770c2102a6291806d256101de004836701460c1c0108077015219cc14a81e11d1102a603b800906ce052c0a681050ce6039a03bd37b0af200241b38f0d1b2a0842015d2f906e208841a14009a7aa0e9c015807700621d943ec80a90dae1a0c9c6837700a203cc0da938f0b7a502c004806d269e1cf459286b91b6e0b1c6e7400980564d84004800507b101de3b287d901523b9c8ec837680a30c341bb86a30e961a240da80770d4202ac054938f01e623ec0ad83d70026378405193e524aa05340188051058e36d2079c15d06ee15dc0ae80f300564e343b282290aaa155c35e85b9036903ce0ae837702f2052c079850f285a4d8a079c15d06ee05e40a580f3027a221c442819b00ee) (ReplayFast.packedGroup 6 0x9c685e939a811f1e44313808e82cb09c42e3826702d21a9c88f82150422082c0bb8239279e50f411e86a904ea0594a5481e3087909d607a811309621c5a138c27512f609c43f6823084eb05a4137c16504de078c0b4427184ce0854069817684df07ac21e426b8f224acc30382112279099e0b481f503de10f2131c0650109098607a814e84bf03d4063814e849f032c0054241834a00c211ecb6700da0fc20efd267042208e2089c4b101ea077a043c113010d08ce089857a810b044c042410b8226042a046c113011908a60898378843f044c1bb410d822604320acc11306f5002e0ac800a82a30544005415582aa002a0abc1570015032e065800a842f0d8c00540c98192002a10ac579001508462bb800a827b04f400541438286002a0a6c14d0015051e0a3800a8293052400540838106002a07cc0f9001503d607a800a841b0db400540818102002a104c367001504ee09d800a81df03bc00540f181e2002a07bc0f7001503a6074800a8187030c00540c7818e002a062c0c5001503b6076800a81d703ac00541418282002a0fbc5f3247907ce02b851083c315b45e841db801210ea0ebc30704e104e600481388257002409541d3840a10c206ecc3101b9023e004808e83a330c416941c780121ed2066c0090199071600487be8387002447841bf801220320dac0090e6d06ce004862c827f002409f41018012040207fc6c501fd06be004879a834b002421f41a3801218d20cdc00911c906660048756832300243ed418d801218da0c4c0090655060625a806d171105e6222806d14ed05d60ba83b482ef106c0368b9482d310640368a7880b301642104165a45e0f2a0aec49700da29fa0a9c44300da2a1209ac4e300da2e42097c34700da2e72091c51900da251a08fc4e500da23d208cc27509f10426290806d1295041e391810681e70a2433940db801222fa057c009073502862ed88ec80c71124018403d890e00d600484d880470d847e34007841601b400283bf0272114439083b6800b008c050806d000a00d401e4005800e0b8c002802300da10341ff83f70416110415c907a806b001c00283ff05c6008c1fb806d081a0024079824f0aee00d483980630ad6103a01ac0230012001c171800500da103412785770396071421581c30a6a1a9c19e852902061c642b588711945001e050806d023e001c1058005004601b401a810319ce1ad201ac023015d001e01a87270f22391c00486370656579412780050046028403691a301b60e2c3828103007a0da410280070b49036e0118791234600d43938e47001218dc19595e5049e1d1400283ff05c600943f58ab502461b041cb810301b6001e376856b000e2f4400540e780da00f608c8496800f1b042bb898920d6420c202901c800b008c01a806d000a001c5dd803d0795001e0318005004601b419e8007076e039c38c810900460284a8f873c821349dc59940e780da008c171858d00161adc38c838523f5001e011806d076a008c004824f1b262ccc207926d06790016011806d01e604240918005079615dc1058023006a0b8c03686a701ce001ca0f8b3282470284036811f892e008c050811983c61cf2084c109000b0014079410981e6008c050873d0aee041603683b704161a9c6c68b3281e7008c13740e78ae655740d685b30b6e340c8784023814200d401180e7080e08e2073c0a100da008c7d480670935033e870816f284502f60f7800b0af2093c0d6403f83de125a011c023007e02f4004824f1b2502f601f85c700ce033c6b885c705724d6201fc035019e2af401f82e30ae63f940058057057202f41bf403f806a008c7f2800b05c601b403380e70fde00fa073c00b00da1c22067c0671fca002c0d882e300da00fe380874303de1ac2011c035033200940738fe5001603cc033834b004604142c185c728d200fca9894192a1a1bb41cb84db06ba14542f581b1019e1adc2b887bb113247ea01fc0350332039c082946900460024012803f280218dc1cb40cf80da033a01fd01319720024012840900a600fc3b582c0820b039c7f2800b02062fb4124402381ce019c7f2800b0416008c12440f380ce05b2073c0a1006a019c203844d02d9033e1c48439068d028605085610d7213d492b88652396469408185c72a99029e2b290a68143029c050873b00164c4c02b82b8814f14f405080570d72033c03380a6819f082c01a82e30682114c01888e5227a55246fe903b05520ddc1b9827b028e0e02053c0a100ae082c35c853d05c601b405380cf079611042b2873b001615e41ee8a352109033e01a853d05c655240508a350aca1cec005857901960f740e18f12814300d403680a10416033c5dd886f0836103c38d818d09c1033e06780db81aa103a067c06d0992028410580350e32033c3f7841b08f6446c3bb40cf806a01b40b684b90872101c20d40a18eb21ae429e82e300da033c05086cf09920ae40c4908e81ab078c38d40cf8156028606780a10015033e0368067000d02860f7871a80a31a9c599403580da014405080cf0206035401a820b10f214d201ac009020617c438e806d006a093caf286ed0dc90356050826e81a7507c97f820b0dda579201ac0350c860cf2067c051014200d403683b50f561cf4057d51f04dd00d60f1803504dd028602880a1001602bc05ac4810e85)))) (q (q (ReplayFast.packedGroup 6 0x2c105821527ba364c0814043800e0854021406583c612da005c007042a00fc036800b01a9010e036803f01a9002e005941f0205002e003821503461574108800b042e00fc0368043004201940f1807f092646ac0de943d109e0cf43548655032e26dc015406580da0ed40d3875900da125c0de943d08861aa40cb86730056199414740438b8e1d640d1821b009638ba005c03f019d001e0368005007e01e4021800b01de082c04f80c7042e055c078800700ca1104015829b035a022e25380dc80cb1a9c03284eb0475019610580ad00da022c1f78103039205bc57284448087002c077820b007e010c05686a700da040c0e4816f0d69010e005804301de082c353800703e2093c22080c30056040c03280e7040e0e32073c6f3053600fc036873108461b6c22e930480cb093c077820b088200ac14d800b0276051c032832f094e06b2005c0070346085c005807502aa03640d080070d4e00fc036810301ce141406ac0d5096d03be00386a700da00243f68217020603bc0d081550016036403a8713116212ecb23849681df1a9c08187ed000e00fc03686db0e3202b401f873311522164991842a800f015c01f86a7020601b410581cb0d6a339c43c802b07a6001c8e940e7807e039a074c0f921e1033e002806d00f30efc0f183e280cf08f42868121287100fe01f8079042a05ac03380e901de03ec0f8810323e200ac10a806d019e16dc2ff811303b2148c2f4820502f61b92067d1f10056084410a806d040a447c08c80cf09364f7422140cf835201b42c0811d092e033c465411980da060489784c881f7085c10a85c70f9203eca0083cd0e0a012c34e40fb842e0854276896b04bd03be01f8079042208542ae800500da0fb411e85f50a1a13d42cc84db09ba25941f540e9807e01e410882150aba001403680f501de03a408c83ed047a17d428684f50b32136c26e82f707d501e601f816b00ce0014036814100f2082c3f686030b6616dc07d80f501ee0f9c09083e30b5608f207dc19304ee076410b80fb0bce055c0aa8555018e4b9c016808101c10506353810280f300fc3ac807902d6019c002806d02fa4af4a1880d901ea03dc07780e902320fb411e802d018e08940a0800b00ea14120a0c20d02824ae401094bf0ac23a220bec6f3007e05ac002806d08ba4b440be821706ea12a4b12802a82fb00fc3ac8079000a01b40be8157001603d407b80ad07da244411e417d807e1d6403c800500da01d40be815501b203d407b83ed0a0a08f20bec03f0eb201e4353816b0186031c09d8399086e079c015416b8012068c03cc215046100fe01f81a300f1047624d919108e902c601581af041501e601f806700da15c40ed86ed02fa07c403c823303de116c222815308e602c426e871f023a0574b36802b0bb2174c0d4874110e2232c8d7882502d6070431984108467076c376817d2bca228c0818205005505f60ed86ed280200fc2e3881102fa1f2427641db807e019c002806d03de0f8c22d844503b611cc353823305ce59b40a992b70055076e036800503de0f8c08e8591092e21ac173966d0f96076a102d1cd0415076e2e98152807f015c03682310ae600fc0ed80670ae2082c03682b90146148c99e86050de64ab42db83a9114e05bc926815283b708c403c820b0ac612c40dc85ff005611040f38e110e0e2eac1038629040a19ac41e40bd853600aa03cc00500da099a033c06704ea02f4105826f03b60fbc0108079057201f473f4079804209d417386731cf201e40ae85690b92420a137c24f088209820edc3ef00ce023413a40bd80ce09d405e83ef011902f605e806704ea0fbc010835903b619cc82c41db80ce0fbc0108275035e00ac00484ab04dd02f603381af00560024255827507de008405e81db04df0b4409b41db817a019c1f7805721e6076c314826e83b7076c8a88302817b019c02b962d12ca02f209bc67300fa04da137c2b3017b040c2f881af005606a4879827500da169c0f7815302ba160422d4067817a01b400283e300ce0fac67380ab880e00aa033c0670b1602ac05ec06d000a0f8c08c820b10de1fbc1ba802b0e821c6405e83eb0b3e05f439994d9114e11743e589bb03de08f413780f7213502f6036800506ea1c6400487331152033c05e83ec84df06a403682150422077c655823c84cf07bc1f142618e4200aa12ec1af0055093e0048453041508f6002803a80df097403742398c9a071416a41f98c7e07e20efc415000a096a0d0c21701f205520cfc6730cd6066c1064177880600aa0b4c31708650596aa4802a825f058c1de8c4c80b30844353402b805604bc02c91bf04ce22bc0b4823921ee067a097c165025e1c641338169047205dc2b581df0ce61ccc85588af057243dc0d0423982d2059402b81ac83bf099c0b2812f0e32077c1e281a083bf099c0b481650572421c1f78426834300ac0b48057033f05dc86e86a712f505a60b281df025d00ae0b4802b00fe0082015c26702d201d4120820d0342099c015897b00ea09040c792d902ed063e10a824e80570594015823d000a15240b28cb1025d00ae03a824102d200ac0bb807b042e032c130826e8057059409781690e32067c21e8267005609d435380590422063c11c402b805605a213ac0f523a9067e0b2812f0e3205a40f7819f0d4e084411cccf10471) (q (ReplayFast.packedGroup 6 0x161c12c806504aa0f9409282ff05720d743b683e10dd5069e10e817d81ca192c019804b035207841989065004207940be803703761d141f781a70456005402984e703ce0f520bec64b03c206a43bd802b03be13a402b820b01ca136c3a7817d086a102c81f41e789d2015c65a41e583520784832877b004203940f38033051600ac325804b09b6060cb16805703ca082c2138173024a10d41f78669073a039c06184f30aca1c7442f41e780660a2c325855b2c5a079607281e38e9e0bfa0f0c64b03be4e0491180e500660b8416b83210235077e07286a683b7013c02482e1063a046a0d4c0e5006600840ed82d70351076e01980e505c20c74139811b823600a20d4c6a703510496148812483b302e40738a01011d075e0ae81f501cd072e21a81c991f200aa07fc0ff03ea070603b86b901cd06a63ce82e0833b075c17041159e363cdc08a8e9481cb0394325805714d1039626d81a901ca08542b9819c837b0184085419d8676157436e889f10aa142403e807b00420d7c0cc419380ee159c07340e583520cec105855d09b64a0402980e50422083410b8021033a1b7444b88590caa1fd4376953129dd03960d4833b0aba136c07281a90676157426d81930dda1eec8ac419383524a04029833b0aba00cca9882270326001c0a041938416136c1f7817d0326507c8d4871d11a506be0f4806c83571c548d441a9806614cc32581a789da013c07e419d830a096c35c885b0e350396010807d01c906660ae873b019d00ce3298055006614cc276419383ea1c6a0c1d08320721b4c844417f924200aa0bec20b225604a42f7417ba4f638ea0b9c291057105be3d887af21fe444414b821880cf1d143c88066800b00149db416d800a4ee204cc0050131035e00280d682d70014ad540b7800a02da0b1c0050905058600282de82bf00140d54141800a1a9209dc0050d0904a6002867481830014060411d800a0baa08cc0050c2d044e0028a40817f001405f4105800a15d2081c0050a9d03fe002917c81f700142814003800a000a077c00516c9039e00284b281bb00145d740d5800a24fa067c00514e5030e00284168173001420a40a3800a2dca04fc0050825023e00283fc80ff00145b74079800a2c9203bc00507bd01b600283d880cb171c2774043850a023201fc00506b60d2c1ef4019803247aa00ec00507fa20a425940079c92422c7bf83b11f89001600e803f0206001c002802b00ae082c2fb8a5a800b00fc00e8043000e0014036818300ca06ec02b870d0206082c934820f115a0582032c01d00ee01b4003803f02da11443e783fb0eb24c04343403f807e010c003800500da019403f808f2a6236ec37389210e6201e2047c08f0b8e1f22047c07f000e01940dd85c7011e441c25181dc811f01fc032803f0b8e007400380252962438c385912305222484aae8007202601fc032803f0b8e160c02184fb0b8a067425195490dfa23ea03fc5c70f92001c01f85c70b0601fc335865b0c4a438c6dd815f267101fe00381dd007e019400e807f042a1a9a03fc007084e00ac105806d0ae2420c2e481e5106a0eda033c3830cd5019601f858b014500fe02b801d80da00740ef8067000e12e401f8457005500fe00e871b003a01b40ef809f035e019200ec007013e0014036801d041e0fec01f802b035e116201fc03f000e0074002820f00ce01b41c4807f0bea023a01fc07f0b8e00fc9958007003a01b4002820f00ce0e242fa8025013e4e6c0618cb90e961d243a3950d005605c40d4858101fe127201fc007003a0924003801d000a083c033806d071201fc2fa803f0056023e0d485810d4e084424e4067813e01fc00380250f22023c3618034807f027c3a5807f0b8e010c0038025042e0a6c1708d1522265064809817f02c6254a00ec01d007e027c03f85c70086001c353933d223e1574108816d00ce10e410b802b0e960a6c170818d0eda345461f9530803b00fc04f807f0b8e010c00380252656447c0b6843900561d2c0c486a70aba084405c84ed00ce0074a0c829b09e2254a01fc07f000e027c2e3911f02da10e401581ef013e001403683e3035e00fa061c07f0b8e160c9958270817301fc2e38007267205fc8ff409f80fe171c003945680ff001c04f807f0eb201b425c87cf0a4e4bfa04fc07f0eb2001c036852710da040a03fc007004a01b410580cf02da040c04f807f03be08b4879802b077212d203fc007019e05b404f8173041657943ef86ed020602e4061807f0f22001c0128035000a01b413580788173001c0b68189031a1e44012803500da44f405c822d00560ee48598474813f082c0038025019e05b4179800500da083c04f84b103f9033e413806d000e12e47f987ce8187001c01287910d8e00d204fc06d000e1f3c25c81830bee027c2b584dd1ef6089c7bb409f800e01b410890b3093901fe002806d03c20fb2021c1a30012001c036804302d608540e5810480870024003820b03324d0409f80750ae256ec44c87e312ce040a01fc1e50769001e01f804300da0ed40f28006808707bc003403d8f2200f4af2400f801204a4417800e8017143c31893810a75001e01f806d000e0844005849303c6001c108806d092e002e005820b000a01b403f80430f2257941f184e50079010e03f8007008614342ae806d1016110a03fc0070086) (ReplayFast.packedGroup 6 0x174420e92f901823ca200fc0430001005e00f8017010d00b6007829b06be1742007c537005a14cc007883900d65002007c537005a003c017803100c2009a018c009041600bc0318537005a193409481c5038e4baa017c213005a0184305402d8002056413c819b0a6e0a74004802d0572003c017802b061a0cec2ae81ab2bad00be000815907fe0a14120402d801e000434181bf0a6e0c2c0218114801f000410f800f005a174429b8301029d003e29b819b0c9a19ac007402d8aba000401785d1100a128434182a30ae600b2017c6bb0a6e003a016c3530012082c09086cf0ece40ec44a844912d2064a013c19d0515003e11c86d080171e0c83a4001842a00040058641033d00060078001005a015c007802f00ae082c0058027000200c4106828500c500c602b820b0a360dcc16d82d11f7e40747899083007202fc04b8447086a05ba017c56504620122016c0d70382039c36780a68053130428b401b8fee00aa007c00b004e143c29d864b049a015c1188151035a181c301955f271a03b4360877d00ca13340e18ee7002e005427f820d036e0bd41d5400b80ae06b402b8231004e015c1058001001e00b40058029003600ac475802f006601dc03c843508c639cc839850120e1006e0c386310c9e0a443a8925b003608dc018806905aa10a2018c2e1021e0a2c721807107c247e200dc7510036061c318864f0522496c0e8803305c2043c1458e430cc601c40e991f90082017c4cc84e701bd00be0c386310c9e0a4402b83ff01c623ac0199135006e00bc1938fdb06920b94323806d08f23f52017c3ff0416109c21a821b00da058444884792085002e0138187005a18c4327800f00ae082c000800b05c200cc0349135085200dc015805d005e01dc036847920ea109c10d8161208500be21a903906922222005c027005a05540138001014a1a9c005939c805b003c013802f004e015c10580010062090409f8063027201dc01682530fee11fc061402f805a0b8435d86d0805b1a0c11c81bf1de5003e0138001001e00b4318864f030e18042d8802f05c200cc0349135231201342d0402f801e18042d88027000200b401783230a1e013651a90592156159409d402f804e061c318864f0522000417f85a1028a19cc1f781ba805b18042d8894d05f1003e3c1877f004e0004007850f240214ec2dc802d00660b82007c027005e003c2b280e700931cf40f5815c805f009c000802f05c200cc29d8513009100be318877f004e000401784bd0093063c9ce8154805f009c000852f005a160c2778049022200a2016c41d1569009e06580270c82066c335402781960004013814706e614e413c93d500dd009e29c800101964f540169039004e00ba016c351068201da013c0cb0012082c0d28101089203ec9b58f0d018a032c0648081044600b423b858901b5000601380850196193c0c3808900e601d4000804d00660b540348047226a01548c480990852127c0c5409980ae082c318802b084e10d410d80e7013222c40474099852205ec3fe404d8002021401380cb0ec20552000c08500ae18c401380cb030e193c026800105fe44d415c95270b5a00dc0c5826502a901ce044808500ae18c401380cb030e193c026802900e6000417f91350572549c2d6803703160992039c325065a1d8401980690b2a44d4039842902ed0226026802700ae060c1ee9039211a0ae43c186c720ea130c0734085804e013400480890306026404286c70571026681c83dd06a2039a044c04d004e022401080090416112407d8101034a021415c8751094e4f14041848f019208847794083894e1d449e280832a2203c41218223079216fc44640838102020c24740898012082c22480fb0202069412c834f20b20ae4070868d072a5524397882f019a0c7c15283cf032a01141454027809a085c10480090416021415c80270892022409e80f9061602640e7402780620aac6ca83ab01c2009c2568683026202ba044c2170012082401080850572082c19d81a508922d5c073940702550216004820b009a180484690ab0b6611242b280e901cd01562ef853a809b03cc0268217031d013602682090c8219ec0d9404d8c8206cc03086bb027e09043118683010a013402a81f2810b08040c88641045e09b419980f101d6250404d40618c8206cc0e280d080bb1964141866e809f0a7c015404b914a021a000c04b042e0d7c027800100ba0394019857103be13bc32280211d120184042405d81120004025835f042e039402e8339059e19cc79a81171e250176025835f0ce6012c184800101ca0224025835f05c6429c7f48f35203a195c02e91370ff21ea411f83d101c102260258571042d000602582170ae2012c027835f042e098c072800100960d7c1b78216809f012c10b80e5009e012404483110ae200048b6814a81130224025835f0ce50226025835f042e03940198021009215c4744404b81ca00cc0be81a7009601240ed85968097069c019804b0112041c4bc819c820f069c025808904960c6a044c0e527d6180a025c17d04b2038401981a702fa046c2cb82590c96012c044896305c2049419b8061020d04960d380e50c9612b40f184ec811305c40c380891911046e072817d04b2192c019804b040605c4092872312624ea44bc811a824b00cc072817d034e192c025820302e2))) (q (ReplayFast.packedGroup 6 0x7c001807d0416053402e802304a20f941f0801b086a20f2011d36700463ed403781690051013e001820b009e017637a8140809f002c038806305a2000c1d1804f00de427c7e0901f1e2a18ec002404f8746018c03882d1003e18e4024d01d1e263efc002c0970009002e00f800300c6082c039800b05ae026431c864b0dea0504024805500ba00e4827804f0da90176032856b0be63c4c84186d51f7e381c84e8e09000a1d6c44d851d012a1772024c073041601f4001801f0016018c16b80990c72192c0248055804a001a024c55d0dea050403182d70daa0124003804f913221fc1ab834900420fbc379804f237e026a027c8970caa502405e940100fd012677590551f42355c0b68f28807b00f422383b300ca3b147df851f1f7900f67248fdb1f6604bc1d690628017002c017c20b0dea000a005c2e1003e00bc01e800b209e1314841400b804a007c0a4828b003e0124012807d0422013c81c90890986002c988404f803e13142609055208601bc194815a809342342629058807b0b8403181410006082c039803900d21e7201cc56b280202c2017c2e1015a01cc01780650ade00e442c88970da900e6032856f26461494a0e912a805f0b840018063041601cc063800f000d007e03e9516800f50040894003807a000c01080070c820a041438098800f000c010803d00e6001c78c801f050a04b482b401f824e3a4a003c03900060084031820d007a01ec039908b20ae01240a0802f000e193413f826900de3a4c7f6839f2159001e84582e11f8a001c02783a520da04bca60828b048e007a024c03900ca000c0108063041a00f4105807304360fbc04c80c30c96500438e9437225500e6001802100c60834039908b098a415a001c03d00c6082c0398049006201941ab805520ae0b6c168908b1f8a3c640018039086a111c02f902480ab09640404049841617cc12c803d00c6015419d835906ae0584024808f0e721d7445c81cd00ba039a024c25900c6082c39a88a90caa012c05e80490cfa022a02ec2110341015639a88af113615ac36e403da3ba02b432a820b0ebe01d401e80550ad607da02ac20b00ca111c0a08063018e0b5c038807d00e6545c03280852162415c15c835706920084046805d00a901d6018856f03ed01ce0398074810750f4073407380c601cc034c1df12c9012e98e803d8e7e10d41b58064806b459c0414031804a0192016c093016d00ae03c95b30679009601a802506b607d40f68175015605e4018820b0dba225440087cb0f66054c025802d039200ac067828d0d52036449d4031815605e412e8031019e054c233919a806b15bc0fa8068804b07d4012835b2386047c03481530ca2082caf28791006a00f437f870306d2033c4de815c804b0d6c8e1802503ea07b40a980af02ea12bc0ee40b18de601aa057c06902a61944179820a814f0974046400180020762052c0010a7d028600084e8813b0004b16409b8002060204cc00101f90236000825a8117000419f4089800205aa043c00106090216000839881070004207404180020102040c001297d01f600094b280f70004a4f4075800252ba039c001294d01c600094a280df00049c2406b80020fa2034c0010e35019e000818480cb000405c40638002068a030c7410e7202c202bd049098a41f2007d2810003003c02b823100ae082c000806103ea06ba030c09f295205d202fc09702dd003e29b800e8057164c015405d810600aa02ac08b005501361ff94f4809706e40154049832e00aa023d66d005501163aa802a80870ffc081404190ba00aa01bc8c5005500c6392802a805f0ffc213402daafa00aa00fc48d005500760da802a803347c40154017977600aa00ac1b10055004e24f802a80231294015400f801e18c400a8013001e0004008807b002e0d7c09382dd02663bc400c874f00ae082c3358c3b005610d404f4017800201ec2b981990001004600a80130ae6003c2ae8001002e0074033820b0cd6196400f8287007e053c0088e61021a072c0e0401f86be30ec0a7802b01b2007c07384f5235643dc8bf88af02820fbc8df80c2803f0d6c21a8e60803b15cc007801d0c9e467200ec001001e15cc00e835f002204640fa815e803b00fc09082871cd1005e00a80130ae6003c00080171c46006474a811706be17fc718810d0b92007407f8e90803b04346d280bb0f023a0c8ae810502160a7cabe4017802600542b9800f000200641af81210d9e3a4200ac0570002004c010807d0ce6574cadc8e23022e0ae41148e3101c20c5418c830b2a9204dc01540138002023403a85730002004c01f93e103ad004e0098057001e15cc2ae800106be061c1058075002a0504462802b0e7e005c1ad8435207d005e04f801d03d2154c03640158dea1cd445488af0caa43dc3af91ab088e039a009c01f001e193c02b8001011a005c0b9802f002616e42c384ff048a19a43fe82b88027000404685ff00ae003c327801702e6012c023802d06be17444558045002a004c017820b0aba1d3c018800702820fbc1e78f03116a059c25880370d525414089809d130d00c602b800f0c9e15cc2ae86ed291e310ca82874d281e1aa445a85c503aa00da017c0010512023200fc001011a0a2402b800f0c9e000400b8173007e14b400f8ded000200fc2ff85730096004c02381bd0142) (q (ReplayFast.packedGroup 5 0x225c32a804a8023002c0618001011e1c7400880d32256160c2e392110416010403180130c060394a904013801617cc8c3804a8023000c0058001011e01b4af287910dda027c0f48607267a0844895860901cd002610880e68003027c3b88009000204746588076801f15ac00540098012002c061871f00021dc40b1806d03d24df400740098016000403680090e3207a466f800fa886039c02c912a8013000c005801300120074130871902824b74895933d0b8e1db499d40018002003c006842d00ee169c89780c2801b03dc00685e7042256a4301400f8016000466f80e68003005405580c300020034073800f00ee03d400c400f89024df4005400d842203dc6ac86028003002c05580c30ee2003c05680b3001a005412e8011008e02f4105804500020cec045400f801602ac061871f001a097403080470416039c2f99270801b02d403b400b80ca00d4002820b000e029438c8733114e1f2ca0b9425014d001eaf287ed04ae1bb42ae8832800b1d64001c00b000e1574002864d00de018c01982db0472007c001820b00e61bd40a0821b077600841ab888f20963fec81886dd20720ae420288992802059443f91bf0111002e001820b0226001401980732801001e002806305b6007c0178141043600cc001820b00e61bcca008a070072413a002c0050c9601cc00780a100a654c2002c0050d52007c00180630416001c005820d001a37ec6fb818300ba082c03983ef0de6500410888d3140631dc06e400d800e018c005820d04b2000c00f801b000a1aa410580730dea1bcc377814107de008c0fc87e7001a0df4a00811301aa234c501843507b608d40fd828b0d5e01fc01b80bd010d003600f820b0006002c37a807304b2018c01181f90fba1ef488886ef000e083400d8005005257d482c906f0526409c16b8f1b005a02dc79b8091001a050c0ff8027009900a610580030de601cc15c9401022610d40bf91671665008e001801f0016001c031820d041601cc7d09401098a044a005c00b0041006e31e863b1f79002e00180732802082c00586f30ad601aa005c003000e01cca00812906ae082c005821100361bcc501401b8dba227c42a801b11de037200dc6dd113e215444b90e1280e019c26e94412845002e003801f0006018c1058073209e0b440388022800f082c012800300e6001a002c00304161bd400d864b00de002c038806305a2007c001820b0de200a401890231f86001478b40318ade00c2014c0630c9601bc07290a68037000c105807300aa000c10580730036001a011c03d1f7e18fc024401b8006082c039801b0072013a00dc00b00c60834010821705a2) (ReplayFast.packedGroup 4 0x280010016000c38c873310fe2574008873c800b0024002400380060004005800700220cf2000c0030012002c007800d000e000408481230e1e17e400e84f5014609d412e8043015204d439986e310be37c42d588a7115e005c2bf86b30d5a45e487b866110e6141c3f8805a80030024001800d001e004c00d80ab04ba03bc000803a8027004c90d400b80120014007800b02be057400a94388017000c3c8811f031a1d140c485a10d525794376800f00321b5450189831131001610880048003002c6bb8000803b4f3c005401b958a000200cd2ff0015005e26f800a802b1434005401388ca0002002c001004a0004005856b000a00540098157013a015c26e800d00a10016009801501ee03e403c80050002002c2b5834904162b14829879106790056002800b0002018c1068021042e082c00987ed001a15ac1c3802a8027459c000401183d60002004c02500030044000808f001243cc00140098002023c0088009002e000a004c00b002a1aa40088001011e004c8958019041621bc3f6809f00da07a42af80088033002c009941f2255004e00580150d52000404785c7223e082c0098082802b000404782570005004e00580630be61a9c2ae821101ca00fca0086dd0dda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37446 : (runProg 6 (evenMask 217) (s37446,get4 s37446 0) p37446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6617 := (m.poolC false [30, 54] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h36 h56 h60 h64 h76 h78 h92 h94 h110 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s37446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7579 u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4778,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,Z5252,Z1467,Z1467⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6609 u52 52),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z173,Z3733,(R (R Z7781 u64 64) u94 94),Z173⟩,⟨(R u92 Z1030 92),(R (R Z4915 u76 76) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1590,Z5402,Z1590,Z1590⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6857,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z343,(R Z4078 u76 76),Z343,Z343⟩,⟨Z1166,(R Z5010 u76 76),Z1166,Z1166⟩,⟨(R u36 Z1850 36),Z5559,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨Z2989,(R Z7007 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4442,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1275,(R Z5125 u78 78),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5773,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3242,(R (R Z7286 u52 52) u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨Z923,Z4806,Z923,Z923⟩,⟨Z1510,Z5291,Z1510,Z1510⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7825 u52 52),(R u65 Z227 65)⟩,⟨Z1077,(R Z4938 u76 76),Z1077,Z1077⟩,⟨Z1610,Z5444,Z1610,Z1610⟩,⟨(R (R u118 Z2783 118) u120 120),Z6895,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z360,(R Z4136 u78 78),Z360,Z360⟩,⟨Z1188,(R Z5057 u78 78),Z1188,Z1188⟩,⟨(R Z1964 u54 54),Z5606,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u107 Z3037 107),(R Z7098 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z576 16),Z4560,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1306,(R Z5150 u78 78),Z1306,Z1306⟩,⟨Z2205,Z6007,Z2205,Z2205⟩,⟨Z3322,(R Z7429 u52 52),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7660,(R u1 Z45 1)⟩,⟨Z967,Z4837,Z967,Z967⟩,⟨Z1529,Z5330,Z1529,Z1529⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6784 u94 94),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z273,Z3877,Z273,Z273⟩,⟨Z1106,(R Z4959 u76 76),Z1106,Z1106⟩,⟨(R u16 Z1628 16),Z5482,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2830,Z6938,Z2830,Z2830⟩⟩,⟨⟨Z385,(R Z4168 u78 78),Z385,Z385⟩,⟨(R u56 Z1205 56),(R Z5077 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2018,Z5657,Z2018,Z2018⟩,⟨(R u45 Z3121 45),(R Z7197 u52 52),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4734 u76 76),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6226,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3418,Z7476,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7698 u94 94),(R u65 Z115 65)⟩,⟨Z1001,Z4882,Z1001,Z1001⟩,⟨Z1574,Z5365,Z1574,Z1574⟩,⟨(R u113 Z2613 113),(R Z6820 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z3996,Z315,Z315⟩,⟨(R Z1142 u94 94),(R Z4983 u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u36 Z1745 36),Z5521,(R u36 Z1745 36),(R u36 Z1745 36)⟩,⟨(R u49 Z2902 49),(R Z6970 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4274,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1229,(R Z5101 u78 78),Z1229,Z1229⟩,⟨(R u56 Z2052 56),Z5710,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3181 u64 64),Z7246,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4754 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1388 92),Z5220,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),(R Z6430 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3491,(R (R Z7538 u64 64) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7599 u94 94),(R u1 Z8 1)⟩,⟨Z883,Z4785,Z883,Z883⟩,⟨Z1475,Z5260,Z1475,Z1475⟩,⟨(R u49 Z2490 49),(R Z6655 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3756,(R (R Z7788 u52 52) u94 94),(R Z190 u100 100)⟩,⟨(R u92 Z1035 92),(R Z4922 u76 76),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1594,Z5420,Z1594,Z1594⟩,⟨(R u113 Z2720 113),(R Z6869 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,(R Z4090 u76 76),Z348,Z348⟩,⟨Z1176,(R Z5015 u76 76),Z1176,Z1176⟩,⟨(R (R (R u36 Z1863 36) u44 44) u52 52),Z5570,(R (R (R u36 Z1863 36) u44 44) u52 52),(R (R (R u36 Z1863 36) u44 44) u52 52)⟩,⟨(R Z2993 u124 124),Z7013,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4466,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1283,(R Z5130 u78 78),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5817,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3260 u111 111),(R Z7406 u52 52),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7631 u64 64),(R u65 Z31 65)⟩,⟨Z928,Z4814,Z928,Z928⟩,⟨(R Z1516 u94 94),Z5312,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6730 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R Z7835 u52 52),(R u65 Z237 65)⟩,⟨Z1089,(R Z4942 u76 76),Z1089,Z1089⟩,⟨Z1614,Z5453,Z1614,Z1614⟩,⟨Z2787,Z6903,Z2787,Z2787⟩⟩,⟨⟨Z365,(R Z4146 u78 78),Z365,Z365⟩,⟨Z1192,(R Z5061 u78 78),Z1192,Z1192⟩,⟨(R Z1968 u54 54),Z5611,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u107 Z3045 107),(R Z7113 u52 52),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4582,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1314,(R Z5165 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2222 43),Z6042,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3328,Z7442,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7667,(R u65 Z65 65)⟩,⟨Z972,Z4847,Z972,Z972⟩,⟨Z1534,Z5341,Z1534,Z1534⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6794,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R Z1117 u54 54),(R Z4966 u76 76),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u92 Z1656 92),Z5492,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2834 u120 120),Z6944,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z392,(R Z4186 u78 78),Z392,Z392⟩,⟨(R u56 Z1210 56),(R Z5082 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2025,Z5665,Z2025,Z2025⟩,⟨(R u109 Z3139 109),(R Z7210 u52 52),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z696,(R Z4738 u76 76),Z696,Z696⟩,⟨(R u92 Z1348 92),Z5201,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2297 45),Z6302,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3436,Z7489,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R (R Z7704 u64 64) u94 94),(R u65 Z125 65)⟩,⟨(R u92 Z1017 92),Z4893,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1578,Z5372,Z1578,Z1578⟩,⟨Z2626,Z6826,Z2626,Z2626⟩⟩,⟨⟨Z328,Z4010,Z328,Z328⟩,⟨Z1151,(R Z4990 u76 76),Z1151,Z1151⟩,⟨(R Z1778 u100 100),Z5526,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2937 113),Z6976,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,Z4330,Z455,Z455⟩,⟨Z1235,(R Z5105 u78 78),Z1235,Z1235⟩,⟨(R u56 Z2059 56),Z5726,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3185,(R Z7259 u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u16 Z782 16),(R Z4758 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1395 92),Z5229,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2327 109),(R Z6458 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3498,(R Z7552 u52 52),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R (R Z7604 u64 64) u94 94),(R u65 Z19 65)⟩,⟨Z904,Z4793,Z904,Z904⟩,⟨Z1489,Z5269,Z1489,Z1489⟩,⟨(R u49 Z2495 49),(R (R Z6687 u52 52) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3774,(R (R Z7796 u64 64) u94 94),Z194⟩,⟨Z1063,(R Z4926 u76 76),Z1063,Z1063⟩,⟨Z1602,Z5425,Z1602,Z1602⟩,⟨(R u118 Z2769 118),(R Z6875 u52 52),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z352,(R Z4114 u76 76),Z352,Z352⟩,⟨Z1180,(R Z5034 u76 76),Z1180,Z1180⟩,⟨(R u109 Z1924 109),Z5586,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2997,(R Z7021 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u43 Z531 43),Z4508,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1292,(R Z5137 u78 78),Z1292,Z1292⟩,⟨(R Z2176 u44 44),Z5841,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u112 Z3293 112),Z7415,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,(R Z7638 u52 52),(R u1 Z36 1)⟩,⟨Z933,Z4824,Z933,Z933⟩,⟨Z1521,Z5317,Z1521,Z1521⟩,⟨(R u113 Z2518 113),(R Z6743 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3863,(R (R Z7848 u52 52) u64 64),Z262⟩,⟨Z1094,(R Z4950 u76 76),Z1094,Z1094⟩,⟨Z1618,Z5462,Z1618,Z1618⟩,⟨(R u56 Z2792 56),Z6910,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z369,(R Z4151 u78 78),Z369,Z369⟩,⟨Z1196,(R Z5066 u78 78),Z1196,Z1196⟩,⟨(R u118 Z1979 118),Z5631,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R (R Z7140 u52 52) u94 94),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4588,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1324,(R Z5176 u78 78),Z1324,Z1324⟩,⟨(R u107 Z2226 107),(R Z6066 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R Z7455 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7676,(R u65 Z69 65)⟩,⟨Z984,Z4853,Z984,Z984⟩,⟨Z1538,Z5351,Z1538,Z1538⟩,⟨(R u113 Z2557 113),(R Z6801 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3885,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1125 118),(R Z4971 u76 76),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5508,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2838 u120 120),Z6960,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4212,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1216 56),(R Z5089 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2041,Z5681,Z2041,Z2041⟩,⟨(R u109 Z3147 109),Z7225,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z750,(R Z4743 u76 76),Z750,Z750⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z6350,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,(R Z7507 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R Z7769 u94 94),(R u65 Z130 65)⟩,⟨Z1022,(R (R Z4906 u76 76) u78 78),Z1022,Z1022⟩,⟨Z1582,Z5380,Z1582,Z1582⟩,⟨(R (R Z2678 u100 100) u124 124),Z6833,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,⟨Z1155,(R Z4995 u76 76),Z1155,Z1155⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨(R u60 Z2957 60),(R Z6981 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z475,Z4382,Z475,Z475⟩,⟨Z1244,(R Z5113 u78 78),Z1244,Z1244⟩,⟨(R u56 (R u36 Z2068 36) 56),Z5742,(R u56 (R u36 Z2068 36) 56),(R u56 (R u36 Z2068 36) 56)⟩,⟨Z3211,(R (R Z7264 u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z789 16),(R Z4766 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u92 Z1444 92),Z5237,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2336 45),(R Z6513 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,(R Z7565 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7613 u52 52),(R u65 Z23 65)⟩,⟨Z908,Z4800,Z908,Z908⟩,⟨Z1504,Z5276,Z1504,Z1504⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R (R Z7811 u52 52) u64 64),(R u1 Z206 1)⟩,⟨Z1068,(R Z4931 u76 76),Z1068,Z1068⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u118 Z2779 118),Z6886,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z356,(R Z4126 u78 78),Z356,Z356⟩,⟨Z1184,(R Z5041 u76 76),Z1184,Z1184⟩,⟨Z1939,Z5596,Z1939,Z1939⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7029 u52 52),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4548,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1301,(R Z5142 u78 78),Z1301,Z1301⟩,⟨Z2201,Z5978,Z2201,Z2201⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7422 u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R (R Z7655 u52 52) u94 94),(R u1 Z41 1)⟩,⟨Z957,Z4828,Z957,Z957⟩,⟨Z1525,Z5326,Z1525,Z1525⟩,⟨Z2522,(R Z6759 u52 52),Z2522,Z2522⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨Z1098,(R Z4954 u76 76),Z1098,Z1098⟩,⟨Z1622,Z5467,Z1622,Z1622⟩,⟨(R u56 Z2797 56),Z6933,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4164 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1200,(R Z5073 u78 78),Z1200,Z1200⟩,⟨(R u118 Z1988 118),Z5641,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u45 Z3108 45),Z7189,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z673 16),Z4688,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1330 u28 28),(R Z5192 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2232 107),Z6094,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3385,(R (R Z7460 u64 64) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R (R Z7681 u52 52) u64 64),(R u1 Z89 1)⟩,⟨Z989,Z4861,Z989,Z989⟩,⟨Z1544,Z5356,Z1544,Z1544⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,(R Z3980 u78 78),Z300,Z300⟩,⟨Z1133,(R Z4978 u76 76),Z1133,Z1133⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5514,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z6965,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),Z4232,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1220 56),(R Z5094 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2047 u111 111),Z5696,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3158,Z7232,Z3158,Z3158⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4750 u76 76),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1383 u28 28),Z5212,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2310 45),Z6418,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3465,(R Z7533 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3718,(R Z7774 u94 94),Z158⟩,⟨(R u92 Z1026 92),(R (R Z4910 u76 76) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1586,Z5395,Z1586,Z1586⟩,⟨(R u49 Z2694 49),(R (R Z6851 u52 52) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z336,(R Z4056 u76 76),Z336,Z336⟩,⟨Z1160,(R Z5002 u76 76),Z1160,Z1160⟩,⟨(R u107 Z1828 107),Z5544,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2965,(R Z7002 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z484,Z4416,Z484,Z484⟩,⟨(R Z1252 u120 120),(R Z5117 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u112 Z2090 112),Z5766,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R Z3236 u64 64),(R Z7273 u52 52),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4771,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),Z5245,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6582 u52 52) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z7586,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4782,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,Z5256,Z1468,Z1468⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z6610 u52 52),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z179,Z3735,(R (R Z7782 u52 52) u94 94),Z179⟩,⟨Z1031,(R (R Z4919 u76 76) u78 78),Z1031,Z1031⟩,⟨Z1591,Z5406,Z1591,Z1591⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6858 u52 52),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z344,(R Z4080 u76 76),Z344,Z344⟩,⟨Z1167,(R Z5011 u76 76),Z1167,Z1167⟩,⟨(R (R (R u36 Z1858 36) u44 44) u52 52),Z5560,(R (R (R u36 Z1858 36) u44 44) u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52)⟩,⟨Z2990,(R (R Z7008 u64 64) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4444,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1276,(R Z5126 u78 78),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5777,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3246,(R Z7291 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7624 u52 52),(R u65 Z28 65)⟩,⟨Z924,Z4811,Z924,Z924⟩,⟨(R Z1513 u94 94),Z5292,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2511 113),(R Z6726 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3848,(R (R Z7826 u52 52) u64 64),(R u65 Z231 65)⟩,⟨Z1078,(R Z4939 u76 76),Z1078,Z1078⟩,⟨Z1611,Z5446,Z1611,Z1611⟩,⟨(R (R u118 Z2784 118) u120 120),(R Z6896 u52 52),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4138 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1189,(R Z5058 u78 78),Z1189,Z1189⟩,⟨Z1965,Z5607,Z1965,Z1965⟩,⟨(R u107 Z3041 107),(R Z7109 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4564,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1307,(R Z5151 u78 78),Z1307,Z1307⟩,⟨(R Z2206 u110 110),(R Z6009 u52 52),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3324,Z7432,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R Z7662 u52 52),(R u65 Z62 65)⟩,⟨Z968,Z4838,Z968,Z968⟩,⟨Z1530,Z5334,Z1530,Z1530⟩,⟨(R u113 Z2550 113),Z6787,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨Z1107,(R Z4960 u76 76),Z1107,Z1107⟩,⟨(R u16 Z1633 16),Z5486,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2831,Z6940,Z2831,Z2831⟩⟩,⟨⟨Z386,(R Z4182 u78 78),Z386,Z386⟩,⟨Z1207,(R Z5078 u78 78),Z1207,Z1207⟩,⟨Z2020,Z5661,Z2020,Z2020⟩,⟨(R u45 Z3125 45),Z7200,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4735 u76 76),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1342,Z5197,Z1342,Z1342⟩,⟨(R u107 Z2240 107),(R Z6229 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3420,(R Z7480 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R (R Z7700 u52 52) u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4883,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1575,Z5366,Z1575,Z1575⟩,⟨(R u113 Z2614 113),Z6821,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3998,Z318,Z318⟩,⟨Z1148,(R Z4984 u76 76),Z1148,Z1148⟩,⟨Z1756,Z5522,Z1756,Z1756⟩,⟨(R u113 Z2921 113),(R Z6973 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1230,(R Z5102 u78 78),Z1230,Z1230⟩,⟨Z2053,Z5711,Z2053,Z2053⟩,⟨(R (R Z3182 u54 54) u64 64),(R Z7247 u64 64),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4755 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1390 92),Z5221,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3493,(R Z7541 u52 52),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R (R Z7600 u52 52) u94 94),(R u1 Z9 1)⟩,⟨Z894,Z4787,Z894,Z894⟩,⟨Z1477,Z5262,Z1477,Z1477⟩,⟨(R u49 Z2491 49),(R Z6677 u52 52),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R (R Z7789 u52 52) u94 94),(R (R Z191 u76 76) u100 100)⟩,⟨Z1038,(R Z4923 u76 76),Z1038,Z1038⟩,⟨Z1599,Z5421,Z1599,Z1599⟩,⟨(R u113 Z2725 113),Z6871,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z349,(R Z4092 u76 76),Z349,Z349⟩,⟨Z1177,(R Z5019 u76 76),Z1177,Z1177⟩,⟨Z1890,Z5571,Z1890,Z1890⟩,⟨(R Z2994 u124 124),Z7014,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨Z1284,(R Z5131 u78 78),Z1284,Z1284⟩,⟨Z2155,Z5826,Z2155,Z2155⟩,⟨(R Z3261 u111 111),Z7411,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,(R Z7632 u64 64),(R u65 Z32 65)⟩,⟨Z930,Z4815,Z930,Z930⟩,⟨(R Z1517 u94 94),Z5313,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2515 113),Z6736,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R (R Z7836 u52 52) u64 64),(R u65 Z239 65)⟩,⟨Z1090,(R Z4944 u76 76),Z1090,Z1090⟩,⟨Z1615,Z5454,Z1615,Z1615⟩,⟨(R u56 Z2789 56),Z6904,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z366,(R Z4148 u78 78),Z366,Z366⟩,⟨Z1193,(R Z5062 u78 78),Z1193,Z1193⟩,⟨(R Z1969 u54 54),Z5615,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z3047 u124 124),(R Z7117 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4584,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1315,(R Z5166 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2223 43),Z6050,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3335,(R Z7443 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7668 u52 52),(R u65 Z66 65)⟩,⟨Z980,Z4848,Z980,Z980⟩,⟨Z1535,Z5342,Z1535,Z1535⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6797 u94 94),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R Z1118 u54 54),(R Z4967 u76 76),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R u92 Z1658 92),Z5493,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R Z2835 u120 120),(R Z6945 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z395,(R Z4187 u78 78),Z395,Z395⟩,⟨(R u56 Z1211 56),(R Z5086 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2032,Z5666,Z2032,Z2032⟩,⟨(R u109 Z3141 109),Z7215,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z724,(R Z4739 u76 76),Z724,Z724⟩,⟨(R u92 Z1349 92),Z5202,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2298 45),(R Z6314 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3437,(R Z7496 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R Z7718 u52 52),(R u65 Z126 65)⟩,⟨Z1018,Z4903,Z1018,Z1018⟩,⟨Z1579,Z5374,Z1579,Z1579⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6827,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,Z4012,Z329,Z329⟩,⟨Z1152,(R Z4991 u76 76),Z1152,Z1152⟩,⟨(R Z1779 u100 100),Z5530,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2942,(R Z6977 u52 52),Z2942,Z2942⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨Z1238,(R Z5107 u78 78),Z1238,Z1238⟩,⟨(R u56 (R u36 Z2061 36) 56),Z5732,(R u56 (R u36 Z2061 36) 56),(R u56 (R u36 Z2061 36) 56)⟩,⟨(R u118 Z3186 118),(R (R Z7260 u52 52) u94 94),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4760 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1412,Z5233,Z1412,Z1412⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6470,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3500,(R Z7558 u52 52),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7607 u52 52),(R u65 Z20 65)⟩,⟨Z905,Z4797,Z905,Z905⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨(R u49 Z2496 49),(R Z6705 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R Z7798 u52 52),(R u1 Z195 1)⟩,⟨Z1064,(R Z4927 u76 76),Z1064,Z1064⟩,⟨Z1603,Z5429,Z1603,Z1603⟩,⟨(R u118 Z2770 118),(R Z6876 u52 52),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z353,(R Z4116 u76 76),Z353,Z353⟩,⟨Z1181,(R Z5035 u76 76),Z1181,Z1181⟩,⟨(R u109 Z1925 109),Z5587,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2998 u124 124),(R Z7022 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4514,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1293,(R Z5138 u78 78),Z1293,Z1293⟩,⟨(R Z2177 u44 44),Z5842,(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z3294,Z7417,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,(R Z7652 u94 94),(R u1 Z37 1)⟩,⟨Z934,Z4825,Z934,Z934⟩,⟨Z1522,Z5320,Z1522,Z1522⟩,⟨(R u113 Z2519 113),(R Z6747 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3864,(R Z7852 u64 64),Z263⟩,⟨Z1095,(R Z4951 u76 76),Z1095,Z1095⟩,⟨Z1619,Z5463,Z1619,Z1619⟩,⟨(R u56 Z2793 56),(R Z6912 u52 52),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4152 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1197,(R Z5067 u78 78),Z1197,Z1197⟩,⟨(R u118 Z1981 118),Z5632,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R Z7142 u94 94),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4644,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1325,(R Z5177 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2228 107),Z6074,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,(R (R Z7456 u52 52) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7677 u64 64),(R u65 Z70 65)⟩,⟨Z985,Z4857,Z985,Z985⟩,⟨Z1539,Z5352,Z1539,Z1539⟩,⟨(R u113 Z2558 113),Z6806,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3974 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,(R Z4972 u76 76),Z1127,Z1127⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5509,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2850 56),(R Z6962 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z402,Z4216,Z402,Z402⟩,⟨(R u56 Z1217 56),(R Z5090 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2043 u111 111),Z5685,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u109 Z3150 109),(R Z7226 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z761,(R Z4744 u76 76),Z761,Z761⟩,⟨Z1371,Z5209,Z1371,Z1371⟩,⟨(R u45 Z2306 45),Z6402,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R Z7511 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3713,(R Z7770 u94 94),Z139⟩,⟨(R u92 Z1023 92),(R (R Z4907 u76 76) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1583,Z5381,Z1583,Z1583⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6848 u94 94),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,⟨Z1157,(R Z4996 u76 76),Z1157,Z1157⟩,⟨Z1784,Z5536,Z1784,Z1784⟩,⟨(R u60 Z2958 60),(R Z6983 u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z478,Z4384,Z478,Z478⟩,⟨(R Z1249 u120 120),(R Z5114 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 Z2077 112),Z5752,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R Z3232 u64 64),Z7269,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4767 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1450 92),Z5239,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2337 45),(R Z6570 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3512,(R Z7569 u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7617 u64 64),(R u65 Z24 65)⟩,⟨Z920,Z4801,Z920,Z920⟩,⟨Z1506,Z5285,Z1506,Z1506⟩,⟨(R u113 Z2507 113),(R Z6722 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R Z7816 u64 64),(R u65 Z221 65)⟩,⟨Z1070,(R Z4935 u76 76),Z1070,Z1070⟩,⟨Z1607,Z5437,Z1607,Z1607⟩,⟨(R u118 Z2780 118),Z6888,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z357,(R Z4128 u78 78),Z357,Z357⟩,⟨Z1185,(R Z5045 u76 76),Z1185,Z1185⟩,⟨Z1943,Z5597,Z1943,Z1943⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7030 u52 52) u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4550,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1302,(R Z5146 u78 78),Z1302,Z1302⟩,⟨(R Z2202 u110 110),(R Z5994 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3317,(R Z7425 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7657 u94 94),(R u1 Z42 1)⟩,⟨Z958,Z4830,Z958,Z958⟩,⟨Z1526,Z5327,Z1526,Z1526⟩,⟨(R u49 Z2530 49),(R Z6763 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1100,(R Z4955 u76 76),Z1100,Z1100⟩,⟨Z1624,Z5471,Z1624,Z1624⟩,⟨Z2807,Z6934,Z2807,Z2807⟩⟩,⟨⟨Z380,(R Z4165 u78 78),Z380,Z380⟩,⟨Z1201,(R Z5074 u78 78),Z1201,Z1201⟩,⟨(R Z1991 u110 110),Z5642,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u45 Z3111 45),Z7190,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z676,Z4692,Z676,Z676⟩,⟨(R u92 Z1335 92),Z5193,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,(R Z7463 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,(R Z7686 u64 64),(R u1 Z91 1)⟩,⟨Z990,Z4862,Z990,Z990⟩,⟨Z1545,Z5361,Z1545,Z1545⟩,⟨(R u113 Z2603 113),(R Z6813 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3984,Z308,Z308⟩,⟨(R u118 Z1134 118),(R Z4979 u76 76),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1731,Z5515,Z1731,Z1731⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z6966 u52 52),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z406,Z4248,Z406,Z406⟩,⟨(R u56 Z1221 56),(R Z5095 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2048 u111 111),Z5697,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3165,(R Z7233 u52 52),Z3165,Z3165⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4751 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1384 u28 28),Z5214,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2311 45),Z6422,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3473,(R (R Z7534 u52 52) u94 94),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,(R (R Z7775 u64 64) u94 94),(R u36 Z159 36)⟩,⟨Z1027,(R (R Z4911 u76 76) u78 78),Z1027,Z1027⟩,⟨Z1587,Z5396,Z1587,Z1587⟩,⟨(R u49 Z2700 49),(R Z6853 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z340,(R Z4060 u76 76),Z340,Z340⟩,⟨Z1161,(R Z5004 u76 76),Z1161,Z1161⟩,⟨(R Z1833 u100 100),Z5545,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2971,(R Z7003 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z495,Z4420,Z495,Z495⟩,⟨(R Z1253 u120 120),(R Z5119 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2098 u100 100) u120 120),Z5767,(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,⟨Z3237,(R Z7278 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4772,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),Z5246,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6583 u52 52) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3522,(R Z7573 u52 52),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7597 u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,Z5257,Z1471,Z1471⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6617,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z188 u76 76),Z3738,(R Z7784 u94 94),(R Z188 u76 76)⟩,⟨(R u92 Z1032 92),(R (R Z4920 u76 76) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1592,Z5407,Z1592,Z1592⟩,⟨(R u113 Z2718 113),Z6863,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z346,(R Z4082 u76 76),Z346,Z346⟩,⟨Z1172,(R Z5013 u76 76),Z1172,Z1172⟩,⟨(R (R u36 Z1859 36) u44 44),Z5565,(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨Z2991,Z7009,Z2991,Z2991⟩⟩,⟨⟨(R Z509 u76 76),Z4462,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1279,(R Z5127 u78 78),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5778,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3252,(R Z7292 u64 64),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7625 u52 52),(R u65 Z29 65)⟩,⟨Z926,Z4812,Z926,Z926⟩,⟨(R Z1514 u94 94),Z5301,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2512 113),Z6728,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7831 u64 64),(R u65 Z232 65)⟩,⟨Z1082,(R Z4940 u76 76),Z1082,Z1082⟩,⟨Z1612,Z5448,Z1612,Z1612⟩,⟨(R u118 Z2785 118),(R Z6900 u64 64),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z363,(R Z4142 u78 78),Z363,Z363⟩,⟨Z1190,(R Z5059 u78 78),Z1190,Z1190⟩,⟨(R Z1966 u54 54),Z5609,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u107 Z3042 107),Z7110,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,Z4566,Z618,Z618⟩,⟨Z1312,(R Z5155 u78 78),Z1312,Z1312⟩,⟨(R u43 Z2216 43),(R Z6010 u52 52),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3325,(R Z7433 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7664,(R u65 Z63 65)⟩,⟨Z969,Z4839,Z969,Z969⟩,⟨Z1531,Z5338,Z1531,Z1531⟩,⟨(R u113 Z2551 113),(R Z6788 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨Z1109,(R Z4964 u76 76),Z1109,Z1109⟩,⟨(R u16 Z1639 16),Z5487,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2832,(R Z6941 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z389,(R Z4184 u78 78),Z389,Z389⟩,⟨(R u56 Z1208 56),(R Z5080 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,Z5662,Z2021,Z2021⟩,⟨(R u109 Z3134 109),(R Z7201 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4736 u76 76),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1343,Z5198,Z1343,Z1343⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6231 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3433,(R Z7481 u52 52),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7702 u94 94),(R u65 Z117 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4888,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1576,Z5367,Z1576,Z1576⟩,⟨(R u113 Z2616 113),Z6823,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z4002,Z320,Z320⟩,⟨Z1149,(R Z4985 u76 76),Z1149,Z1149⟩,⟨Z1774,Z5524,Z1774,Z1774⟩,⟨(R u113 Z2924 113),Z6974,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4288,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1232,(R Z5103 u78 78),Z1232,Z1232⟩,⟨(R u56 (R u36 Z2055 36) 56),Z5715,(R u56 (R u36 Z2055 36) 56),(R u56 (R u36 Z2055 36) 56)⟩,⟨(R Z3183 u54 54),(R Z7257 u94 94),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4756 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1391 92),Z5222,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,Z7543,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7602 u94 94),(R u1 Z12 1)⟩,⟨Z898,Z4788,Z898,Z898⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨(R u49 Z2492 49),(R (R Z6685 u52 52) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3769,(R (R (R Z7790 u52 52) u64 64) u94 94),(R (R Z192 u76 76) u100 100)⟩,⟨Z1042,(R Z4924 u76 76),Z1042,Z1042⟩,⟨Z1600,Z5423,Z1600,Z1600⟩,⟨(R u113 Z2726 113),Z6872,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,(R Z4096 u76 76),Z350,Z350⟩,⟨Z1178,(R Z5020 u76 76),Z1178,Z1178⟩,⟨(R u45 Z1892 45),Z5575,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2995 u124 124),(R Z7015 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4476,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1286,(R Z5132 u78 78),Z1286,Z1286⟩,⟨Z2174,Z5827,Z2174,Z2174⟩,⟨(R Z3262 u111 111),Z7412,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R Z7634 u94 94),(R u65 Z34 65)⟩,⟨Z931,Z4816,Z931,Z931⟩,⟨Z1518,Z5315,Z1518,Z1518⟩,⟨(R u113 Z2516 113),(R Z6739 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3861,(R Z7846 u52 52),Z247⟩,⟨Z1091,(R Z4945 u76 76),Z1091,Z1091⟩,⟨Z1616,Z5456,Z1616,Z1616⟩,⟨(R u56 Z2790 56),Z6905,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4149 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1194,(R Z5063 u78 78),Z1194,Z1194⟩,⟨(R u118 Z1972 118),Z5616,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R Z7119 u94 94),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4585,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1316,(R Z5171 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2224 43),Z6054,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3337,(R Z7453 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R Z7672 u64 64),(R u65 Z67 65)⟩,⟨Z981,Z4849,Z981,Z981⟩,⟨Z1536,Z5346,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6798,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨Z1122,(R Z4968 u76 76),Z1122,Z1122⟩,⟨Z1660,Z5497,Z1660,Z1660⟩,⟨(R Z2836 u120 120),(R Z6950 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z398,(R Z4188 u78 78),Z398,Z398⟩,⟨Z1213,(R Z5087 u78 78),Z1213,Z1213⟩,⟨Z2035,Z5670,Z2035,Z2035⟩,⟨(R u109 Z3143 109),(R Z7218 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4740 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1353,Z5206,Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z6330 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3454,(R Z7503 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7725 u52 52),(R u65 Z127 65)⟩,⟨Z1019,(R (R Z4904 u76 76) u78 78),Z1019,Z1019⟩,⟨Z1580,Z5375,Z1580,Z1580⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6828 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z330,Z4020,Z330,Z330⟩,⟨Z1153,(R Z4992 u76 76),Z1153,Z1153⟩,⟨(R Z1780 u100 100),Z5531,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4370,Z471,Z471⟩,⟨Z1239,(R Z5108 u78 78),Z1239,Z1239⟩,⟨(R u36 Z2062 36),Z5736,(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨(R u118 Z3195 118),(R Z7262 u94 94),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4761 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1440 92),Z5235,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2334 45),(R Z6474 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,(R Z7559 u52 52),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7609,(R u65 Z21 65)⟩,⟨Z906,Z4798,Z906,Z906⟩,⟨Z1491,Z5271,Z1491,Z1491⟩,⟨(R u49 Z2499 49),Z6713,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3826,(R Z7803 u52 52),(R u1 Z199 1)⟩,⟨Z1065,(R Z4929 u76 76),Z1065,Z1065⟩,⟨Z1604,Z5430,Z1604,Z1604⟩,⟨(R u118 Z2777 118),(R (R Z6877 u52 52) u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z354,(R Z4120 u76 76),Z354,Z354⟩,⟨Z1182,(R Z5036 u76 76),Z1182,Z1182⟩,⟨(R u109 Z1930 109),Z5591,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2999,Z7024,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),Z4516,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1296,(R Z5140 u78 78),Z1296,Z1296⟩,⟨(R Z2178 u44 44),Z5852,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u112 Z3300 112),(R Z7418 u52 52),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R Z7653 u94 94),(R u1 Z38 1)⟩,⟨Z936,Z4826,Z936,Z936⟩,⟨Z1523,Z5321,Z1523,Z1523⟩,⟨(R u113 Z2520 113),(R Z6755 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1096,(R Z4952 u76 76),Z1096,Z1096⟩,⟨Z1620,Z5465,Z1620,Z1620⟩,⟨(R u56 Z2795 56),Z6915,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4158 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1198,(R Z5071 u78 78),Z1198,Z1198⟩,⟨Z1982,Z5636,Z1982,Z1982⟩,⟨(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R Z7158 u52 52),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4652,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1326,(R Z5181 u78 78),Z1326,Z1326⟩,⟨(R u107 Z2229 107),(R Z6082 u52 52),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3378,(R Z7458 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R Z7679 u52 52),(R u65 Z71 65)⟩,⟨Z986,Z4858,Z986,Z986⟩,⟨Z1540,Z5353,Z1540,Z1540⟩,⟨Z2575,(R Z6809 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),(R Z3976 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1128 118),(R Z4973 u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5510,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64),Z6963,(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4224,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1218,(R Z5091 u78 78),Z1218,Z1218⟩,⟨(R Z2044 u111 111),Z5686,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u109 Z3151 109),(R Z7229 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z762,(R Z4745 u76 76),Z762,Z762⟩,⟨(R Z1381 u28 28),Z5210,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2307 45),Z6406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3460,(R Z7531 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3715,(R (R Z7771 u52 52) u94 94),Z141⟩,⟨(R u92 Z1024 92),(R (R Z4908 u76 76) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1584,Z5390,Z1584,Z1584⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6849 u94 94),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R Z4050 u76 76) u78 78),Z334,Z334⟩,⟨Z1158,(R Z5000 u76 76),Z1158,Z1158⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5540,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u60 Z2959 60),(R Z6987 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z481,Z4392,Z481,Z481⟩,⟨(R Z1250 u120 120),(R Z5115 u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2079,Z5761,Z2079,Z2079⟩,⟨(R Z3234 u64 64),(R Z7271 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4768,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5240,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2338 45),(R Z6574 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3517,Z7570,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7618 u52 52),(R u65 Z25 65)⟩,⟨Z921,Z4802,Z921,Z921⟩,⟨Z1507,Z5286,Z1507,Z1507⟩,⟨(R u113 Z2508 113),Z6723,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z7818 u52 52),(R u65 Z225 65)⟩,⟨Z1072,(R Z4936 u76 76),Z1072,Z1072⟩,⟨Z1608,Z5442,Z1608,Z1608⟩,⟨(R (R u118 Z2781 118) u120 120),Z6889,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4130 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1186,(R Z5046 u76 76),Z1186,Z1186⟩,⟨Z1950,Z5598,Z1950,Z1950⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7036 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4552,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1304,(R Z5147 u78 78),Z1304,Z1304⟩,⟨(R Z2203 u110 110),Z6005,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3318,Z7426,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7658 u94 94),(R u1 Z43 1)⟩,⟨Z959,Z4832,Z959,Z959⟩,⟨Z1527,Z5328,Z1527,Z1527⟩,⟨(R u49 Z2531 49),Z6780,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z271,Z3875,Z271,Z271⟩,⟨Z1101,(R Z4956 u76 76),Z1101,Z1101⟩,⟨Z1625,Z5472,Z1625,Z1625⟩,⟨Z2827,Z6935,Z2827,Z2827⟩⟩,⟨⟨Z382,(R Z4166 u78 78),Z382,Z382⟩,⟨Z1202,(R Z5075 u78 78),Z1202,Z1202⟩,⟨Z1996,Z5652,Z1996,Z1996⟩,⟨(R u45 Z3113 45),Z7191,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z679,Z4732,Z679,Z679⟩,⟨(R u92 Z1336 92),Z5194,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2234 107),Z6182,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3415,(R Z7469 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R Z7687 u64 64),(R u1 Z100 1)⟩,⟨Z992,Z4866,Z992,Z992⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨(R u113 Z2604 113),Z6816,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3986,Z309,Z309⟩,⟨(R u118 Z1137 118),(R Z4980 u76 76),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u36 Z1742 36),Z5519,(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64),Z6968,(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1222,(R Z5096 u78 78),Z1222,Z1222⟩,⟨Z2049,Z5707,Z2049,Z2049⟩,⟨(R (R Z3179 u54 54) u64 64),Z7236,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4752 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1385 u28 28),Z5215,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R Z7536 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3721,(R Z7776 u94 94),(R u36 Z160 36)⟩,⟨Z1028,(R (R Z4913 u76 76) u78 78),Z1028,Z1028⟩,⟨Z1588,Z5397,Z1588,Z1588⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6854 u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z341,(R Z4068 u76 76),Z341,Z341⟩,⟨Z1163,(R Z5005 u76 76),Z1163,Z1163⟩,⟨(R u36 Z1838 36),Z5549,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2978,(R (R Z7004 u52 52) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z505,Z4426,Z505,Z505⟩,⟨Z1254,(R Z5120 u78 78),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5768,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3239,(R Z7284 u52 52),Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4773,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z5247,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6590 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3524,Z7576,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R Z7598 u94 94),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4784,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1474,Z5258,Z1474,Z1474⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z6653 u52 52),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3739,(R (R Z7786 u64 64) u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R u92 Z1033 92),(R Z4921 u76 76),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1593,Z5417,Z1593,Z1593⟩,⟨(R u113 Z2719 113),(R Z6864 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,(R Z4084 u76 76),Z347,Z347⟩,⟨Z1175,(R Z5014 u76 76),Z1175,Z1175⟩,⟨(R (R (R u36 Z1862 36) u44 44) u52 52),Z5566,(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R (R u36 Z1862 36) u44 44) u52 52)⟩,⟨Z2992,(R Z7011 u52 52),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),Z4464,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1281,(R Z5128 u78 78),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3258 u111 111),(R Z7402 u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7626 u52 52) u64 64),(R u65 Z30 65)⟩,⟨Z927,Z4813,Z927,Z927⟩,⟨(R Z1515 u94 94),Z5302,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2513 113),Z6729,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R Z7834 u52 52),(R u65 Z233 65)⟩,⟨Z1083,(R Z4941 u76 76),Z1083,Z1083⟩,⟨Z1613,Z5452,Z1613,Z1613⟩,⟨(R (R u118 Z2786 118) u120 120),Z6902,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4144 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1191,(R Z5060 u78 78),Z1191,Z1191⟩,⟨(R Z1967 u54 54),Z5610,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u107 Z3044 107),Z7112,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4568,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1313,(R Z5156 u78 78),Z1313,Z1313⟩,⟨(R u43 Z2217 43),Z6034,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3326,(R Z7435 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7665,(R u65 Z64 65)⟩,⟨Z970,Z4843,Z970,Z970⟩,⟨Z1532,Z5339,Z1532,Z1532⟩,⟨(R u113 Z2552 113),Z6793,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨Z1112,(R Z4965 u76 76),Z1112,Z1112⟩,⟨(R (R Z1647 u28 28) u64 64),Z5488,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2833,Z6943,Z2833,Z2833⟩⟩,⟨⟨Z391,(R Z4185 u78 78),Z391,Z391⟩,⟨Z1209,(R Z5081 u78 78),Z1209,Z1209⟩,⟨Z2023,Z5664,Z2023,Z2023⟩,⟨(R u109 Z3137 109),(R Z7206 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z688,(R Z4737 u76 76),Z688,Z688⟩,⟨(R u92 Z1347 92),Z5200,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6298,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3434,(R (R Z7482 u52 52) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7703 u94 94),(R u65 Z118 65)⟩,⟨Z1016,Z4892,Z1016,Z1016⟩,⟨Z1577,Z5371,Z1577,Z1577⟩,⟨(R u113 Z2617 113),(R Z6824 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z4006,Z321,Z321⟩,⟨Z1150,(R Z4989 u76 76),Z1150,Z1150⟩,⟨Z1775,Z5525,Z1775,Z1775⟩,⟨(R u113 Z2928 113),Z6975,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4329,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1233,(R Z5104 u78 78),Z1233,Z1233⟩,⟨(R u36 Z2056 36),Z5716,(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨(R (R Z3184 u54 54) u64 64),(R Z7258 u94 94),(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4757 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1394 92),Z5225,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2326 109),(R Z6446 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R Z7545 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R Z7603 u94 94),(R u1 Z18 1)⟩,⟨Z899,Z4789,Z899,Z899⟩,⟨Z1488,Z5267,Z1488,Z1488⟩,⟨(R u49 Z2493 49),(R (R Z6686 u52 52) u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3773,(R (R Z7795 u64 64) u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨Z1044,(R Z4925 u76 76),Z1044,Z1044⟩,⟨Z1601,Z5424,Z1601,Z1601⟩,⟨(R u118 Z2768 118),(R Z6873 u64 64),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z351,(R Z4100 u76 76),Z351,Z351⟩,⟨Z1179,(R Z5030 u76 76),Z1179,Z1179⟩,⟨(R u109 Z1918 109),Z5576,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2996 u124 124),(R Z7017 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4488,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1287,(R Z5136 u78 78),Z1287,Z1287⟩,⟨Z2175,Z5837,Z2175,Z2175⟩,⟨(R Z3263 u111 111),(R Z7414 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z7637,Z35⟩,⟨Z932,Z4820,Z932,Z932⟩,⟨Z1520,Z5316,Z1520,Z1520⟩,⟨(R u113 Z2517 113),Z6742,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3862,(R (R Z7847 u52 52) u64 64),Z261⟩,⟨Z1093,(R Z4946 u76 76),Z1093,Z1093⟩,⟨Z1617,Z5457,Z1617,Z1617⟩,⟨(R u56 Z2791 56),(R Z6908 u94 94),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4150 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1195,(R Z5065 u78 78),Z1195,Z1195⟩,⟨(R u118 Z1975 118),Z5626,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z7139 u94 94),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4587,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1317,(R Z5172 u78 78),Z1317,Z1317⟩,⟨(R (R u43 Z2225 43) u44 44),Z6058,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z3372,(R Z7454 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R Z7673 u52 52),(R u65 Z68 65)⟩,⟨Z983,Z4852,Z983,Z983⟩,⟨Z1537,Z5350,Z1537,Z1537⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3884,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R Z4969 u76 76),Z1124,Z1124⟩,⟨(R u92 Z1669 92),Z5498,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2837 u120 120),Z6959,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4202,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1214 56),(R Z5088 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2038,Z5671,Z2038,Z2038⟩,⟨(R u109 Z3145 109),(R Z7222 u52 52),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4741 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1358 u94 94),Z5207,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2300 45),Z6338,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3455,Z7504,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R (R Z7726 u52 52) u64 64),(R u65 Z128 65)⟩,⟨(R u92 Z1020 92),(R (R Z4905 u76 76) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1581,Z5376,Z1581,Z1581⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6830 u94 94),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,⟨Z1154,(R Z4994 u76 76),Z1154,Z1154⟩,⟨(R Z1781 u100 100),Z5532,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u60 Z2947 60),Z6980,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z472,Z4378,Z472,Z472⟩,⟨Z1241,(R Z5109 u78 78),Z1241,Z1241⟩,⟨(R u56 Z2065 56),Z5741,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7263 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4762 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u92 Z1441 92),Z5236,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2335 45),(R Z6498 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3503,(R (R Z7560 u52 52) u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7610,(R u65 Z22 65)⟩,⟨Z907,Z4799,Z907,Z907⟩,⟨Z1503,Z5275,Z1503,Z1503⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R Z7809 u52 52),(R u1 Z200 1)⟩,⟨Z1067,(R Z4930 u76 76),Z1067,Z1067⟩,⟨Z1605,Z5432,Z1605,Z1605⟩,⟨(R u118 Z2778 118),(R Z6883 u64 64),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4124 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1183,(R Z5040 u76 76),Z1183,Z1183⟩,⟨(R u109 Z1931 109),Z5592,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7028 u52 52),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4532,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1299,(R Z5141 u78 78),Z1299,Z1299⟩,⟨(R Z2179 u44 44),Z5862,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R u112 Z3306 112),Z7420,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3608,(R Z7654 u94 94),(R u1 Z39 1)⟩,⟨Z941,Z4827,Z941,Z941⟩,⟨Z1524,Z5325,Z1524,Z1524⟩,⟨(R u113 Z2521 113),Z6758,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1097,(R Z4953 u76 76),Z1097,Z1097⟩,⟨Z1621,Z5466,Z1621,Z1621⟩,⟨(R u56 Z2796 56),(R Z6916 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z372,(R Z4160 u78 78),Z372,Z372⟩,⟨Z1199,(R Z5072 u78 78),Z1199,Z1199⟩,⟨(R u118 Z1985 118),Z5637,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z3105,(R (R Z7166 u52 52) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u78 78),Z4668,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1327,(R Z5182 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2230 107),Z6090,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3380,(R Z7459 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3671,(R Z7680 u52 52),Z87⟩,⟨Z988,Z4860,Z988,Z988⟩,⟨Z1541,Z5355,Z1541,Z1541⟩,⟨(R u49 Z2588 49),Z6810,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3978 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u118 Z1131 118),(R Z4977 u76 76),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5511,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R u56 (R (R Z2862 u52 52) u54 54) 56) u64 64),Z6964,(R (R u56 (R (R Z2862 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2862 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4228,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1219 56),(R Z5092 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2046 u111 111),Z5687,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3153,Z7230,Z3153,Z3153⟩⟩,⟨⟨Z764,(R Z4749 u76 76),Z764,Z764⟩,⟨(R Z1382 u28 28),Z5211,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2309 45),(R Z6414 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3464,(R Z7532 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3716,(R Z7773 u94 94),(R u36 Z151 36)⟩,⟨Z1025,(R (R Z4909 u76 76) u78 78),Z1025,Z1025⟩,⟨Z1585,Z5391,Z1585,Z1585⟩,⟨Z2681,(R Z6850 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z335,(R (R Z4052 u76 76) u78 78),Z335,Z335⟩,⟨Z1159,(R Z5001 u76 76),Z1159,Z1159⟩,⟨(R u107 Z1827 107),Z5543,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 Z2962 60),(R Z7001 u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z483,Z4400,Z483,Z483⟩,⟨(R Z1251 u120 120),(R Z5116 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u112 Z2084 112),Z5762,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R Z3235 u64 64),Z7272,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u16 Z803 16) u48 48),Z4769,(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),Z5241,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u45 Z2339 45),(R (R Z6581 u52 52) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3519,Z7571,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,Z7620,(R u65 Z26 65)⟩,⟨Z922,Z4803,Z922,Z922⟩,⟨Z1509,Z5290,Z1509,Z1509⟩,⟨(R u113 Z2509 113),Z6724,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z7820,(R u65 Z226 65)⟩,⟨Z1076,(R Z4937 u76 76),Z1076,Z1076⟩,⟨Z1609,Z5443,Z1609,Z1609⟩,⟨(R (R u118 Z2782 118) u120 120),(R Z6892 u94 94),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z359,(R Z4134 u78 78),Z359,Z359⟩,⟨Z1187,(R Z5056 u76 76),Z1187,Z1187⟩,⟨Z1956,Z5602,Z1956,Z1956⟩,⟨(R u43 Z3018 43),(R Z7073 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z570 16),Z4558,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1305,(R Z5149 u78 78),Z1305,Z1305⟩,⟨(R Z2204 u110 110),Z6006,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7659 u64 64) u94 94),(R u1 Z44 1)⟩,⟨Z962,Z4836,Z962,Z962⟩,⟨Z1528,Z5329,Z1528,Z1528⟩,⟨(R u49 Z2532 49),Z6781,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨Z1103,(R Z4958 u76 76),Z1103,Z1103⟩,⟨Z1627,Z5481,Z1627,Z1627⟩,⟨Z2828,(R Z6937 u94 94),Z2828,Z2828⟩⟩,⟨⟨Z383,(R Z4167 u78 78),Z383,Z383⟩,⟨Z1203,(R Z5076 u78 78),Z1203,Z1203⟩,⟨Z2017,Z5653,Z2017,Z2017⟩,⟨(R u45 Z3115 45),(R Z7193 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4733 u76 76) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1337 92),Z5195,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2238 107),(R Z6198 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3417,(R Z7474 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7697 u94 94),(R u1 Z102 1)⟩,⟨Z995,Z4867,Z995,Z995⟩,⟨Z1573,Z5363,Z1573,Z1573⟩,⟨(R u113 Z2605 113),(R Z6817 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3988,Z310,Z310⟩,⟨(R u118 Z1140 118),(R Z4981 u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u36 Z1743 36),Z5520,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨Z2893,Z6969,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4270,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,(R Z5100 u78 78),Z1228,Z1228⟩,⟨(R u36 Z2050 36),Z5709,(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨(R (R Z3180 u54 54) u64 64),(R Z7239 u94 94),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4753 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1387 92),Z5216,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2322 109),(R Z6429 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,(R Z7537 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3722,(R (R Z7777 u52 52) u94 94),(R u36 Z161 36)⟩,⟨(R u92 Z1029 92),(R (R Z4914 u76 76) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1589,Z5401,Z1589,Z1589⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6855 u64 64) u94 94),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z342,(R Z4070 u76 76),Z342,Z342⟩,⟨Z1164,(R Z5006 u76 76),Z1164,Z1164⟩,⟨(R u36 Z1841 36),Z5550,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2979,(R Z7006 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4430,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1255,(R Z5121 u78 78),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5772,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3241,(R Z7285 u52 52),Z3241,Z3241⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4774,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R u112 Z2478 112),(R Z6594 u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,(R Z7577 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37446 ok37446)
