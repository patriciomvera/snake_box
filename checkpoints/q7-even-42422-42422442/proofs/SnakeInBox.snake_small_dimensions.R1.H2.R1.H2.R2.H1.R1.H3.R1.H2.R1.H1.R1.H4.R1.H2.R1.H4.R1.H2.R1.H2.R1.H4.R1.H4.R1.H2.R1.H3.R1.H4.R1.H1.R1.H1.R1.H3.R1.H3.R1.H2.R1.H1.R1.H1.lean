import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 6936804531906789441586) (lf 57349)) (node (lf 31339370061863) (lf 15033565280) (lf 31339370061863) (lf 31339370061863)) (node (lf 1144019871287656606) (lf 17181696012) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 765690005200125966) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432581) (lf 3482023) (lf 8707800054874742849596) (lf 84122371432581)) (node (lf 59926403915789) (lf 9371765731446508404766) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1062972120223285308) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9002947938064399990804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358941237384) (lf 927833893154439208) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825623077) (lf 139649520484396) (lf 3825623077) (lf 3825623077)) (node (lf 8191291231262545068174) (lf 7010591485112017682440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 1153029267752779812) (lf 7449747505) (lf 7449747505))) (node (node (lf 12617728148) (lf 711652313672171544) (lf 12617728148) (lf 12617728148)) (node (lf 4362543129) (lf 113262583201856) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 101158828245004) (lf 1728663) (lf 1728663)) (node (lf 17249059040) (lf 9002866885365735079978) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1597587) (lf 3473729) (lf 9002866889763781591090) (lf 1597587)) (node (lf 101716168335525) (lf 7084369463003828371480) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728441) (lf 1062965521542905892) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 8781496933888400261134) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3441023) (lf 9002947961154144174142) (lf 1138699)) (node (lf 61026184060971) (lf 112160789856286) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311039013001) (lf 140753864745076) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 1153012775078117412) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 107214061633582) (lf 14295408787) (lf 14295408787)) (node (lf 7852236837) (lf 900815591039369262) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573325) (lf 8560226073697495678984) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131093) (lf 8707628905994274553894) (lf 8121131093) (lf 8121131093))) (node (node (lf 4362330137) (lf 927828394321231902) (lf 4362330137) (lf 4362330137)) (node (lf 101717040758936) (lf 954873080219074632) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973286937) (lf 846777889042399244) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 936846584397054000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 1153024871048380472) (lf 13221666949)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 1071972721200316458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 10939924600) (lf 1153049061109858372) (lf 1171471)) (node (lf 105015105904807) (lf 7084369471799921393704) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 1153002877594271752) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1071946878650023972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 107215269593152) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 9371954891426951331886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 801722100888010764) (lf 1728707) (lf 1728707)) (node (lf 1144050111280365750) (lf 8707709970787567370278) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3020234789) (lf 819750799357165614) (lf 3020234789) (lf 3020234789)) (node (lf 1564735) (lf 9371900865823608832078) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1098982770468175884) (lf 614427) (lf 614427)) (node (lf 3391763) (lf 1044938474622779440) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153049060304551992) (lf 11208417415)) (node (lf 26941055131661) (lf 7379454321087469649950) (lf 26941055131661) (lf 26941055131661)) (node (lf 6912811079) (lf 950367285460631602) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 6789203541226405904404) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198713999) (lf 878307491057238046) (lf 1153055660595642472) (lf 113811198713999)) (node (lf 3288719405) (lf 123156577386536) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298815684) (lf 8707628889501600137224) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131407411798191) (lf 7010609514903689986084) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119309428007049) (lf 13826023502) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 1008906380142968886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1098968476816801804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544365527102) (lf 140748897255466) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96218610196615) (lf 1144019868133081152) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638307647519) (lf 950352988990685192) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 666610813397794830) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 140750642249776) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 9002839868166017318962) (lf 1106053)) (node (lf 57728185999399) (lf 7379409281792660979736) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260913) (lf 116008409235476) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441489) (lf 855761998687109134) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187370117) (lf 3408249) (lf 8707908141265799938108) (lf 110511187370117)) (node (lf 130304812884139) (lf 7822284265248361283614) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485877768) (lf 140752455172156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 9003074038853966594068) (lf 8121032745) (lf 8121032745))) (node (node (lf 82814444134824463330082835) (lf 107213658980392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094058517) (lf 8264961095818015064110) (lf 4094058517) (lf 4094058517)) (node (lf 1712209) (lf 9002839845076273135624) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 1153035864822644772) (lf 7047094321) (lf 7047094321))) (node (node (lf 120958896783508) (lf 900803498022076440) (lf 120958896783508) (lf 120958896783508)) (node (lf 8120639513) (lf 116561118134336) (lf 8120639513) (lf 8120639513)) (node (lf 1630359) (lf 114354578391052) (lf 1630359) (lf 1630359)) (node (lf 141304291655872) (lf 1153035865225297962) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 8781587025672157134898) (lf 1409359877)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441922748) (lf 140752454975524) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 8707908115977032499214) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 107212585435160) (lf 8781713133058793504830) (lf 10403045515)) (node (lf 34637904994319) (lf 954849990474891294) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560226109437932765320) (lf 846751500762972168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 6936741473815424745508) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408773) (lf 878307492667850806) (lf 14295408773) (lf 14295408773)) (node (lf 11363716799950966112292) (lf 918829989548884014) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 123709085573265) (lf 1153035862943596552) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 936839987327270950) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 158333969612824) (lf 1144001176435408926) (lf 158333969612824) (lf 158333969612824)) (node (lf 4228358187) (lf 13422755912) (lf 4228358187) (lf 4228358187)) (node (lf 14564368537) (lf 1062950674377408524) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 140749434142768) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1153025970560024632) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 112160387203096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 122607492284464) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 765693303735009300) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 1597584) (lf 8707908152260916215888) (lf 9961593097067773902854)) (node (lf 131404458746027) (lf 9371765736944066543656) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551661581) (lf 7231862342004387381256) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 6936777502612443775012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 8265006136212335362102) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 140747420631052) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466033208) (lf 1153049059096592422) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 11678122030) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 13825409102) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 1044949469739221004) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 140750105313328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 9003083065844430651448) (lf 40134926082057)) (node (lf 59926403964965) (lf 94568603549726) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 1098976173398679602) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 9002812830075578630164) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 846751500763267080) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 8707709969688055742500) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7969822186296669536392) (lf 123158389522528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 1144014369366933558) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 846767993437601804) (lf 974937) (lf 974937)) (node (lf 141304358985967) (lf 7674647268860702900266) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 100617059360903) (lf 109960827437128) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691372719) (lf 140752454746120) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 738668407435853838) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1098992666072973360) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 7674692309255023198258) (lf 1597573)) (node (lf 57727649128485) (lf 86871619387416) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010417) (lf 140752454844436) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564942032) (lf 140747018207246) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261177481) (lf 3506553) (lf 8781713131959281877052) (lf 110512261177481)) (node (lf 129753983303844) (lf 9371810767442782191646) (lf 129753983303844) (lf 129753983303844)) (node (lf 110514274869385) (lf 140752455237700) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 747687701318516772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 107213927415852) (lf 12013723795) (lf 12013723795)) (node (lf 7852154901) (lf 7379562416274619760686) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 7674692286165279014920) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 8781713118765142343716) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 83572548370456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279021593) (lf 12885884992) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 134148203610124) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 9003074050948594499626) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 1153049059901898802) (lf 2483134469)) (node (lf 128104447385737) (lf 8265006119719660945432) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 122606955397162) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1153055654555844622) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 95668451541038) (lf 1153052359242137662) (lf 13624500363)) (node (lf 25841409253391) (lf 9371954882630858309662) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 140746615259144) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 801730896981262372) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 927837188803641390) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 738668406630367244) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 140748628820006) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 918826692624613416) (lf 319523) (lf 319523)) (node (lf 11584834534455200006170) (lf 8265096220299510841420) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627771322520) (lf 882808885621522444) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195149) (lf 1044936275599491120) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 1153029269094957112) (lf 4764852231)) (node (lf 783720904639398026) (lf 116558433779736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 125908377182341) (lf 116011630624816) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 9002776801278559600660) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 878297595049787416) (lf 8781713142954398154832) (lf 87420906365067)) (node (lf 131403384938639) (lf 105564391079976) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1153011673687425032) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1153019372147982372) (lf 1957999) (lf 1957999))) (node (node (lf 3825410057) (lf 13423370312) (lf 3825410057) (lf 3825410057)) (node (lf 101717107859607) (lf 8265042165009354391606) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 801730896981164044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 828755793683021866) (lf 2056315) (lf 2056315))) (node (node (lf 1026913085091496068) (lf 12214992950) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956079) (lf 123159530176596) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 1062977062656868364) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 1071961172301299760) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083657170950) (lf 3309923) (lf 8707718990081450033212) (lf 9740205152083657170950)) (node (lf 33538393350181) (lf 7822203200455068467230) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 1044951124375568440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1153022669609173012) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 1144021518340046878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 942131) (lf 900814491527741484) (lf 942131) (lf 942131)) (node (lf 114912858300615) (lf 1062924286098276360) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712696787118) (lf 7674701308757696561188) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 8120639543) (lf 8265042170506912530496) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 828755793682972684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358887615) (lf 7674674290458467172394) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486285992611741450374) (lf 1008918476381487180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117039) (lf 116009885581324) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810645) (lf 7674584203072756809742) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 1099005860212703280) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1153024870645727282) (lf 1597575)) (node (lf 31339370061833) (lf 756688308335345688) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 122606552743972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 9002839848374808018958) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 1153055657642852412) (lf 7379454313395251101828)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 140753059340392) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 7231871364596804927524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704458261) (lf 878301994572759086) (lf 5704458261) (lf 5704458261)) (node (lf 3825508373) (lf 105564793733166) (lf 3825508373) (lf 3825508373)) (node (lf 5436448841) (lf 7674701293364533772296) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1153052357497307172) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 819742003264143390) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288604825) (lf 918844283200045128) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 936846584397053964) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 828760191729549360) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 1153055656971763762) (lf 10000343173)) (node (lf 1044928033423917192) (lf 7600959361861928157208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 950367284923760682) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 6789140490831622602772) (lf 1597603) (lf 1597603))) (node (node (lf 9887797121270128132100) (lf 109964250185800) (lf 8781587035567761784900) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 94569274638376) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 666607514862911496) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 882795691481890852) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893319) (lf 954868685058244672) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 116559910174766) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322158224) (lf 140747017928716) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880247) (lf 7010591501604692099110) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 1144006673993547816) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 9371954907919625748556) (lf 532541) (lf 532541)) (node (lf 761883) (lf 1071960072789655564) (lf 761883) (lf 761883)) (node (lf 3326221) (lf 140749836845104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 9002947957855609290808) (lf 13355786375)) (node (lf 1053937981793255562) (lf 1143997876692516888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8412670170696942895236) (lf 134154579509296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1044916484390125588) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 107212585238552) (lf 8781713156148537688168) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 109962437656616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990906280989769924) (lf 8560036922513145774088) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 8707691955289546227748) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462601) (lf 1008918479804039244) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 113261912113206) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 936838887815544844) (lf 134704470204565) (lf 134704470204565)) (node (lf 139654823035114) (lf 936842186350526506) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 88859811120685952419553314) (lf 927847086018904128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1099008059235991564) (lf 2056395) (lf 2056395)) (node (lf 3244321) (lf 1044942872669356080) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110510650499207) (lf 3342703) (lf 8560172059089269456956) (lf 110510650499207)) (node (lf 59927477755949) (lf 7084369466302363254814) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 140751649833016) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9002857866071852417044) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174406) (lf 878301994170105896) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1089971177395601554) (lf 116559775957036) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 7010564463514253410312) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976913) (lf 1153025969217847332) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671579283) (lf 1597560) (lf 10671579283) (lf 10671579283)) (node (lf 31339772715033) (lf 8265060184905422045248) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 1062942977795899404) (lf 2023641) (lf 2023641)) (node (lf 9445881521099197104318) (lf 7674692304856976687146) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26940786663461) (lf 13825605710) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833759) (lf 116010825220108) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 1153011674090078222) (lf 1040479) (lf 1040479)) (node (lf 3326251) (lf 140753326932016) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 8560118010396182773810) (lf 90117)) (node (lf 26940786663433) (lf 1144037460319125600) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019871287591070) (lf 950352989393338382) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1826975) (lf 801718802353356814) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3506545) (lf 8781587031169715273788) (lf 92918464454789)) (node (lf 59927477723149) (lf 7379562407478526738462) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874249) (lf 140750105501756) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1153035863748902932) (lf 1908841) (lf 1908841))) (node (node (lf 13959831694) (lf 954870334661230632) (lf 13959831694) (lf 13959831694)) (node (lf 3825623061) (lf 7084369475098456277038) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092566125297806) (lf 7674674271766769500168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 8560226089090658467876) (lf 7315726417) (lf 7315726417))) (node (node (lf 14765211796) (lf 756688309945958424) (lf 14765211796) (lf 14765211796)) (node (lf 8120705081) (lf 9371873836529263165504) (lf 8120705081) (lf 8120705081)) (node (lf 1827015) (lf 103358119936012) (lf 1827015) (lf 1827015)) (node (lf 17249059008) (lf 1153025969620500522) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 1153025970157371442) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 7527091320773662916632) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304824) (lf 1062972118612672548) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 1153024868229808142) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3473791) (lf 8707908142365311565886) (lf 1006739467)) (node (lf 34637904994343) (lf 8265069173412979130398) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035209) (lf 738665108095467528) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 765702099828031524) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 11678277678) (lf 10268876933) (lf 10268876933)) (node (lf 7852236821) (lf 109962840309806) (lf 7852236821) (lf 7852236821)) (node (lf 114912858316945) (lf 8707800026287440527368) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 1153014974235623462) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6509813785) (lf 1008893187614048286) (lf 6509813785) (lf 6509813785)) (node (lf 864792845495894168) (lf 116561655005256) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901657) (lf 855785088431357964) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1044932977064558640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 8560145035292481929272) (lf 13221798021)) (node (lf 3154485291) (lf 9371846792941266337816) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 1098994318964588586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1153011674492731412) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750411) (lf 13087408248) (lf 1153051260133146692) (lf 25840603750411)) (node (lf 96218744414351) (lf 8264961092519480180776) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1098968476816900132) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 11677925422) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 828743699054886924) (lf 1990867) (lf 1990867)) (node (lf 66528306077753) (lf 1153024869840420902) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6778363941) (lf 864786795630952494) (lf 6778363941) (lf 6778363941)) (node (lf 4362592311) (lf 1008919574282502222) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 140750239547404) (lf 1007643) (lf 1007643)) (node (lf 3178773) (lf 1062952873400696880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8781713129760258621496) (lf 13356032135)) (node (lf 59926672416811) (lf 7822176178857304195102) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528711) (lf 1062965522482430002) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 6936777493816350752788) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 1153052362329145452) (lf 96217938911371)) (node (lf 3288719401) (lf 11275272232) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 1153014972222357512) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 7231970443788607258660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 828746454143238280) (lf 116559172272212) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 140748494503948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884494345342271550) (lf 6789203553321033809962) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127005338443943) (lf 918844284810657864) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 116007603929096) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 9002677718788222386190) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1044949469739221040) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1153022671622438962) (lf 1138821)) (node (lf 57727112241161) (lf 7526983234382605828120) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 950367283447365652) (lf 4362592317) (lf 4362592317)) (node (lf 9445746397716005191888) (lf 1062927584633159694) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110512261111941) (lf 3424633) (lf 8781695117560772362300) (lf 110512261111941)) (node (lf 130304812884133) (lf 8265006123018195828766) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 1098994320306765886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 1153051256911921172) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (node (lf 7852236851) (lf 819750797746552878) (lf 7852236851) (lf 7852236851)) (node (lf 44535523156041) (lf 1153022668803866632) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 8707908128071660404772) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14765490324) (lf 918817896531591192) (lf 14765490324) (lf 14765490324)) (node (lf 35737953443865) (lf 1008911877701107776) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 127550328537100) (lf 2023575) (lf 2023575)) (node (lf 17248813248) (lf 8707908131370195288106) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 9002947954557074407474) (lf 2483101701)) (node (lf 128104447402121) (lf 9371765728147973521432) (lf 128104447402121) (lf 128104447402121)) (node (lf 140750441922744) (lf 950352991003951142) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 9003056021156922195982) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 89620802043934) (lf 9003074061943710777406) (lf 11476787339)) (node (lf 61027123601455) (lf 116558836432926) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262138234951729288) (lf 882780298318807048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 8707628904894762926116) (lf 16846266603) (lf 16846266603))) (node (node (lf 954846693886673028) (lf 900827140072210486) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950966112276) (lf 112161863598126) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709085556937) (lf 1153049057083326472) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 1044926379994775590) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 158336117096472) (lf 783718703803252776) (lf 158336117096472) (lf 158336117096472)) (node (lf 4094058539) (lf 139651399532616) (lf 4094058539) (lf 4094058539)) (node (lf 15101272265) (lf 1098979471933243404) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 846777889042399280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 96218878664843) (lf 113259898847256) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111478853765) (lf 116010825220144) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 6567806583544469602324) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593105863866925062) (lf 139651064135806) (lf 8781695128555888640080) (lf 9961593105863866925062)) (node (lf 131403384971407) (lf 7822284270745919422504) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 7674584199774221926408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 7674647265562168016932) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1677893641) (lf 1008916280780783688) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 864791192066850870) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 747687700647411724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643491687329514818043960) (lf 1153051258119880742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 774711505958748292) (lf 864791193677463606) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356211759) (lf 1144027563506466894) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 1062963868517138444) (lf 1810635) (lf 1810635)) (node (lf 3522841) (lf 882809985133166640) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 1153052358839484472) (lf 9740061028098481635332)) (node (lf 33538124898317) (lf 6715398556030482104350) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 140751649783858) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1153019371074240532) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 107212987891742) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 105564659515436) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 882780298319101960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 8781496945983028166692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972878684850667656) (lf 15033172003) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (node (lf 974919) (lf 140748628738060) (lf 974919) (lf 974919)) (node (lf 141304358985919) (lf 8707664936990316838954) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 127005875364007) (lf 13422952520) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691372703) (lf 116008409006092) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 6936714440123032567822) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 140751447654448) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 8560136024794692288562) (lf 1138823)) (node (lf 31338833158153) (lf 6715371531134182948888) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 950352990869733412) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 9002812826777043746830) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261243017) (lf 3539321) (lf 9003074060844199149628) (lf 110512261243017)) (node (lf 129754989961386) (lf 7600959365160463040542) (lf 129754989961386) (lf 129754989961386)) (node (lf 128107132035271) (lf 1062965524495695952) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 6789149506826970382372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013756563) (lf 11544059948) (lf 12013756563) (lf 12013756563)) (node (lf 4094107685) (lf 7600923345159537033262) (lf 4094107685) (lf 4094107685)) (node (lf 5436465225) (lf 8560136001704948105224) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 9003074047650059616292) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031887) (lf 10201727000) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115288719529) (lf 139650862661696) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 17180262412) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 1153051258388316202) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 128105521160329) (lf 864774699392434200) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 950357389318963242) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6272631656766815633428) (lf 1925283) (lf 1925283))) (node (node (lf 909820593553129611) (lf 107214061830190) (lf 1153055657777070142) (lf 909820593553129611)) (node (lf 61026049810471) (lf 10604183582) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 6051171642093026263048) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 828752495148138532) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930803) (lf 113261375242286) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 78068546912268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 6789203551122010554406) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 1008898685172187176) (lf 352291) (lf 352291)) (node (lf 11585104751533025017898) (lf 116561923440716) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778333) (lf 936852081955274764) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1062950674377408560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8560226100085774745656) (lf 9597689991)) (node (lf 1053937981860438178) (lf 1008889887468552216) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8412670172896167502018) (lf 122608700391472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1153014973027663892) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 900827138058944536) (lf 1153051260938453072) (lf 96216999387275)) (node (lf 131404458745999) (lf 7527172394363048755240) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960662733) (lf 747672308155727880) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 6936804524210208047140) (lf 8523735119) (lf 8523735119))) (node (node (lf 84628054252196339615170568) (lf 1144024267454660680) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802102669479) (lf 900819989085880374) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 828752495148040204) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040507) (lf 846770192460939306) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 1144014370574942262) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956063) (lf 9371954912317672259668) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1099005860212703244) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1098982770468175920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083657170948) (lf 3309933) (lf 9002866895261339729980) (lf 9740205152083657170948)) (node (lf 26941055082509) (lf 8264925058224903012382) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1062965522885083192) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7674692292762348781588) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 783718705078321192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945163411) (lf 109962706092076) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967755) (lf 1098953083654111240) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712428351662) (lf 8560145024297365651492) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302683) (lf 1144037461594194016) (lf 1302683) (lf 1302683)) (node (lf 35737953558569) (lf 900825486644019264) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 846770192460890124) (lf 1777875) (lf 1777875)) (node (lf 140204578824383) (lf 8707691958588081111082) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 13691387980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117023) (lf 122606955347980) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810637) (lf 8560027918612425900046) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 140753058463792) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 7231979458684443410482) (lf 1204363)) (node (lf 57728186064937) (lf 92369177608216) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691421881) (lf 950357388916310052) (lf 106115691421881) (lf 106115691421881)) (node (lf 106994141370981130044981282) (lf 1153022669206519822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 8560172060188781084734) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 9371846796239801221150) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502109321) (lf 1099008065611399276) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541313192) (lf 7674593222366639472676) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5704425477) (lf 1008901984982138926) (lf 5704425477) (lf 5704425477)) (node (lf 7852204069) (lf 9371810776238875213870) (lf 7852204069) (lf 7852204069)) (node (lf 6510223437) (lf 1153025967338799112) (lf 6510223437) (lf 6510223437)) (node (lf 16846315699) (lf 1153055656032239652) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552459918) (lf 864777999537930270) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495894168) (lf 112163608428616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120967257) (lf 1062947375842476044) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 846774590507466800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7010609525898806263864) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 7822320290746845429784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 950373881993625642) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 6936714443421567451156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006484530044938) (lf 112163273441356) (lf 9002947964452679057476) (lf 1207006484530044938)) (node (lf 61027123585063) (lf 7084333443002902364200) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893197963) (lf 7674512142180183867400) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 936838887815643172) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 1008911880586788928) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 9371900848231422787630) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 738671705165299724) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783975) (lf 8560118003799113007142) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 918828891647868972) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 13691191372) (lf 499757) (lf 499757)) (node (lf 680011) (lf 140750105313292) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 855787287454646320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 1153035866164822072) (lf 10134610055)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 17181597744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1062930883168043028) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431687) (lf 10939990040) (lf 9003074085033454960744) (lf 113809185431687)) (node (lf 1071961176664260750) (lf 7822338313941447966760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062963875027697860) (lf 1153012773199069192) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110621361574202983892762670) (lf 8781478931584518651940) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715094446217) (lf 112163273244748) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1044925280483049484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 1044928579018031146) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 1008911879311720512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 15033368672) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 140753326931980) (lf 1663131) (lf 1663131)) (node (lf 3277089) (lf 1062957271447273520) (lf 3277089) (lf 3277089)))) (node (node (node (lf 92919001325703) (lf 3375473) (lf 8707746011679214305340) (lf 92919001325703)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 140752455139384) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1153024868632461332) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574514024582) (lf 900827139132686376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 133052920774802) (lf 123156845821996) (lf 133052920774802) (lf 133052920774802)) (node (lf 131405666967695) (lf 7674647250169005228040) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 7674728330355460833316) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671579275) (lf 139651063988344) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136297) (lf 918839885153534016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1098971775351734284) (lf 1777815) (lf 1777815)) (node (lf 9445881518900173848766) (lf 8707709972986590625834) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31338833174565) (lf 116557897203796) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551768223) (lf 122607894986764) (lf 140200551768223) (lf 140200551768223)) (node (lf 778271) (lf 747675606690611214) (lf 778271) (lf 778271)) (node (lf 3178801) (lf 1099009158747635760) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 8707691962986127622194) (lf 90119)) (node (lf 57727649128487) (lf 1179768) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019320927797406) (lf 116008006582286) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 828740400520232974) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499205) (lf 3252619) (lf 9002947960054632546364) (lf 110510650499205)) (node (lf 103915460059301) (lf 7527136360068471586846) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 140751649865788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 9003056024455457079316) (lf 8121032807) (lf 8121032807))) (node (node (lf 13959831688) (lf 1008898686447255592) (lf 13959831688) (lf 13959831688)) (node (lf 7852204083) (lf 7379517380278345973806) (lf 7852204083) (lf 7852204083)) (node (lf 8781650092566125265038) (lf 8560117987306438590472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 8781587017975575740452) (lf 7315726385) (lf 7315726385))) (node (node (lf 120958896783508) (lf 819738704729260056) (lf 120958896783508) (lf 120958896783508)) (node (lf 3825541145) (lf 8265096213702441074752) (lf 3825541145) (lf 3825541145)) (node (lf 1826967) (lf 104457765781516) (lf 1826967) (lf 1826967)) (node (lf 141304291655872) (lf 8707746001783609655338) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1089541) (lf 3522881) (lf 9002893911361545863218) (lf 1089541)) (node (lf 128104447402149) (lf 8264961083723387158552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 1098994318561935396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 8560226076996030562318) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3506559) (lf 8781695118660283990078) (lf 2885787659)) (node (lf 26941189316623) (lf 113260301500446) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 765686706262343688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 6567806592340562624548) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295441557) (lf 13087653934) (lf 14295441557) (lf 14295441557)) (node (lf 7852040213) (lf 9371846805035894243374) (lf 7852040213) (lf 7852040213)) (node (lf 123709085573321) (lf 8781587002582412951560) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443654372) (lf 828753594659766310) (lf 16443654372) (lf 16443654372))) (node (node (lf 6510092319) (lf 86871083253790) (lf 6510092319) (lf 6510092319)) (node (lf 105565532782744) (lf 123158724870216) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272277) (lf 936849882931986444) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1062947375842476080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 882795696851320965) (lf 3490127) (lf 8707718987882426777656) (lf 882795696851320965)) (node (lf 25841543503883) (lf 8265060162915189489688) (lf 25841543503883) (lf 25841543503883)) (node (lf 117111747322053) (lf 140752455024682) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 9002758786880050085908) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 1335440) (lf 1153052359644790852) (lf 43433863667727)) (node (lf 131403384971431) (lf 819747499211669544) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 738665108900970504) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 140748494602276) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159239) (lf 13087801408) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 1144009971320422446) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 1062930883167813644) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 1153025969352065062) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 1008901983707070510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 123159127523406) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 1098986069003108364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375385) (lf 1071960072789655600) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 9003074058645175894072) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 756691606870229022) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217785703672605851654) (lf 1062972119552196658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 7010564470111323176980) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 1153055660864077932) (lf 113810124955787)) (node (lf 4362477615) (lf 7527055302971760164908) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 801715503818473480) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 7674692301558441803812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972861642219094152) (lf 116561319755860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778329) (lf 765703198936973324) (lf 778329) (lf 778329)) (node (lf 115457101795695841518534718) (lf 6936777505910978658346) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 927851484065415240) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672799) (lf 950373879711924232) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 1153002877996924942) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 1062963868517138480) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7010609522600271380530) (lf 1204357)) (node (lf 31339370061861) (lf 7600770210677578252312) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 1062965520469164052) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 1071934784022118414) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001391241) (lf 3449251) (lf 9003056046445689634876) (lf 92919001391241)) (node (lf 103365704237220) (lf 864777997927317534) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912455614661) (lf 140752455188542) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1153052356423565332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 918828887084204067) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 100067235512366) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412365) (lf 7010609499510527197192) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385142991847472) (lf 9003056033251550101540) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302559) (lf 927825095786348568) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 129749620228108) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3162371) (lf 9003056036550084984874) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1153035865762168882) (lf 4630585349)) (node (lf 101716168319113) (lf 7527136356769936703512) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441906360) (lf 140752454991910) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 1153051256509267982) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 107212988088350) (lf 1153051259730493502) (lf 13624270987)) (node (lf 61026184060943) (lf 1008893186003435550) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 936823494652559368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 9002776810074652622884) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 11363716797751540088852) (lf 7822347324439237607470) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 114912724066449) (lf 1153051256106614792) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443539668) (lf 1062940778772693030) (lf 16443539668) (lf 16443539668))) (node (node (lf 158336117375006) (lf 864783497096069160) (lf 158336117375006) (lf 158336117375006)) (node (lf 4228276267) (lf 8265069198701746569292) (lf 4228276267) (lf 4228276267)) (node (lf 15101272217) (lf 140749836845068) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 855785088431358000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 8707746009480191049784) (lf 4764803079)) (node (lf 129204361732267) (lf 8265096191712208519192) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111747289221) (lf 122607894986800) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 6789167512429386874900) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105864873598986) (lf 878288798956634136) (lf 9003056057440805912656) (lf 9961593105864873598986)) (node (lf 105015105872015) (lf 8265006128515753967656) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 8560027915313891016712) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 8707664933691781955620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410069) (lf 109962102505544) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 765702099425329164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543862660726840) (lf 1153055656166457382) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026915284316102818) (lf 1008906381753581622) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211743) (lf 139651802185806) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1098992666072973324) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 1044939574134423600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 1153055657374416952) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 7084333437505344225310) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 140752455090226) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 8707691946493453205524) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198697607) (lf 10940039198) (lf 113811198697607) (lf 113811198697607)) (node (lf 11215908654132681343016) (lf 7527172396562072010796) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929432590) (lf 936823494652854280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983726) (lf 9002857874867945439268) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972878684850651272) (lf 15033720928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825655849) (lf 7600959383852160712768) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 93461709930508) (lf 581655) (lf 581655)) (node (lf 141304358953199) (lf 9002812842170206535722) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6715398561535624495238) (lf 1144024266179592264) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117047) (lf 116009482878988) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 7010501416418004992014) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 1062977062656868400) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707709977384637136946) (lf 1204359)) (node (lf 57728185999397) (lf 7084306412609045069848) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 1004396186398179364) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 1153019370671587342) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 1153051259596275772) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 8265042151815214858270) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 140751650029648) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542568) (lf 6936723459416915230756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 8265006131814288850990) (lf 4094107669) (lf 4094107669)) (node (lf 6510223439) (lf 8707709954294892953608) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 756691608480841758) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719513) (lf 7600977402648716738632) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901717) (lf 828760191729549324) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 9003083058147849257002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 1153051258925187122) (lf 4630683653)) (node (lf 828755251310133384) (lf 105563317338136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630403) (lf 950360687853895722) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 738671705970737172) (lf 1990851) (lf 1990851))) (node (node (lf 1206988890263601156) (lf 107214598701110) (lf 8560226106682844512324) (lf 1206988890263601156)) (node (lf 61027123585067) (lf 139648580960286) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893214411) (lf 639585917098639368) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 846766893926055972) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 900825489529700416) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 8265096203806836424750) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 846754799297871884) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 6936777503711955402790) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 92368641392680) (lf 417827) (lf 417827)) (node (lf 11585104751533025017882) (lf 1008918474770874444) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 761931) (lf 1044938474622779404) (lf 761931) (lf 761931)) (node (lf 3260685) (lf 1071957873766367280) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 8707800052675719594040) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 127557509644336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 801722100888240148) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431691) (lf 1008895936929988632) (lf 1153052360450097232) (lf 113809185431691)) (node (lf 855780147877691534) (lf 7822320299542938452008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 6789149491433807593480) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 7674674287159932289060) (lf 8523735087) (lf 8523735087))) (node (node (lf 84122774184073) (lf 927853686511222860) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 109963377180726) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 846766893925957644) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816755) (lf 855777391849898026) (lf 17114816755) (lf 17114816755))) (node (node (lf 30239724216359) (lf 900825488254632000) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 14228062292) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 140753058463756) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 140750239547440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 1153025970828460092) (lf 84122371432583)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 1062972119954849848) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8560136008302017871892) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 878297596123529256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100067571941522) (lf 112161729380396) (lf 100067571941522) (lf 100067571941522)) (node (lf 114912858300559) (lf 140746615554056) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372022478413690945710) (lf 8707718976887310499876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269907) (lf 1144037463741677664) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 882798990016725004) (lf 1827033) (lf 1827033)) (node (lf 9445881521099734106334) (lf 9002839863767970807850) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 1008919575893114958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 14160363532) (lf 105015642808479) (lf 105015642808479)) (node (lf 794719) (lf 8781388847497343172622) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 1071986461069115440) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 8560145031993947045938) (lf 1335435)) (node (lf 57727649128457) (lf 94568200896536) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744829) (lf 950360687451242532) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892581) (lf 7674692289463813898254) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 8707746012778725933118) (lf 7379454317793767399558)) (node (lf 34637904994347) (lf 8265060166213724373022) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 140753327775852) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108407095464) (lf 8560036937906308562980) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10182981044251920580612) (lf 1008913530592428078) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7852204053) (lf 7600959373956556062766) (lf 7852204053) (lf 7852204053)) (node (lf 6510223433) (lf 7674728314962298044424) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 765703199339659302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 900806796556959774) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105565532897448) (lf 8265069196502723313736) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288921) (lf 1098976173398310924) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 855781789896425520) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 8707709980683172020280) (lf 13221568645)) (node (lf 1044936279962468488) (lf 8265042148516679974936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336097181701) (lf 1044951123436044330) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 116561319952468) (lf 1153035866970128452) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 8264925063722461151272) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 8707529810309797806088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 1044925280483147812) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 1008901982096457774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 765693303332175884) (lf 696403) (lf 696403)) (node (lf 17114783927) (lf 9002839861568947552294) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 927836090902626348) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 139651667968076) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 936853181466918924) (lf 1007699) (lf 1007699)) (node (lf 3211535) (lf 882808885621522480) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 8707908139066776682552) (lf 11208351879)) (node (lf 26941055131685) (lf 6420223629252828135454) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 17181696048) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1098959680723877908) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 13087473688) (lf 1153051262549065832) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 112161460944936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472298815690) (lf 765686706665242632) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485263) (lf 9002839860469435924516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307280490633) (lf 13691805772) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 954863184614424630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 1062939679260966924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544902529118) (lf 1062942977795948586) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 105562780926016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 2056347) (lf 140753461166092) (lf 2056347) (lf 2056347)) (node (lf 3178789) (lf 1071964470836232240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370119) (lf 3441009) (lf 1153029269363392572) (lf 110511187370119)) (node (lf 33538124849165) (lf 819742001653530654) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 1044951124644003900) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9002866873271107174420) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 918826693899681832) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 11543707692) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532684431) (lf 9002812823478508863496) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 8560172045895129923620) (lf 7449944145) (lf 7449944145))) (node (node (lf 12684845205) (lf 17046986878) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136281) (lf 112163071557696) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 140748897206284) (lf 1728711) (lf 1728711)) (node (lf 9408965512754617893054) (lf 1153024870108856362) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 14228258900) (lf 22542605918217) (lf 22542605918217)) (node (lf 864796144030826654) (lf 134154579509260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 6936723447322287325198) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 140753461166128) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 8781478939281100046386) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 17046831230) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 950352989795991572) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 846754799298150414) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3375481) (lf 1153035866433257532) (lf 92919001325701)) (node (lf 130303739125925) (lf 7600923336363444011038) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 140750105600060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121032777) (lf 1153049057888632852) (lf 8121032777) (lf 8121032777))) (node (node (lf 3422724115) (lf 92369916461096) (lf 3422724115) (lf 3422724115)) (node (lf 4094058533) (lf 7600878309163263246382) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092016033906830) (lf 8707691939896383438856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 9002947946860493013028) (lf 7315529777) (lf 7315529777))) (node (node (lf 14765490330) (lf 864774701003046936) (lf 14765490330) (lf 14765490330)) (node (lf 8120639529) (lf 954868682172563520) (lf 8120639529) (lf 8120639529)) (node (lf 2023623) (lf 107756703318028) (lf 2023623) (lf 2023623)) (node (lf 141304291655872) (lf 1153029268155433002) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8560226096787239862322) (lf 872488965)) (node (lf 101716168335497) (lf 819738703118647320) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 140751649669156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 9002947934765865107470) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3539327) (lf 9003056047545201262654) (lf 2885804043)) (node (lf 61026184060967) (lf 8265096195010743402526) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 74770012012552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266859) (lf 6789167521225479897124) (lf 8255266859) (lf 8255266859))) (node (node (lf 117108257235077) (lf 1144009973803499566) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363464596172407341076) (lf 8265060175009817395246) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 114912858284177) (lf 9002947931467330224136) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443654356) (lf 855775192826642470) (lf 16443654356) (lf 16443654356))) (node (node (lf 6510092313) (lf 10604380190) (lf 6510092313) (lf 6510092313)) (node (lf 4228358195) (lf 9371954905720602493000) (lf 4228358195) (lf 4228358195)) (node (lf 14564368585) (lf 1044936275599491084) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 1098976173398310960) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3539279) (lf 9002866893062316474424) (lf 1105927)) (node (lf 3154468875) (lf 918817894920978456) (lf 3154468875) (lf 3154468875)) (node (lf 112713432342661) (lf 116010422517808) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1153012774004375572) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 1179715) (lf 1153055658179723332) (lf 9961448981879698046982)) (node (lf 105015105904783) (lf 100066832859176) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162573) (lf 6936714436824497684488) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 6789203550022498926628) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6715326495144419672198) (lf 918844288233209928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 139649654702126) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1098959680723648524) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 1153029267886997542) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552453) (lf 95667176276014) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 9371954909019137376334) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 140750642249740) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 1098981670956531760) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1153051259327840312) (lf 1122313)) (node (lf 24741897609229) (lf 92369580261406) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 1098994319501459506) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 8707664924895688933396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113811198697611) (lf 954870333990141982) (lf 1153055660998295662) (lf 113811198697611)) (node (lf 3288703017) (lf 95669054717996) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 828737101985349640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 8560136017098110894116) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 972878684850667668) (lf 14228676692) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653868811560468630) (lf 12214796342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 91262686642188) (lf 729159) (lf 729159)) (node (lf 141304358985975) (lf 7010564482205951082538) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 127005875314855) (lf 1008916277358231624) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216607263) (lf 1004417075240370184) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 6125057700878335901710) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1071971067906097200) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7231970451485188653106) (lf 1335429)) (node (lf 26940786647049) (lf 711652312061558808) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 1098959680724262932) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942040) (lf 1098956382188994574) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187435657) (lf 3473785) (lf 1153049060572987452) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 105563719991326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 1098994320709419076) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1153055654958497812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 12013707411) (lf 12013707411)) (node (lf 7852154917) (lf 9371765740242601426990) (lf 7852154917) (lf 7852154917)) (node (lf 5436465229) (lf 7231970428395444469768) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 1153049058962374692) (lf 1990771) (lf 1990771))) (node (node (lf 4228112399) (lf 1008889889079164952) (lf 4228112399) (lf 4228112399)) (node (lf 66524816023577) (lf 9371954901322555981888) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 130849266073612) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1153049059365027882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 128105521160357) (lf 7600923333064909127704) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 116009885630506) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9003083042754686468110) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 94568939913260) (lf 9003083069142965534782) (lf 11476885643)) (node (lf 34637770743847) (lf 123155906297886) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 1062924286097981448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1153014974101405732) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 1008906383028650038) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950965997588) (lf 8265069182209072152622) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709085556881) (lf 1153055654153191432) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 1098969576328527910) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 900812294115098664) (lf 303139) (lf 303139)) (node (lf 4228210715) (lf 113263388508236) (lf 4228210715) (lf 4228210715)) (node (lf 14564270233) (lf 855787287454646284) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 936849882931986480) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 9002893914660080746552) (lf 2617368583)) (node (lf 129204361715851) (lf 954846691940007960) (lf 129204361715851) (lf 129204361715851)) (node (lf 125907840311429) (lf 116011093688368) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 8707628896098669903892) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593105864873598982) (lf 878296495538143256) (lf 1153049061915164752) (lf 9961593105864873598982)) (node (lf 131404458746023) (lf 864783495485456424) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 8781388844198808289288) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307430383788) (lf 9002812838871671652388) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 31337759285257) (lf 109964249989192) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505339063) (lf 9371810780636921724982) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 90163174998028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496542763149099064) (lf 801734195516145706) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 100065222787126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356146207) (lf 1008922872817385556) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 140751447654412) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 1062953972912341040) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152082650513412) (lf 3195235) (lf 8560145037491505184828) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 7379481342685233922078) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 950363987328352312) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9002839851673342902292) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198828687) (lf 13087522846) (lf 113811198828687) (lf 113811198828687)) (node (lf 450611) (lf 7822320301741961707564) (lf 450611) (lf 450611)) (node (lf 100949364644899552838074382) (lf 1044909887320358920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1076488969238724782) (lf 1153024869706203172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 7822320312737077985344) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 801734195516096524) (lf 974871) (lf 974871)) (node (lf 141304358953151) (lf 1153019372550635562) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486322024707362447522) (lf 927853683088670796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691307167) (lf 122606552645644) (lf 106115691307167) (lf 106115691307167)) (node (lf 14832804045) (lf 7231862345302922264590) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 1071984262045827120) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 9002857882564526833714) (lf 1335431)) (node (lf 57727112224777) (lf 7379454317788934766616) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 116009482977316) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 8707691943194918322190) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 1153052359107919932) (lf 7379382255801213173892)) (node (lf 129754989961380) (lf 900806794946347038) (lf 129754989961380) (lf 129754989961380)) (node (lf 128107132035269) (lf 1099005866588143720) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 7010510435711887654948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 7852236857) (lf 864786794020339758) (lf 7852236857) (lf 7852236857)) (node (lf 53331750395977) (lf 1153024867827154952) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846348531) (lf 9003083054849314373668) (lf 16846348531) (lf 16846348531))) (node (node (lf 999886538786652302) (lf 783713206245113886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107875993) (lf 8265060189303468556360) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 846774590507466764) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 1153055656434892842) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 1153052358436831282) (lf 4630814725)) (node (lf 1044936279962468516) (lf 7527172385566955733016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663171) (lf 950363986388828202) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819))) (node (node (lf 1207006482449645572) (lf 107215269789760) (lf 8707800059272789360708) (lf 1207006482449645572)) (node (lf 61026049810447) (lf 774711502937882664) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 7674485120582419595272) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 855774093315014692) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671562903) (lf 918839888039215168) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 954858786567913518) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322190992) (lf 1044913185854963724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783987) (lf 1153019372282200102) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 11275468840) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 123158993305676) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1062952873400696844) (lf 1007709) (lf 1007709)) (node (lf 3293453) (lf 1098979471933243440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 8781587028970692018232) (lf 11208302727)) (node (lf 1053936882281627786) (lf 10201530392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412634141899923931268) (lf 129756532932656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 828743699055116308) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 1008913529116033048) (lf 1153055658985029712) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 900812292504485928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 7674593206973476683784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 8560118002699601379364) (lf 7449731119) (lf 7449731119))) (node (node (lf 101715094462613) (lf 954875284275494988) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322675) (lf 112162400469046) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 882795691481792524) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816747) (lf 882798990016774186) (lf 17114816747) (lf 17114816747))) (node (node (lf 88858040197222780681601030) (lf 918839886764146752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 1144030862041350228) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1071986461069115404) (lf 1728667) (lf 1728667)) (node (lf 3211553) (lf 936856480001851440) (lf 3211553) (lf 3211553)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 7674728343549600366652) (lf 92918464454791)) (node (lf 33538393350157) (lf 9371729702649489375262) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259987013) (lf 1098994319904112696) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8707709960891962720276) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581174410) (lf 819747502097350696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133053122240674) (lf 113261241024556) (lf 133053122240674) (lf 133053122240674)) (node (lf 131405666967751) (lf 6936777487219280986120) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976937) (lf 9002866882067200196644) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269899) (lf 1335416) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 9371846814931498893376) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 936842186350477324) (lf 1777863) (lf 1777863)) (node (lf 9445881521099733975230) (lf 1153022671085568042) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 113259362320462) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 116010422517772) (lf 140200551833775) (lf 140200551833775)) (node (lf 778319) (lf 9002749776382260445198) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 1099008059235991600) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 8707718984583891894322) (lf 1597579)) (node (lf 57728185999369) (lf 95667712540696) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 950363985986175012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 8707709957593427836942) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3408255) (lf 8560226103384309628990) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 918821193455861790) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 140753864646772) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 8781397866791225835556) (lf 1925227) (lf 1925227))) (node (node (lf 10268876947) (lf 95668451344430) (lf 10268876947) (lf 10268876947)) (node (lf 4093943829) (lf 8265042160611307880494) (lf 4093943829) (lf 4093943829)) (node (lf 114912858317001) (lf 1153029265873731592) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 6567806593440074252326) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 918821195066474526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897432) (lf 113263120072776) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120901705) (lf 140749434142732) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 882803388063301680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 9002857885863061717048) (lf 11074183301)) (node (lf 1044936279962452104) (lf 900803496411463704) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 97926681079912863791333380) (lf 1062965521945559082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8707601874500905631764) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006484530044932) (lf 123158389719136) (lf 8781695121958818873412) (lf 1207006484530044932)) (node (lf 61027123585039) (lf 95668786282536) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 9002677715489687502856) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 1062939679261065252) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159251) (lf 105564055994432) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 81367081844748) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 1153022670817132582) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 11543904300) (lf 1351717) (lf 1351717)) (node (lf 12886450348) (lf 116562057658446) (lf 12886450348) (lf 12886450348)) (node (lf 1007691) (lf 1044939574134423564) (lf 1007691) (lf 1007691)) (node (lf 3293455) (lf 936852081955274800) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9003056044246666379320) (lf 13355835527)) (node (lf 33538393350187) (lf 7084306415907579953182) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 950360688390766642) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 140747420860436) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 878296495940796446) (lf 1153052362060709992) (lf 113810124972175)) (node (lf 35737416622125) (lf 116559507521576) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464516) (lf 7674611221371986198536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485231) (lf 1153022670682914852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007061) (lf 13825761358) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 1071946878649925644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 1098971775351783466) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059377319) (lf 12886081600) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341855) (lf 17046683768) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 140753863868428) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 1098986069003108400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 8560226102284798001212) (lf 110512261111943)) (node (lf 59927477723173) (lf 100066161770526) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 1062965523153518652) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1153025968144105492) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731948680) (lf 918841537642201128) (lf 9731948680) (lf 9731948680)) (node (lf 4094107699) (lf 1144008871808794668) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297862) (lf 1153019370268934152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 8781532974780047196196) (lf 7449944113) (lf 7449944113))) (node (node (lf 14832607381) (lf 17047249022) (lf 14832607381) (lf 14832607381)) (node (lf 4362543145) (lf 8265069192104676802624) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 97859890708492) (lf 2023635) (lf 2023635)) (node (lf 141304358772929) (lf 8707718980185845383210) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57727112241189) (lf 123154966970464) (lf 57727112241189) (lf 57727112241189)) (node (lf 1144019871287656622) (lf 17181597708) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1827023) (lf 1153012773601722382) (lf 1827023) (lf 1827023)) (node (lf 3244337) (lf 140753863868464) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p34646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ec01f8cbb195a010c0058ced04ae1abc691827b0fd50bc61178d210f2606dc69382f119f621d468887f30646337c43b8cba85e308bc69086410442335c335879303ee26ec0db82f105de0c4465d803f03a6197c3328d231a3a10bc43b8cdf22561a8c0ec861b0fd2225c4374877a1d600fc0db8257230e2b9243ac793227e1e4c1c983be8f2733b40db887519be34a467d87931a0608bc69087f310ee34423f9c3a91a320d0c17b82f50e2a043c693832319751e4e6948cfb036e1e4c691828b23151e4e6948cfb10ea337c12d89bb036e1a8c8bb8d11195a02948ba8d27063a32ec08782f5230209243f987930fd245f28bacd2919f607248b54d2990ea337c12d89bb05de0eac688828b195a348c05286a322ea340c1828d271376096c43a82ef19be0eac6888cad014a0a2c69183ad1a320724676917f19be1a8c0fb8cd7225609243f987930fd21c940ec81d70c5218bc336804f1a4a34a465b517599be07dc110822f19ae44ac690866b03b245a4124487599da0a1c1428d231a2245dc67d918922e91e6e3cd8874a2ef33b48bb810f19760c548ba517799da06dc8a79176a2df22543f349bb836e06c40d981b519ae337c67d89bb0442340c8b782852317344418a83171976349c8b9c10f229d45be0da8cfb036645bc66f50ed997600fc08790ed03a526ee0d98cdf036e26ec32f8287039926ee48686a12316349a26dcd2309b633b235fc1b7008619940e846478c8e132435f46a19a4633b40db81cd09b719648b941cb921a349c69181b70d3e1a843518d2519be462c48781cb1a3a002c12a8cad09b60b2c26489baa31706dc1428d1106160c8c67d8cbb007e043c0e890ed8c420bea486c6631a4633b438290ed1a4219bc34a47eb9a3a32b469184db099224323cbc7970fd52b960db81d30cca347432f8d2319da32b426d84c915c9461e12d8ced036e002c0e98cad0cbe09ec6915141836e0c0c1828cbb230e349a43bc28b22811f6e43b87daa31306dc17f8303060a344465d8d27050a461e01f866303a513f621a805f09fa19e42384d2985a61bb43b88d28a30b1b148c1c6ab0d5a177a8c0ccdf19da44ac14e83551a3145f608781b705f61c6c31a82f5007e07dc676917d22ff08948b9517d86622f945f38cd703ae011c0278023196e45ee05680a922f305fc2ef51779a4e0c5c8bacd03045e45ce3828d20a2e31f9c44a87faa2df06dc8b7861f0c420bec00d8256a2df06dc0e9800b001a0bec3178256a2db349c8b5c7150e49450e0db9142a2d31fa48b3c8970fe545960db800b03a5458e0db81d2a2c345643d7513f836e44fa8afc4330086199422b47898ee21e228aec4330086199422c515b836e19640e65159912a1fc2270c57b06c9136e27085cb09b5455e88a818890e71afc05e88730f6f21843db51558b4e454e2f8855e8f1f1e3c3f851458f6620b6442882c8f1f1e3c8a25151822606028a7c71505f54536052826f0179452e0db81ca921f06dc0218665039d1f8644287e0921b243c181830d1a06332c0e981cd19da08bc110890d1a41451e35c80b104ad450e331871505f600340e94ae5921e450c0e9490d95ca335c102866b05322434487800d004a32b44dd914719be0b2c37f8d24a2931abc3665147814a45143c787e703b20cc417782f519f545163d780bc95cb335c4878ae522560a941538cb71a4a02ac35a8254a287197c8a0c7051a4544fe17a82f7001a18840e949bb820226ea367c5e90b4a1832365c6cb0c3e1b3a89ec1b3009e0ac40ed47cd913a1f3289dc66f0d2503e632b869281ef03dc00980f89ceb1c543944a139426146473a4a139cea143c4f2438d871a0ddc1c78a12a27306f489bc17505f544d689a90e09ceb27bc28989e29c7b39d471e83231dcd39d619083251ce92bc6025866b03b52ade55b868b15e144d687286f721cd44ce0de91150046043c0c151318aea15cc54bc1770162177a530c5750ae602a441cc0ad0bbd207e05586af04b11e7e445888d103d1a7634e8a610d122a5a3cec88f11221e743cf88390f9212242b68152a25f223c896c881107144ae66b8ced0536337a894c5fd0b5614c43064a6581ae448a34ec68b0d0e299234dc69d0c3a1a6a893c5fd0a7e16942c64ccd840a07e466651258bfa148425a8500a24705cc0cb51218bfe442288fc2c518a71ad43774c5198a631442c6511da23a1c24383905ca23b3ec43818fb2a2371ac43755101a202067c257c17b004512a625785770951446621985590cc2116a359c1b70cca074a358c6b30d62177a88bc5af02d144560ba81770045444e2d7816aa2232194887c899109508ee0db81b904754436300858d0ece177a422c79f1089442e2ff8467096a147c280510988ce1412305c5fd0a5617ac30551078e360bea882ccd319ce082467746f38d6a0962378c6f30c4e1bc20b6c73d0805058e0b6857b02c5440e0578256a20304f40bc819ea1ff195434950fd86d60f0c87dc2ef067d43e604984aaa1ef168c1be8748a1eb05940b3808d073943be4ee89ff034a26922d9c5b3151a2e2c0d18a328b6743bc55681a114a5159629e85650b66153a879c173033143c6878838106de2d2a878ca3306d6289a877c1a7034a283a876cd251a461bec67650eb8c66187c874c03f03a5355e0d781c49957355c018802b1955355e6ab80271991) (ReplayFast.packedGroup 6 0xbee0de82fa85f306f417c42f7837a0bda0cec6030339065e30181968333180c0cc47778c021dda3bdc6010ef5485e2d592168e3b1cdc38e51478376451a305c5ab0c15494e01191a7026a0592928c5ed0c1f17f42d5860ea49f00f426c524d82e6050c1fa819f8c06067a879c60321e5492e2e68184a49317cc0c1524788ce149c2565245802a04aa921d1ad0045066e301819aa483479c3a4523d8c0248f291fc6290d2948f60a183f921e5467e39d919ea47717c40948182a473162c0b351ad8c0646b2918c439094d485e2fe9230906f485c41b52378cb21a5a91ac84b090948ce06880d7004548c62f5852b0c1948be2fe87830c1d48b62f5852109ad48ae44487448f3f1e7c20c52298a3a1c32913c88d106d489609b808f02c9488e3a68887113722742fc889b0ebd474e3a991d286f70dec910c7330e99463e30183f9231d442630180ef2211153629e854ca43f17f4307521d8ade1d3290dc43b2181486622f8488a42f223443e5215887612123ccc00710c21e6210fc21f19a1484e0b1921182ca04ec1ce47c7a25a1f1a906d20d111d213e436884ea41f17f42d6860e907b227441e487b8bf21cc443d51ab837646aa43dc6d50e1a1d8c8d4887a8ab714fc2ad51958a7e4652906c70d10ff220443f520b9e56087c8825209a3fa1d22903c687091148162c4858706c10d7e25a85de86bb0d742c5835ea407049409d85a902cd480606080fea3ff023c88951fda21e22228fdd115030547e60408075004547de1c18418a3eb0e0c8f9c7210e9147c63018173032e299406880fd234e05928aac53f22a947be1da91ed901a205644c8814901f223440790fa9017227440551eb8bda05cc30181370b5a43cc307841d030d1b7e36f91e4a3d31d2468ccd191015479e8d4888690a722744298570a3cb1cdc39d863aa3c718048e183f30b161dda8a9c53f22a520964138824a3c3228c421c881108543ee399837121f5477e2cf86870e9946c60b991b0a3bb166428e8606a3b719d434b51d9807201d48ebd115030d47560718022a3a717e439a83d90ebd466630183eb236246640bc8022a2ef14fc8bb47d5904e1f528e8c5eb0a5e18328e7c0fd02d547361908ed0a3970cfc8e4c88d101d471e40d8418a38b18041f987770bba06628e1c60107e643ca8e0c7570eaa18ea38ec5430eaa1c722afc53f0abd156e222855aa37f17cc29184b509b146f632986c6a37714fc2ad486b90da21aa04fc46b0b19027604e8009013d46e633791b78ca61a5a8dac6df0dca18ea8d9c36f067d46c630183eb028606628d7c173030d29960a08a64a35b05ec0688196a3571abc12a51a9913a226a8d3c123023e008a8d2c2ef0655468e245884b9096226441a51a1826e059a8cfc66f0ee91f4e43687d2a33b21ac4368890a33704ec39e83608d9f17f4367519982f606620e2c0370389465e2d385f10ab946562f784450ab9464e03787e78fce22543d1467f8cfe19f42c651918d6a1bb28c7c73d0eed348e0dc867f1a4545d60dc839d06a6163433f9174a26f18bc3199136a31b22443e4c86d0f9134a63308d28a317194c34a51898cb61b1a8c3c6290e4946063178724997719d465d4d27815e177a3f8c1bd0fe1340e31786c6997701740fa42f185e2340c0e58ccb06320c6c65d8d2722e706f48b942b78d4a0adc0538248a2ff016c2c6517d821e0bd60de82f48563029c1588248a2ef17a42af517580c607c28b6c12b228317c40c3512b837a1c5417c50e98ca61b12692d16f0fb934862e5818699af196c3924cb78caa1c92656c46b00452f9e05280bc97cb10bc2a4844085e333b40e58ccb05e207e466b81f7068a06f41088d210cea07cc0308063002a2f945f382f90c421c642c683a10b5e1a623c9c65304521e4a17ec1bd0c4e18bc0fa801505f90bc6178834522d91fc6009801b03ea18a417e42f199da06f466b87f105320a9489582a7196e0bc469247f199da072c66581af0fe222543ee917521d207140188cac8fe3335c67687f122d9337e05180b48fe31fc43f381bd0396332c0d783312282075c30c866d000a013c6928cb722ea092466f86b5059602ac12c51758396332c1398caca2db06f417a81cb1996043c65d81bd05ee1c541928d26a283072c66581af06620d1466b81f903b1446632a916aa1db169c2c650e98396332c31e864f22d934a62ac872c9a47018c0f94d1d808244623d8c8970f61346644e88868feb1fd43cb913c95cb18bc376478d8f1a001a4ddc2c300ba095431381f4921b1f9c44a87fb05d91e463c8800690ef197c3634875880e0e7a437c6b70bbd1936217864d0a92110a3e5c1b721d1135626a84cf0bbd1e863d087ca83a306dc32c81d08fe7197c3f5c1b703a11e4e33a869488b710cc22d478f80c61632350c05d03e1136e3d888970ff90bc605586f283a7198c0e6c1b70399072e0db81d305e2136c0e8800d0396349c486914f050e0a2c67d8cdf075634420e5c1d3036e136c0e8803f197632b4012800d05e2096c35f8d1d13760c441918cfb1a220bd4142828b2302337c69181cb014a13243c7824889b7197c26d42f183a606dc0e6865f0d41074e0db879303a6340c8a08cfb2286349c18e90ec83a71e4c0db82f10cc6074c006803f229e32ec67d83091a221fac66f83ad1a32106c1df47eb836e198c0e9800d229e)) (q (ReplayFast.packedGroup 6 0x40e28e5c5f3030d31a61b48c68a04b108490f4c69a396295a427c53d0b2a213c5b58a5b0e6604c487b82ef2522221c4488c69204a178c2f388530f922f745de928f242e11e45d5484f8b2a1cc494887490bc6179c4438889112246a488787c90ebe15448d4853d264a474c1e085f916c62d5c1ef921714fe2d540cc812d261e054a403c84f100d4cbe1ec90faa65b1c845af532b8e422942925c5dd24954ca690f841b0af60662993d1e723a52f5e5eb8a4ea64b28a452b8a5b0e661654390931ea3972d9c8e58bde97af2d745eb91cba3a60f6409882ef0e6a472a991ca5116be2f645ea81310e66474c1ec82ef2397472c4505167a2ce1ff2990c5dd0b9a060a98fd24123a54c76210841b1cfd4c6e04983970276444a98cc44b0252448a44dc89b10c54c5e33a81f4a62b002c04b53138b26132a988c0ab004521660558858a61f11e442948778d5e21da986d28309d94c2e18183b4a61310dc2ef447788ee1d2a983c3f10dd21dea982c58b033d4c0e0f48022a5030f7494053018e621d2297fc1df046d4bf634786910c754bee354863aa5f3077c11e52f785a21bba97ad145087d0e461c886890e9d4bce416843ea5e3083c7dc47e5905e1f92977cfe10a92397a371c5ad25d11b7637186dd0c754bb632e845681cb05ec0728196a5d711c42c652e98bda487a973c54b25ab47f43a2448990aa489c2b8874d091204b41b492d4a5cb1f0444852e380be11c2970c655230e43fa96fd2cf22294b7625b84dea5b71c4c39252d98272026296bc3710e914b56033816aa5a7119c27f52d1827605aa967c07b259b04e40b252cb8d120e1c3a752c98596314a963c08f02c54b162bc858b02c94b0e22f8896a4c3178c2c8851708764982960c0db00454afe2f991bf096a4af622c865d09b94aee0cf92b981c603a401152b78be649ba95ac08d02c54ace09b91ad14ca469a958c08d02d54abe25a8506a55b199422d52ab826e447a954c5c903094a9e2c5816aa54b210c43452a3873a05aa950c13924a54a7e2338536a53b1b443be51f1826e47c294dc057046d4a6621c871f23754a5e2c38506a52b0fe40cc52939086228c3b151a38876179c8d1854ca52348242a7528f82620dbc0a951e189ce47843ae528d8bda061a945c58b03314a262ec84dea50f1cf41fc877ca50b014c04b527f8e6249fa941c8430fa1027e02d809e8b3b167408c9110a5031b543b0527f8da61d7293ec7310eb91e5629e84ad0952117421c8795221e152a93dc039012d212e425854a910322042ef478d8f1a1f72918d2310a9548861be9220a4f3119c2805277896e136293ac03d08a949ce2f6912890bf051442f483b8be647ea265c43b0a9a132c41d884ca4e3202c87d5261a4c2153291ac5e7087648d42a645c58b8a2292937c173030521164228882a4db17b48fd526b827a008a934c57b223d499e3308456a4cb47f42a5472d896a13fa393c72d0c421c9a931c5ed0c1944462f187212221498688788650be944462fa91110a9d497e0b9925d8be2060a92dc13d0229466633d81f4a2031ac43774799a21e153230dc7990c3533363a9875e95e31cf43bb49bb8cae115a44ec1df06c9226644c87448d67010c35948998ad6121244bc4b309cd22560208456911b077c1ae488b899a177a442c6d309cd220625b8022800f001c3d948798fc61edc05f4871807200f42ae486d828a218602c858c90bf04fc011485d828646623cec5a10f39216e3019100838b19440e24859837626ea158c1b10561209e1018ccc8c0f082c57841d78362075a0edc1b103b507660d881d8849306cc124443f885e10fa220c42f0881110e21784428aa314f42a844e98bee13a22a7c53d0a9d152e29e854a8beb17d4303475f8bf21d7a0c8c5fb03211d862fc87608ebb17e43ae47658bf21d92277c5f709dd13b62fb84ec89cf17dc27344eb8bee13aa404c8271011171643685c48f8321b43e04007910a001a3d3c8850f4d1e4644b87909057225c41547df912e1f7a41dc881107515c6446857090ab22344454831913220c2084c8990211201644c88049033227442a4813913a204a232c81908c9215e40c8878905f206441747bf90c21efa3d5c8610f551e3644a878c8f7722543dd461b90e2186a2e2c85f0b89215642d85c4906321742e2457190ae15c23e0c8590ae11e5642a857088cb20c423241098f820422003c795000d496633581dd836207728eec5f523b9495e129862f04a2495600d82fa8ab7169c2f7855aa44b05cc8e8c13703311d8e2fc8762a1ef1ccc87b519f8c02467a8cbc5fd23a1453e2d79224a24714fc8cb464d806a193265dc1b919750ade0d982b68d4306e43504a658c06299288fc6032245207e0dd881ea20f06f48a751038cf6447a67dc1bd220d1bce0dd86f288a710cc229445988661162665c1bb220504562a28114839f06dc0e741f3837207ca0fac1b903e909460dd82508c2317f4308460d8bfa18320f8c1b903e107be0dc81ee83db06e40f645638a7e158a2aec53f0ab9158629f8560897b10dc25e44558866115222bc43308ad14062ff85008c2717f43094471886a11c212cc1bb04b1094e0dd825284af06ec12b425583760952281c5ff0a0513fe2ff84fe8a0b17fc28245078bfe141a3bec6010ef91dd630087748ef318043bc41cb8396332a178c2f119f5) (q (ReplayFast.packedGroup 6 0xbd408886290c5e005400d817903320fbc72e81f504b23914728829b167d496e0bc925aa6f70e641958a54a6f31c9c7e9536d87ae4db29bbc17303014db609987c502e220443e98190a65f05cc0c253298f8a2d8a98fc2730502396a98ec2ef14514c3627d853689d712cc27552e58bb21de2947c6d30ec549ae0a0926a910b1464259845f11094a2e06e819a899717ac26551ef85de0f5c8f787c4a38b14a43084a3b8b2a167c51d46138efe184a810c733263d2f065e086d71675303e1f780dd0339184e309921f0af215ec8e2496fa5ca1d32401c297103e0a323e0c5ab0a6212b2309c5cf0b9a0fcc94583f30eed15962d585310c25132e2978610867f03bc0cd432b87260e64061833f0aca25bc2ca8733099617b41b4872105de1f0408c81310e4e303c734832b08ee0bd440181751016061487d842107ae183c54c47c18e421654399836920421f042f3928f08764826904854aa34b28443e2c1330f891f062f686110b2a14f426591a50e66284452485fb02660f5c29090fb1496204422f87c0a51f17b481091a58c1e2902810c77f264925be19f80c3072627f42f684cb031617b42fe842108360ef4308921f0a5e14a42b9896f05ee0bd4317871b00363e8e0ba84bd0bbd25be36582ef15562be45d983d70d7a407a4b5c17505e9213e3438fa28f1b4db4997456597aa0e640618565067d165e98681908acb132c2f68a5702322acc1eb931d03150cae734832b05ea0edc0ba8184867f0e4c5b383930186132c19f8b5e8aa317b40c144cb8bda05cc0c2842126510cfe39085950bda0e641c9836914fe17ec5148119025e27448948b5508ee1a1c2b593410efe1844284852f246a2d5a061c33f0b2e0e4c0618a7f07260e64061810982122d8a196c3bd052d04260d18a2881870e64265847b0b2e213c393839322fa045c1b4856501862f440d18a5081870e641b481f7009b14f409985fb0e664ddc4b58a5512de1c84177817107ae43ec810880d10220fc4402910f02121f243e987c1167e46941968551251e064406181c5005a01343c653778bc604cc390854f1092202c3e2c3d721f5159623d8aab0e661f14557433f909e1dfc1cc85ed243e163c307859709960e4c08b8369067e269c4c989d113fa1ccc09785fb0e4211dc4f5433f909e1dfc1cc85ed243e163c30885090c1e165c2658727072645f408b83690a5e14a49bb9379067e2a8454c8aab0aca2a929bcd32b05de40e29bbcb5f16aa2d5c5ac85658d0e159219fc733025e045c0b882ef07ae0cfc40887c90fa6054c0c8937580ce48029b9c0fb0a5203c28f1d1e30b9a46ba99bc25104ae0b2c403c7570ef9165e1cc884f07e605cc0cd91c30b1604f4095803f0b2e010401c8011001e15ec26587270e960e4c8be811706d24cdc8f185cd0eae46bc90f8257076e11ec403937315f2178c57d4807a6e62ba457c82ef0e42153c403832aa6e71dec9b98f670e42377c7ff82731e353d9e5af8b3905de3d9a9b9c5d90b9a03bc06e86e505a2470411c86910ca614e426f8a132693435c816830f1e114cde8e1813d025600fc2c5817307e6066c3a5811706d210843bf91af08f617342f0877d266e4dc499dc2cb04a14cde574933b15f131a63f087b28b2f0ef41468297030e207c2e682cb0ef9132e4278399072645f45ea8b6714ae0bbc2cb84cb266e2f6c0d18ab3238604f4095803f18d13d9e1ea82431ecd31a60b983f3033603048e1858b18d2061c2e685f30efa2eec50286d10a36037c2fa8bc910c612cc41e84ea98d310841de8fa91b3e3b441398afc89970e6452b8bd50b2e0e4c5b382ef109e45f408b85ed0efe1844307850917522814297852917762f242f384b308be3ea426587052469213e1cc839318d21c9c1c9917d0732045c1b49323109e4d06399873116d5213e99287210b2a4a443a485b7110e222440591a9221e154421c884f02e64d045b58ab505de04c41eb833ea6831d7c8e983df14fd4cd62bd921e901f4d043999341101e4c8c99a8aaea6834c8c5b193358bc64d02407c13307ae4d242db880f11421d7c99a5371a6e24dd49b98f5304fa35b29bac25d04e609c46b9537384ca099c6c15371a6e23ad46a7826b1d454dc69b88d4d04ee3aa29b8c26104be35520a3c10b028d49160049244a6df00fc9b5c66322c51d2e005801b025511ee2cd936a88ef14f423b884910a2443c42987a11112054c23d874a8f8b1c849ab456588be48d223cc04108b511de29e85650aa211e40a987c50f42214c449847688f311e42408853110e1d2a9b6d1c91142474a9b5c5950b4629329b4c5e70a9d124e24f84930b1919c633986710b194d9e37582d8a34b0eec8d253658a32468a9b1c6630e514d862f3935fa3fa153a9aec2ef13994c3e28f84d8a39b4c3c9ae91cd20314d76185830f1ddd4c3e78d930f21314d6e39a889b913617d29acc6030c0210129abc5e325214d5609890faa6a72d7c55583e517b14d46087812aa69f16549a6c7210bce4a429a5c43b0a992f3e21d909c9553293c5e781a315514d269a0934797a24d16528934383462aaa920d2410ebd4d062ca934126771ccc99d53418b2a2dac390873125214cfe3a4933da33a17d2515c7310e6628aa99dc72125214ce6398873316c94cde5ea85e317b54cd65ec85e317b94cce5ed8a572663068c559530f860e) (ReplayFast.packedGroup 6 0x10ec5415437878e26a2a1ac3d7152150ce33a943180ae07caa17c6a3049150b6a1183dd0c02180c1ed8a90a857069453a54298da62ccaa13c67b03dd509602e81eca8470f143008603078e0f2453b542180720262a0fc05703e1507602b81eca83719d40f85419809201aaa0bcc690169505630086030801504e3db80b4a82318043018a6d07be2c6aa04c04b28110cde33d81f083b30cdc0ec540f8d4a0922a06c04f057a5022a05c15100d5502633681daa80f1a9485754058d8218eaa01c66b03b5500605586f2a7ff014c0794983932a26cc0d18982a2cf029c14f90afa2ce0bb27cac67b0d413e0602e80fa85570aac7e98f5f056a3fea779cedd20be08447db433d9de60c6c85342ab855642bc1508f8085570a741558f9486770cf42b7833aa7fb084410b8ce6a7f705540a353f981560b0c12a53f7806610fc8a280b6a7eb00ac6ab52f78d5219ec27d92f6a7e700c46ab53f18932457a8b3d16704914fbe41787aca7db029414d8248a7d70fbc94553e98b5a465a9f3c6d90ec14f9622f851109d14f8e2d6816686b7162c3ba87770cf60b3c1ad81f4a7c318a487f4195832a10aa9efc31906063ac29ebd3d7176e146c28c8ba4a7bb4f7418c83031d994f7676c830d20092e5628d8b94972f143c2898b96972b145428e8b94a7b71aa436253d981fa14ea9ebc51b0a3a2e6a24ec49d0cae00f422c53d58b3214442fa53d3821a02a401152818ea64a029e8c14307d606729e7c8a3114a210c43584e70ace17d2949c6d3110a1cd494953cd8b5202040938164a797049492e53c99b063ad41408fc2a78f0a5c12953c5807a195c24e8456a78741547d7870520a52d86357865f050e1b22529c287271d28965128a5306de2d82512c371071228923aec7310eb94f06092855ca73711cc3494cd399a60844102821d1985334e9cd821703fe334a9cdd39b19893d96762827d1b252ade55c8689156d365e01c809a84cb4f041328f6504fa35ba132c26504ce365a9e0cea51d9209ac6a84ea9a7823aa46b982691aa93aa61378ea8a78336dc77482671ef54efe9df826b04fa3aaa9dfcd7904ca35729dec59b0a364cfa4a5c9690d0e252a47dc683003200442198909012a12ac34388faa777005c00c91e497431a2c5d053b99dca36cc1398fbe9d530a0475453b7809a0e829dac2611b294ece162939ea7633ea47dc830506060c047ff8e5f26de3b129d7cf991f5a0eb47a8480990a2202419753ad9d5a3c4c1318ec2a7573584789827b1d854ea61878e8ea74f3b146b1827b1e294e968a386b52747332c2ef53a19f063f541308dc2a67b4cf43a6539f8d6a094a9cec08700f6008a9cdc20b1d214e661778a7ca72f4e5c9cc8fa504ba3b329ccc26304d23ac29cbcf6b1e9e09d4752539586da3b1a730ce61272a3b3c18e8e36a72b0c6c18c8e689cc3402473083251d8d4e4e9c98d5104ba35fa9c9c26704c23ac29c8cd6f1e9e09cc752538f8cbe07329c6cc691aad4e2e2f485a5243d4e2628d898aa70f05cc91d8a6519f2106c6924ccd8e6233329c2c5e50be94e0e31286370e494e0631186350e494dfe1f98cf8a6fb179428d85f4a6f706e40db8238a6ef00fc2b15345807e010c2ae473b83ea1cec33d877ca66317c48dd53258a120412991c5bb09cd48ce2df84e6a3d31c5466b51d585ee1c6c38c8776a34b39f492f90f302e6066c094814123a9465639286610ab91d763a491e70eb9454625d80229ecf169c8ca418b8be204a40c54e658be246ba67cce7d19f1337666e814b1c91391632982389a4b44548a04cf9a46612be73e819d033605042574b5da3ca1dea554c0d301b2008a515c17702ea25960418077004506060c085cf0315258e29681048ef3470436fc7770dbe1de23d0c62105ed167606f8102865717cc0c240c38af61624255404d92c6259439080c3023201341cc832b08f6178c2a7910f11122aa41c990f708f61c842f181190a9e21443d083690346443c515815300ce222453f90f30af616242ce874f0a121a0c24184ad16a928ae096813121e629fa397c6451aae34940ed40c3809a25944b18399065611ec061839306d21cbc2108a290bc61c843998749112221ac2fa8887101646940b981850a3617cc524472f87260e644b1832b08f625943938aa901862d743978a2b26421dda5aec72107320e4c1b48749110e202c514931d234a40e473e82f49553107c4b289630732030c1c9836915524c941c980c30656258c1cc847b12ca107c55483f316ba28a25ebc62f0e512d7650883690e661c8459bd1e90f892aa639081190e4e3a3a4b2c399009a0e4c4b28aa907e64d12554c369264527ee099878c92cb01340618399072629440d18aab13fa05cc73e819b01ba03440c083bd15f2094417a8f6692c739141c9839901862d74527896312ca0da4554817305de27ec5328bd707e639f40cd82f501ba034459b802307aa020c732814b19f12aa6722839906562aa273ec179027a0662722c04d01860e641c98a5716ce0464998817305de4ddc20d8199033604f417a8e6507aa281406e8b42809b0cac5ed832b009a2f42407c7e5087d01360fb83930732030c195937b1c8a1c9c08c847b06d2203c73e8aaf16c601348a882f49cfb1c8420d8e7d16c60f5c5574e4586560e4c5b1937b02321c8419580c307260bbc3938e6905ee)))) (q (q (ReplayFast.packedGroup 6 0x48e2a29c46b28a548462d7808f24224b1aa7ac5d7222a16343168470a9e705dc25d80b2a9e3351469d82751a7d53be0de81b906c553b62bf854305f60d8a81dd03b20df104c20b8fc8a0773ee420a90409f7753ac81d4d0d9f76343410e906ea9d7104c20684171f7540eea758fad082a40eaa75c40f08163eaaa4ec08f293a51da540c3c7150153a625684a70cae116aa73c5af02ca059c049839ca9cb05d40de82f90c6a4452a71ca0129c306944d351f38b2a47ca9a6c5af2782049424c8164a463146c28789f49097227c40a83b4906314f42f3883080e7212c24240718b2a1c849a68749022e22240b2910f0b1248c2000c071000201ca3a3c7470ad21d3aa6fc5190d0e468aa6ec7310706536e2ca872129b31d2444391a9296153562f3859529a94836390859505d61a2490692caa9af534c8f7cba30d0e167c2fd8383177e2d7c22f83b90e6604cc8f785bd12dd534e1c185950bce1c84a6994d58d0e10ec932d2650e9d534e1c194d18e4216545aa8b378e662cdaa67c3c71f9953369e094c3279a499aa65c13b011a0e5c0b5489d87ee1cf409d83971139532647688ef0045531e09c807d02c948262cf85e708761c8490454c5810201d493654c3824a454a99ac19b033a173c99a54c18f1a2d8a5ebc61f17ad49e6070852724f152fe39887530da64782a5ec5a323be1a1c444888f221e44b42a6814b091552ee2d585250c1952e62d1811926994a7622f84b30a7a179c21d8485106620f440c84e70ea24a72a5bd23b05ba07a40ef809b01fd52d62bb860ca25f157c2e1871f08721d3c8978484a967050c1fa90f2a8bf14a430685770af614042ed8196a823179c9a549d387860f244e94a178d121a1c50b4a8187860f2454053fd930206944c753c381b201dc07f511da23a4f0a8f7c17123dd4cde0559336a6cb164c9b243918b460e42888c59b2221468e2c991a2a46b164c91a53fba7f650429f6c26127d92e5e28a8b96a44308549fe44658b464882218c43108c947162f691c4a85b178ca2f43b38cc20eca9fdc29928590d6e030835aa52b01549fd4a3b8b4628ea93bc5f324ed07160a19294835f06bc0e245c38b4a170aa58c75307921d7aa57c39502764f8a3afc7310ebd4546282850308de4542876c53f21d9124602c849108e152b609b816b235a47e2a38c4330c6a188c2f89470a51705cc94554ab82e64faaa54c3bd0525529e08180ff012214caa50d4a1294e0c5c1908ed8a94f40f4849831b1dd1527e1de842ca917527c1de948b030152960c385ed0f01527ea4f948b2569527e21993c1293a25e431186350e56526ca4f54a3922a1af44ae54a1a0ca3c4c1899092a93f242c311801122c60e1c779549d8c56188c34a549b8e42259aa4cc08d0d2d525e31886230d8e520aa45c11708664f044b394970bc6522c4b85497a92e10cc4bc87210a9e443c432948b12e2517c284946d12a249849ea895d237e2582a45d3e90bda1b8c4ae91290efe522aa4bc5910b2a164c4b4948d129d520e2f99482a92718d4311872aa78317c49e05489a9122322916c433086e48b2a48c6871171522645d94890efe5244a4954958b4a17a48dd547d886e18c421a862b0a5251f42805493a91a523c4ae948b12cd524621984370bd614bc26b548f886618d431185a50bd251c2a46c433086a18ac31185ab0a62129425380910d29522e4bf8979086618c431586230d26254428c843b0d0e42d429489610dd61b4c85f5489886618ac311938b09961594349897912ce25744a8921b8d0e486aa43c5eb243d521621986350c4616a4a38c725237551a63ac85de9177188c31886c5086610dc2f984d9117614bc46448bb9176068c4b848bb886618c431186c50be610dc36384d9077a51c445d91bf0a5a23741de8181002218ac3118019031a1a4ca3483f10846056c1cc83950fd607cc413890aa8d30044318801f0c46006412c80fb051a03fc04687ea9177060408b843328d24f0445d8970a8e318c431186c50be61b1c1de81870ba2060431a862b0f0210b4a3888dca90710cc21b84dea903024ca3b547fa1923f8c37d90caa8fb038437684fe917b14b426c48bb886610dc45e88c30b2a4444284851b09b222eaa3dce611cde0c0472054798dda141aa38c15f28e151a645f81a311514ef62f293bc904f334ca3488271d3a083c66c5477886610d42d784aaa8eb030c8895473837e3aa413f93bea8e3150421a839502ae1d042c654658c02150421a89558e7a51924a4c9550a1a145c4a4495592aa14444a353c18b524f02a37c1730bbd51b62198435011e16bc253546b9b0236a41318d70a8d3334c6778ebd03fa3caaa33c5f10ab9519609d858ca8c7068c46c539585de4e52a30d3db0d8a1aac3ba545f8b2217d22e1c5e90ab90ece2ac845887630ecc2e183b0a67702ac99d53278b464c9c9104a2f834628baa2ec3d713a5516e004800b01f5516649189250c75515e5c68a8f034628d2a26c25104a6002ca26545583462852303c1b10c0d514e0f08064a8a316142ba8164a89f06ec12b86310045513630f81cea897313413d8c74a8930d2c33a81eea88f08441398ab8a88b317460082611889510e32c82310076073aa19c22b286551063d587e2a87f189c3644aed89922bb2a1ec2d50cf61baaa1dc4a3013150e61f48422a607092c9814a899512) (ReplayFast.packedGroup 6 0x14a4939850927161dfc2d285f1097e45dc2e195490cc255e468c84570d7a21c4ab54ef5897e169436794710be2063477a90f702524f5ca1c92412a1e5594a4a89bb2a6a0e2446d83872a32286c0f295bb0479559621183e9230209641495535a0ca3edc382905ea8730484094938b0efe1694a3886cf0be2563c36594950cba56bc36286bf2b654f5e25f83bd2b0249064c995d1137d43de0c084bf0b4a4e2c29f85f10bfa45dca3885c32af219841de841d0e4a060c31b87150e2205dc902858d10be4d1443893192a6a4f8487b8d07943a286c35e83871a0d43deab586bd137d3bd625f938b0efe1b3c28485f1031a49cc29490f70252569c77a94390de24e5c1c492410d7a3464a54950f2b2e460412c539794b62904a8a8a4aa483418c97090649deb4e2c3bf86cf0a1212fc9398529031a43dc09495a70bfa17c429f83bd02fa107468c86bd248245ccad5958d26de54d42ef80fd228e385c9cb83890602296c1ef8ef4a4833fdc6ec949504e6457c9d550f78d9e14a4939850927161dfc2d285f1097e45dc2e195490cc255e48af84570012002c006818b10e2441c20e80ff2a6a0d749b9869b05a2346435e956b20c60e1c50d4d1996022bcca8a8af6872355a40948117097e4904ae995d512e225b452a8d2507222d8c3e28d1921ed0e461b4860107261cf40a28ae12b920e445d293d72ac9575625f83bd0842560457d86bd1ff2376c872827326de4e9aae9d2412ad2574c512c42d08460fc41f68771167e28948be8b6305de401e9b68f99055a401aae9c4bf077a560452a8afb2ba30e24ae7c6bd1b5241949b78fb304e63b62ae6c5a3025e054aae5c0b104b1572623590ecab8f451c2ef4e2ba14e063c71555c58d5e095aae1c07703ca08d2ae0c1b703760a32920ca5507124902ab4d569140156865b1839315c156061de86caaad35684ac09569030156fe57d8b630d7a0eec1779014aad35524210841b14aa2bec35e8e8b1ff242b40c7814b1c5a55a4696524194aa2f742d187310ea60f7c920556b997a55aaad0d5811402552425f8a5515f60e2435e83bb2b4240f4826c41d2099560625f9580aacb01a4ab2487b8d120f7c43d55878bba561a59dc3db07be2ceaadec42d08460fb43c055bb93764fc424c929a9377125c4dd55af8d960ef4ad755b984b207a60f48366ab470fb436583bd2b4556de3299599231556d627a85deab3f1974acf55b38d5e0a32ad8c65d0d5a1b12ad7c65d2a1e1b1422b84230c66125c24c9583004556b66ec94471e2556ae8c0958d0bbe12f400980ad1b2e03faad4c2972952543c0db82592786008aad3c6cb2b1e553ca4a55a5a7860962ad1c73d0d9655b4403950f05f6187c31186250cbe061c42f828d0bba0d9c12c82c50ef95686833958f20d9567e146959d8d5e1b12acdc6530d26566631386c4ab2f12fcaa78dab0992413aaa7c3bd24e6115c8af865d052d0d862bc857b06c154d611a9535047d0d8e2bd857906c653bcaa755958e261d62ac9c5290979460630f9180ab2318bc12c558faada335aac6c7130eb2187c96d545d87be5172ac5c053012956268fe92caab0f1dfc1f68af0ab0b3a240a6906495931ccc3988ac89a0f417476c82171a0d32f60a681511979385e822818f1c2d560e11e81e503c21012831cfb320ba1bfc8315581aa921b2aabfd56d2ab155f68128180aaf74f747368e3f0602399aabcc6612ada1c92abbc73d0ef555d67dc906b0dfe4182ab9c5750bbd55c638a9538aadf196c32e8562aadb188431786c4aad739b40a58d06aad312fc07e8ddb21a6131438490c3278a43729e7c42103014156990877ca09b12fc73690450296063c6838e1701fa36a488e9055278a131482647638966143436c93cf0ec5559e3578252aacb1a343ce55638cbe458a960c0d5258155860708102aabf198c3f5555d87be0f6c5a0555b8be254be8aa952eaab3196c391555788de141aaaac5f10bbd554e1c494b8aaa317c48cad19522a5553e0f28022aa9b02ac16e554b81da008a94dd29b047d55261de818089c315e4270529ba536025aaa3c3df19994c0e16e930305b5453e959914eaa8b037c88f554386fa1ccca5c554187e6037c0cd553fa636484294fc4ab253e12a2a9ec65d08f14b5e39992d6aa77015c04c55398cc61c92a9bc5030a0e119c29d4807a7b6201c362553583ce43fa245c68d091554ce0928180aa63045c0c0552fa2be158a59bc371166d54b638f952b8b52530aa94c7210a9d4be61c992f8aa4f0494a80952590e20592a91c2eb136d208617283c50dae1064386887f1041548639094d4935f1a1c34489aeaa3f1b5c275551d85d60ba455c551b85f60d9aa8cc1210252008aa8bc59f0bce10ec39092e6aa2b12cc22f94beaa2706ec93655118e422e229b3c62d037618cc9b3550f82ee061aa86d50d1efe407c1d59070aa1b54347bd83a71ed554361d683a92029542e12b861f22c5542621a85410b193e8e00d85451f45541e312862d0d264dea932c59524c950fe8c58653287d54165559503834a2f42a80d3c10b52499ca6152a18af64a82a7fc46f0a6553f61178497008953ee6ef830f1b3d53e62bc858b0e7a43d29d6d3ad29f209d412e8f90a9f33fdc1348f5e901320249b454f79b22152469f4f579eae09ec1308f849eaf3f6c1378f56822b04d408a52398af2)) (q (ReplayFast.packedGroup 6 0x1084a99487b985230441868c6c8b8b1c9431b91fa896304949e095012a6600f42108162872304949e0839902c6024c01e9500829b0e4443d814d0bda29442ca84b10efe184490f860f0a1215e4520868702e2171452591c513251f4e026842c8b8b10ec2fd845f253a12141f88833143e20f436b80c509d912c61c8887b029a12c4939899289630e4443d814d14b61cc45288a410d0e545a0a6c4b10bda053430785c5013a1a6caa745c5809a511a0a6c4b10efe05341b48a070e6252e44fe414d8efe12c42f6814d29761f4c21189fd0a7a179c1e08a070bf617144fc504d8932125c11f8ef580864ab23e9c77f097e0ef4ac0841d071226fc35e904d208905364f5851913fa179c21d814d297a1cc450344b1a4e612fc3e9869b1dea4d84abe842d08520da41e0959f24362b643448ff305c62c8c1f884b0ab3f1a6c56f959f0d120fc47f982e31671567e2d18adf17b21a249e3536188aa01040c04ef5a4e61f4c34d85a3077a55f477a958326c22b6277acadf15f21a241738ff28fa749cc25f804d2afa10b4a4f95810fa6560c77a8af28fa73bd457c44b197561cc429e812f0b4617ec0b887530ebe227c45088a5106215c43e984b1096611740c88b9f018214a4280557da4e61dfcabe55978d5e09620a6c14d02a2537aabed57d17462eac3989552aafb1a1cabe958387125482abec5a317b255a61c493c6aa9f26dcaa789ea8b8b05c43a984b30b8a1d7aaa7c68d00d234aaa23c3890e4e41b4a1cc72113f921ee43d8a54a78f1cc43a983df244521ee1c8887b009a11ec5e88ae126c31c8408c9361259543de01f87ea9c7b11bc0114d1989461a6a683c09104792896163881e937700fcab1487b87222f4439095d287230e44512871f292a16948a98d07097e50e49c5887b1a32107c1b486cf008226ec3bf94710bfa17c487b950f1c7a296c39883df0ea61d7c45088552392477c3e28a41145212641c995970d7e209c50d4e3d825e38f435f8393288d38f62f8950f22a601044dd94710a7e0a3c71e81bb0726217ca8c93c70932565c41389b6a1ef26fc35e9569209b0f7c5034e3d825e511a68cc0410d9e14249c5877f0b4a51c425f92730a52553cabe84571a32187c3128d250026095c9b8487b8e3e341c25f9439292a16948a98e3d2716567c367804113761dfca3885f1031a43dca87904d10f6264a826c041137606dc9f886bf2b06546243dc12f0be2543c9c5871f0b4a454ca4a80410d9e14243bf9471051e06eca8c9447209a0fa44db887b05c6272287bd0f7132538f62d29153292a0104367850927161dfc25f92730a52553cabe8e3d1a31567e683842290f7281c4db887b139150e638f85a522a65254020938b0efe1b3cad3865d2ada1b2c36284570c4e1234a1c959f0fe60e4c3a09127025a511e503878d13a150e60c694389a0f12fc36785a527161dfc2f883bd204a560420e871f0b4a454c0be84bf292a01044dd85f10a7e341c30e86650892511c50e8a5b14820f7c35e86872145511e28485fd07125684294929b288d568668c911b0d7a418a683c4bf008226ec2d285f10f96115c9209273047e341ca23c389137e1af47d98da91db2511c82e54c18c3e18843ac54a1a08a3eb413d8da2a2ab043c17d504da53601fc11f4e3d8d7a5282512ca01144a295409785a30722385c8268bdd12e225b40c58d25002a004c25f8e3d22aa5304ad083a10fd61fcc1f6873d028a187c31094a905f656e2ad0c393045a2d8c07f80c126d9530625f86cb22960e4c8be95bea2ab25c44b6818b1a4a005400985f1097e455414b828d2b461abcad283a0a2ab12fc3658afb0d7a0eec7748fc3223b09cc6db4e3d8e3e17c42b191552ab6115c5d286570d0e38f2826c3690e621d4c1ef875f114221543a6868915c20e4ca604e17897e0ef4210841b2b022bec35e90ad1ff20f5c17395a0944b280452a84bf07221c7c1c485f12b521e04826955b025228941de9581083a2bec8b186bd0cca196470b91bb223a418c2d384fb0a6541363c08a55097e0e248268a25077a560457d86bd1f663b641398da8a09b12fcaa486cb15f6060435e904cab5312fc216949f2b022bec77ac6bd0712419a1c8cef50721565e0dc835106a65724a8c557da6de55e68af9494a7af07b40f780610cfd3c4e4dd92e129293bd69c5877f0b4a51c436785fd0be214fc0c684bf1dea4094acb957d02524f5c1c98f132a1e55e4a4a86bf2b3e0a3c0dd951910be4f1ca5d8449091a1264ae483530e7e1ce4032863b049a03da9e3c53508ae0274237861f0b1a4f1c1a980ed00c955e6094958f2abe0a5a789c4bf0d96452c4df86bd2af2424c7898ff6aaf317c4abc557d8be21694abe8ef4ab2f4e2c3bf85a528e217c425f9273031655ac09095a72b2e0a5caa79495230256a4aaf55978d9e14a49398509097e346435e9597292a424c7fb915f1e2709c47895597a4e6062cab585f126de55e68c0818719964dc2ab5c5a522ee499c2e15569877641c287bc389137e1af41dd903c9deb4e2c3bf8ef521ee4f5e9eb8a292acb27ec52d53d7a682168c1c48749272f221c40587c513a1490624c887108ad43de9c5877f1dea4d0425f86cf0a1206349398529272e168c87b81170252569c1c4874911221f24ae6806724820ef4a54842301fe0b1c20252418a12573c68c50f78d9e) (q (ReplayFast.packedGroup 6 0x1d1a25ec6b909794ab62738a34a53313a49ba9218a5231a1c2325283868e1632915c5a522ed32b621a8cac8863076c21887eea3af179c343934b246a443c2b5888923bd44be3d887a4a1b72154913874f25321212273c1a109cd3c4e39e83f70ef920ce22f912e89cf3c4c1c48943128a168c2f689df24e6436c5ba86872b0614645c485a50d9e14a45c084b308be44bc090812924561d3c232871f169a46ec21c8485106620f468684e723ae13a2915c45f096614644a18945110e202c41e87c51a1a139c2748b4d23af2c6436880c107ee4c0a8c3c5290d9d454eac791bb22a601049764f1395d60efc25f89df077649cc5ba86cb0d7a560c343851917124224840818b1e25436e5c9908d0e6252e45c4508d8f064e2a82ec73306ee1d22821c6530d2540be1728fd4a03b181c02591929d0b0b941758abc992f325c0114dbf8f161dda6d3c6870a321c32686c50f018a547a64bc85f03ca01dc06d846f00c931f628780c503224a0ca8f4c718de6572c0bb85de847703c411d4c118cc64b6a564c10509f603fa2e2d13903050e4630e9186867b217cae4423b94aa05360d08b8c81e305342e286e30476304420f842107320da407885ed0efe0cf408b917d02b60e4489489fd0b2a179c390934f0a9e562456443918e4e1a6c59d839115be4a44686901d0616429a1c8d52129a10cf637193cf047717b411d833d022e049486d83908b0f19fc0f943918dc61dfc19e8125047603c46d38123072217b42d6917d2a1e2cec2fe81550d36047c2c347418c3a56622c3ccbb0e4e161c0db87eb0046187431080590e82163463e8c97062e31c26d3c6e30efe08ec19e812502460e4434d80f122fa17b42d6816b0272543c6d38b3b0e4e161a6d3c1b70fd6188c9294587a08640bc84683071e1912c63c68b00872312fc22a869b0e4e0ef4ac0914b1b4d0cf611d80f10bda16b4306816702c604d417a833d2252126425180892782060439384bf077a56041c894391cba3a243828e848723452c2c3433d83021b8c11d869b097e12c42d681670272058c1de9581067a026401d803d0e4e369a19ec4bf0dc6560420e83bd09621c9c11d869b01e216b40b3813505ea058c033877f010211548a585871b7d08ee07885ed0b5a1b8c3bf85fd067a0e4411d809302aa32ec03d8123046e475a65dc62b0c6a1d04a84423b872203c419e8123097e17b42d686e30efe06340b58139047644a4a5d950f01e6108c2028c8b2912494a645c1b926cd31be31a8631086e51a211dc5ad02d604e409185ed0476307c8eb86250c5a1a4a60fc6230c561a4a11dc5ad02d604e42c481230dc61dfc2f6860d0476543c9298423047a10dca4584050a6a0b34167850687230cf40918117097e0e4439380f10dc61dfc2f685ad0c1a17f420e958102fa32ec0aa8093011a01ec22a8535046e426c0338dbf046241742ef8c1f25221c845fe8c8f0992326a60fcc8b18de0c6c60f509b886e12ec8d3505d8baa4172825c6710d2536fe6df872129be54d41b88b549b7f2e8c94886872146426c2648dbe99770cf40be84bf0dc60ef40788117072217b42d6860d0efe17f40b58cbb20964134061868313fa16543909369221e4d049155291831a4d4a825c1230a6a08dc8259163046a08fc33a8692a09704e42c086232982469c25d85de997716b40b581390b0205f437183bd02461dfc2f685fd24e6522c07f8237234e02b406985df2982458c11a8cbb047d0cf62d68163259e021c04982370679161e3938e6106060c44a9a433da91249b2078c6e30efe0e5490194af022e412c2d685ed0c1a0cf421185fd027605ac1f4818725221cfc2c381770bb6048c08f80f121b744a486d40f18e4e063425f93610d364ab407885350a0e1bb430f86a90fd60a5c6d352ad897e522c8fc8625036e06ec31986c52952369a948c1770bae04eca77950910da469a86dc9fd0b2a1c849b4910f11124b2c4db504b8b5a1b8c2f6860d0efe52bc19e812302760e540b5818d097e4c6ca65807b0a6a108c11b83e92096061a82ec67129821a4a825c177222a4dcc715c62b086a18c421b9478867b048c08f8117072a480c393813b02d612fc1de841d2b02486c02b833d229638ac24c84a31b4f4a446d3838715722b7c35e872121b5369e82e8da70992412a948c68915721af456f87212b5a3fda715c7270d36508407e8b3b1c56410e3908ba30b3e2b7c1c393c717b12cee343868915b10cf609d816b00ce1c9c98d81df044608ac821868729be2cec19e5043974616543909369109246a4591928117550cf619e9042a43f038429942378c4a18b40dc81b70d2608da70bc595252117162e28bd10b2a385c0a68721243e045c9b48849221e202c44492cb15c20e64ade9328a53b04ec1b2521f9c2e0602078c05301e1385e2e2814d0e4e385c90f839508362f445b1872107ae42ca90fce170b8a1c9c0a684bf17a21c84836838706e22b845b1931b174a10ec86384550246021c0b14e179c2e280290dc36506ba1ce417d4e17883a10842e28727077a053425f8bd115f61c8470b8bdd2b021af483290ab070e0dc41ed8ae116c6227459f4e178e4216543a983df208e1d7c1c3889f15c2443c95a811726d117160a69533029a385c9e085a9298619842f89485024a058c0b3803d027217128fdd319298e17162f885c49823) (ReplayFast.packedGroup 6 0x491493d512d8b5a48ba846c3831062101c846888f27d2068452d8a510e62536a447c407106208ec0d08a490f061b8a418c1a1034a08ec0c6883129c625b44b88bb714aa20cc9b38bd10b2a223c5b187330266417450bc887101643f2447c1a510620634a71896d12e208ec5db81a114aa20cc9b387270706101c3c5906d072e0f1c1dc8ae108a20bac3cf4833a79616a409293c102ee05d4226802323f24b32418c383034208ec41987270bda285c4f989fd1326485c2ca87210b5a27ac30685090a4227e434387471062223c09d912d2432019c0b583972a46428634d8ff0942f08ec0d085ed070620cc39384072252483429793e909964cac5208a170d0e1d1c449882521420e7c5149059079a144c8238a4b0ee21cb2850c1a127d20ee49948a1f07ee4282906c1a10bda44a41c188330bf629245d98b9b0b5a14f42ca86870c1a14a45d7845f241a2d5c39992e6a41b0e0c0d0883317661c842f69129149216b43068529175e1424a658add241a1b5c99f8b2a90671b3c2d285e90a124e5c4f98993242e148409289eb106627e29cbc6cf0a1217a42d29197225214a45248b9b175e0494419c59f0d0e20ca9a5c4450b4e32b403c84a6a14f023c4b150a1a32e15ec297873d03be0d941e390a11fa61c2485382330209285e1d28a170d36417a99fc3f7113a1a6c1e390a715a71a243438ad2a6530f3c1728418a5cf04cc4b7472d8bd61484a5a872ca58f148430652718a621b3a19ed319067a5462932c59b267d20c62cf85fb13fa27444fc853d0e6604cc41851ef8e421d1a8bbc491224f49b409c9126a1b71cf40f4484d8a5e564a3a8c4f70b191126343859f10aa436c2b591de8477069422440f18a322132038c23b00e216b43a88125097e4f042f6860d22ee198492081650276058c1b4871f089203c48f78b750d0e1d1c443880b0f8a2d328f7c5ad024a12fc9e085ed0c1a45dc330924108664c642d6816502724b9a3a8c4490ea203c45c451538d0e1212228c387265111261c1927100e217b411d85ad01e212fc963844923de4f04a80812522ee454c8af8009007a11440c0871f07221a4c1df921113d6167c34393970e9d484611c80ff05220b0c0fa51ef889249c43a8823b00e216b42f6860d242214a48f74449a58e08ec03885ad0bda499498c93c1024a45dca428449259e4b9e392863724d9499603885ed24c94b1e938823b00e216b42f6860d01e212fc1ce92c72596484429494d6a5974f04a808125007a058a963c0f124e20e7411d80710b5a17b4306912924224f04092849902c549c61c184bf00e217b411d85ad027649c4a938751258e532c4fe52c7897e01c42f6823b0b5a04ec93895270ea21834963852913f94b1e938823b00e21b8c2d685ed0c1a1a6c0788783097e04eca9387510a122e8c56f8bbf0d0e0bac1dc882116720fdca675271847601c42d685ed0c1a04ec9a69265a25248464fe87518ea208ec03886e301e21e0a56cc37113951d46078854700e208ec3a895110b5a17b4306850913be14c44268b748ea31c843a8483188be25ba3a8c383047601c42d685ed0c1a1d44418853129a520c62ca89d10e660f34099874924e2221a3a8c72100e208ec2f685470e4e16b43068509109a1d444f594cb0d362b6417586891fe11d462ca85ad0c1a14242fd9129263652ec4db89f9241a4b2c25986d10dae22244e48f130ea205c4418484d8bce21328fdc371169946a609c95c8909b10ec343884ca1eb1974229484d8b3e2132038c0711401214609d839702d120262d781252632531c9e0843323511f3e40592e680e301c49a5823b0f9e045c09290f526ce0e0c5e885950bce153c9a78851221e1ccc41288890e8e2d8c98d8ae1078e0ee420c8211101143d625f823b0f9e048c09284550e4e4d9c0788bd128d22e923e7c23b01e212fc3e785af011e4b1c8fd92112a7e43d49b387270f1604d474782f520720c2418690991e360efc11781c9038e116c06147cf81e208ec25f87cf26ce2f441c1947916c64a3c5d285e70876499457054798e6648245d247cfa9f20e0c9e085f10b52530ca6695012796457c38f8391025a04ec09c887102de17740b183c7073a03fc06081910f9e21543a38683047207d41668dbea8d310ec3c590c6a88f119c29394e8a6a732b4255528f872e4ad28d4d115279501c611d935326960e0c5d28a010b5e023c8fd8bdd17a21cc41e985e723e601c4443852723524a3c5e251fba78217c42d481252986521433091faa6d300043d387d8a6a74d4c9a552658d1a49929a9c47301e21e1411d818d097e0f1c9b49503278216a409294c326a6457c330872502761c549e7c40126eb408c73f830d1df14da6a6e8bdca6cf1c845e853538be216a4a93534b81e22e32973c88723e54a662ca92e6890b1cc40b883df0ea64f1c3af889f1142205442a8745062e0c141da423b81e2121411d5235816a076c90ac7970f65343622f92349133077c11c44e78a324852242c4e71326139c9398a410a321a1c94c871f0b3e4ab42f68383265616948469187292a292c21c84b308be121486d912d1082223c68684e9112e477c50f80c10da21ccc5148f1307ee1774a5b484d8a962134887912d1112226294cc4e724e6290428c86870b3e4ab41c194d50e8e2944443888f230e20f48968a4b0966117c94c53298d12))))) (q (q (q (ReplayFast.packedGroup 6 0x4cf2b05c6bf0fd61964255560981560962b03c17118f94fbe321848100024fbc21f5605803e00740098d24a33b1fcc149914a9e4f0b8c79347458b361a1c8ee919d0e89580e09b91c2a25b06dc89687eaac0300ec0e855ff81560942a92d5251fe61bf47f555258e021bfc86741278b52049ca9255fd8e2a0bdaafdcea9052a2ae2afcc049223b009c037482b8c86181c21f882b0fd1289688e8297144a0a3288ec03f0fe61fac149861f01560b1c12c4ee9a23a3ba2aa6c2532a9a095a0ecc20103b157de35b8256abeb57d4767901706264022afad5f51dda0c0481f55f585fe0c1c76e554b82c605ac09185810b0a04e4aa555f38c0605cc9844f3386da07541778f32a72b07049ca55f187760bbc0e08ec8abdf048c0c055ed8efe4e2aaf5c39524054686912932f08364682af4c2852b760bec00d950aabcf0a148a555e584224fcaad4c04f054a076a04dc0570446026a76bceb31dae08147494e399c720c4476e53c982e6066a88ed5a9279209c488e53c9ab52363413e93c8ab5309fc14082751b053ba677495a91a9e0a0c9e455a984f256a2774cebf1aba09dc77455e38cfe4baaaf0c407070643c21a0c7350681577e35b8252abbb04dc88955db9d1e41b418c8f1aabb314fc2a1872aabaf101c23a55d58e7a1df2ae9c1c70471574639e82590d6e1dd2a2fc0df28be172c2e795cf8a0257362c48196ab9704dc0ce55bf8caa0e4434c55b1869656c2addc00d00160a1412b862f05f556e6240843eab670a1cab155b1859a08840f655af80b6017c2c6815f073d56b617a82f7002a18a40fa55578a325452a29c6b904a94a5e1b89296884f1dfc213542381da555a447d1c1111d4ede9db839ea82301fca2944cf899e56c29fdc59328214d5ea1193fa8fe31ae4ae542fd86aa0b043f882fd04b112262cf848888ef168423b48fb886a23ea692c18b1a494a5e2ca93568ef74a5c3bd47658ad61d9271ec4351c7956ae14987f3051956a613d8d54ab4f0084008812aab4b19643e5559f8ab2567aad1d2772a31555e25a955696db14745b655a18bc62f52acfd18909bd54862cd952082d3024c0b44a2187120dc45105599a0a2120483041698b5e030c0b455938af60d9aac4c71f2a565442984c5412611560e1358f60aafb144457b554f8e422efaaa5d1150bbd275628e89d4aa7f3abc78a826f1ac554a64368098aa4f12d428155238e424b5aa90c5e32a510d7e2ff835eaa3f3d9c8b9855aaa2f039caa555058be61b0c14b866509bd540e25a851f25a553e63448ac68d1b1c84a16919d0d194b5655480fe8a9f4b542a754ef81a6469a5b6c51516d9537e2ed8182a6bf1c8407847638bca1d8a228c59b0bc61c849af8450a9bb1c849de54db824a058aa6cc75324454a9e2bc92a686f71a241bd54d78e3e4c02a6ac519110a1b4c259845f108247842de8570a9a7077c11a54d18cba116aa67c7c9022e054aa61c389070e285295fd273257d52f62d492cf0aba11340114a4d88762932a34c5ad29954afe29791cb0bb64af21d9c041076501960f28064a2e345c40eb52298d0e48a2933c55d24ce157a911c73124454a6601f914aa51f148c95f51fb81fe041429380fa889716bc093844a8f9f06f40dc83668f8b1ccc3e787c489d303fc08280c10a1213a259bc5950e422cda51bc071146d224639894d890a7080ca0447958d120bac3864749807e557a2cbc34b0eed11d611d8597146a1e545c4874916ea11d49f4928f16f911d611d874916ea1a1c4298b4d0e6604cc3ca8b890bf62e342f1951108e91d2611d8853169a1e545c48597146a224489485e12a221d22448c597047628d40478853169a1ccc3ca8b8d2a2247ec9de896316f9214e11d87951712165c51a889127d22df42f3885316ea4a3ea8880f09123165c11d8a350f2a2e245c685e30f16214c5ba86870a3a1c9ca88911121c2045c947869a90a704ec5c48595011e16bc98d91ff02ca2b441b49511022e1a249af87468f2b165c11d8a350f2a18149f487c180e22df23cac597047628d45c685a9128625142f8883329862024a938b7d0e3e2dd4965813b0bca145c1b49469169911d62ca853d0e8a4a64443889110a621ac23a85f48e93023c29885950a7a16b42fd81330e661e543a4868329791d2604787490e8a0da434191ff0b121f02243c45f0a16121aa63c60500e152f694c88870872214c22e84a6a97301740f952ad8a1e2dfa3a7c65d0cb646ea2cbc23b025e068c5c685970712485c5ba8687232e16945c4852f0b46544408c874f11221f240a9806702091f1e0a987c72431165e11d81a3171a05249568b7c818b144c22f80c50b2d25be2d1837d0e6625ba588c3db16350f9e1f38b10a96f068c51654b58c4e1b1a346c3870d1951e63578ccaa8d31ccc932524f8be6176c9279114a72f176c0c3459787b61b5c2cb533f8d7651ac137827b1ea14ca622284d8a2ff017c8bf51d78a32475a973c9fd13d610ec4f952bda57a1362966c2e513914b0e046816b047e08d409c9316a45f14bc367512d8c46008a6dfc73d07ee36fa225c44b10e24d14022508d8a164b0a447d1b51e2520c60ef873d07ee0d9211dc831047606341c1888f211a0694a718bdd12da25c45db88330e62536ca82468d8d1a1d1a846c88f034a068452a488f9062101c44785eb225a42340d08992a41b) (ReplayFast.packedGroup 6 0x16b438f952b00c6526cac4830b09e20fdc44e8e092426102c091811f1c0e4c0c1df44f18e3e54ac99685e105de380a185c5ad024e1c7ca9580630dc61dfcac484f11c0a526c15d815b26423c4c18544f186ee103499683f71c11018e031813b0dc61dfc5c88b6706d63814502815901fd018e09382bb12f2018a15dc1b903760b62031d2630b5a1b8c2f681272a52138c6028601057617642ee87670ed6443416e806309e10aee2d686e30efe049c78982bb02ce0594185c39d259e021c93642bb824e3c4c2f68c050c0245f470182bb0bbe05f41858e068577498c2d686e3024e54a42718c050c020aec00980b105b20b6c3b784f1abc649cc50242bba4c616b4371877f024e469c15d82d90d72213450242bb83c2015c9514127980a1b8c3bf85ad0bda498c30082bb02761cf4a32858d0f9e1dc43b58e0d024e1c9c9a68e0f1c021b5ca94813b180a553c23784f10bbe05dc8d38de102ce0d0c1888e02aa532f242948a049c0306e40dd8dfb05663802093c1252aa218dc093534d8e4e383c58bcb4316071c8459c47cf8276447c6028e090f9e049c3938e0f16064d34a888b16a69b0f1c53a4b03878a5444581412782764d34901812518fa049c1cb952902c92c0e1ed8a8c85770aec7038181023e049417a87271c060c2c707473b94da0f5c58142bb8dc61dfcaee8c050b5a17b430095fb1c1a0aec6fd95cb0bba05f439d55cb980a4f5caee8e090306047c09283bf05ea380cae582b51c021fc414285df0d6e096400981f50cfe19d40ab8155047d572e3938e0f2c0e0ccc7028221061e37a215dc5ed0dc61dfcaee95fb1c1a382415d95cb0306047c09282f50e4e380c70783392c0f4cb458555cb8dc61dfcaee8e090bda57ec70682bb2b9617740ba877d0e6e0be4701833916060f1c53555fb9c1218043b495fb02ea05dc3798e01075a0bd4701473b8c021cec96793d6abf730140c186b122fa31c470183ad1c015776ada911f07f956d609d813707f954b608f812302b6024c03d82370046426c25b8534a9d31cc48f954d9832656d2a68c3eb05f140061908ec69da70c2cafa4ec99da60c1418d8ec89da73b4c1879000a99b167c8a95175a7ae0d448ba54ad8c960a049f947458e621d12963c5eb258d212e177884b23a5517ea2f94ad08363ee2a56cfd528bf108420e8faca88f463c2ee81c4a4c716b493153d3828643ca889c13900fa444a982d3050ef94d2e4389266a02f17a4438956a9ddb050c0cc4ecf87ba53623fac7f5056139e63b882d30de139a616186750d41398e32b84588d93096c3644d238af60d44030cd2303e601842c64e41850e510a71bc15b03010c2618490171cc60c841838e68861338dc1848eed06223b22184c30906463b3a71bce371c760c2c7204e63a02e398c1878e78a02f0c9418f830d202d3aa69a58ea8a77f2ae4afd947326974efc141826d1a99127e24f869a8ff300b4b06806e8fdf1fbc3fc927783b600141244079820a040c0c38181010a01e49e944458a5a4c647b3844524ee04849a59518a7fb0ef48d7433f87de0cfa068d51901a203fa95fc52f257e472c0c085db008213621f2c3e525254afe91792bea6a704dc0b594ad01fa05e40cb52d981de4932961c52928bd035e09c80d7032d4a7e0b392d902c54996210841b2045491ea9593c10cc204942f885a902c649043674e7b8c021cf44364c7d8b52202441994cc9787049492f49b5847626d25dac41b073d2ec61a182f4955b2ab418c830d20152ab673883011cd507f60fe820f1e612a9e94f853a920b4ff44c349019202241472183091da1241618f83071cd524067778e7b061a406247ecd17090241f247bc469095512e625c8506900f005400d80f48d231bfc38290e28bc30bd48be811102c9153eaa4854f0732527447e8157011e03fc1de8123023e2414ad58aa9103d153e47e808f0b5e444c09c854f293a491a2a7c08f02c6045c889813b0272162409695dd120223f447b89630b5e1a4496181c9038e11e4a2394e9018614c41de948b222a061c34184230bc20f042a78aad17862ed4b038b3c8a9f4d9c2a78aa700e22ec22a7c5950a9e1ccc5b14691811e258c47b9113027204d4953890111fa03fc08280d30a6241340618691100e071c4b8802292032404047896311ee01348898139025a57742d788fd020a149c9328c7c900f08d416682c30856201c14852658b36041428480ff0182058c93283bd2916048c88a8187084617841e085f510c61f340b88190a4cb045c8888aaa98fb0134a658ab3026a04b407f948b18f9240647e808f0b5e52744808139248f03fcaa483bd0246491c9294c7d96ce2f245dd817107ae31f45a18aa9120f048caa44901811e16bc0b28123293a23f447b808f12c616bc480890729a212ac23583bd24a603fc923c0ab2b55241e47e8905811e16bc0b2832d2952047c07f960b015632b2480c9010cb2194c1964901811e258c3f589010e820cb2403c8070f01240604789630b5e059447b847911fa0ef408f80ff2b561a54055935291fb06dc0dd83bd051923de0478809120249c447b88fc920306dc0dc8399046923f60db81b90c5a18944828695104d23de40481b7037218b4312808f12c616bca6d836907320e5434a9247104e240447b890711fa143c39985e52a5a4992b07c0012c1b51040d7533d8b36)) (q (ReplayFast.packedGroup 6 0x484c0928127057f1b8c3bf85ad00fa484c09182b70276047c2f682bf2a1e44b4a8787eb0c42187c0c3919d227209641fb90da857f1b8c3bf85ad00fa484c09182b70fd618f430e87f30d7e07440928727023e498caf387ef01120afc4aa853508e212fc02f80630f8636447f8872701461f0c6798fdf135f12049fb495589f253cc237912c8fdf01f493185ad27d214a407f92e30e7a04ec15f8c5117ea315462b84c915a50ade371877f0b5a01f49098125056e1a6c3f7817d038a255415f8c1717c6022462a82170d3a11d457149558b5a1b8c3bf807d2426049439382b70fde05f40e2885728ca048c93187c327d214a407f805f08e218b43a083bf24a602ac14847ef8dc60adc2d6807d0276519439e877f2426049439381230bda498c30087ef057e061c0b988570f8614a407f805f29e9215e34d8ff11d8633cc34e821715c611d44d747ef98b2313c1908c16856f16b4371877f00fa484c09281230bda498c9399217056e519439e813b0c0202240c382bf092605dc23592530c4a06e40dd8633104e0a3436293be856f485c939873d027616b4371877f00fa484c092872724c61814300817d038a022424982b71fe23b0c67982170db50ade371877f0b5a01f49098125024f49cc3e140898e4e1f0c62c407d8bda049c08b81830b5a049c08b9263056e12648918727011201f424a86e30efe175c0bb8175225a0afc1ce82f5022e39849ef830d1c710afe3008954856f049c08b92631a3216b42f6818302ee05d415b807527d2020480b82bf225a1c9c75e83251fe10afe37185ad024e0adc9f48117202e020422a926301fa018c569877f0bda060c0b9869d08ea063c15f8ae300ea05d40bb8d19225a1c9c3f78eb91d8615245d047ef842a0c941868ef317623e9a15fc117030236147e584c91f9e1b2cabf828b1fa60c9475b42b7824e045c2f681830bae1b8c3bf85ad056e026494f8e7b07390ade15f8063024e045c2f6818302e61fbc34e818f0b5a1814438803d10ae2b4c15b8fcb13fa15249bc485780e22b8c34589e889232e1c21d8b72856f1b8c3b8803d0b5a17b44388025024e045c0c181730fde0afc03181770bb60604990877f24c612fc29084df0922187431386c704b618a439182b70fee1edc3e180bf1b2112463b78771007600f443880090bae1804185858d027656d4248806105120b6215bc61d0c4e18a4363872304b60a243e18f5f056e3fea3f7c2bf00c6049c08b85ed0306175c93186e31a3216b40a486050c02362c01780a310ae12fc05b87b50fb606ac0c78fcd0ede253404c8871007a1fbc4fe494d8272218242bc117202e27f493a87ef9fb215243938ff08db72b8c4ca807113610afe09381170bda060c0b981770bae498c3718d190efe16b430286010eb6014c55b93730132138c27d852109f20a6401d82bf0ede0b1c166858d02b225345cc8d8b1f623cac7f78f5b03f619b435282670db6215c3f74b998d3a2b4c0388ae303fe08547924ad395a62b8c3458b98929b3af47598e910d3a0824571874380e22b4a15fc11726423c4c3be839d2471049e09382bf057717b493185ad024a54acaa888712a020e44388852105750afe09392630dc634643bf85ed0e4e0afc3a18e59030605cc3e1869d00ea020423a897915c649b4345894c8e871b8c3bf8727057e1ae4093874324c634640aa815b223e311c1c18fb10d3a11d43e14c478efe1ae468c8ae306fe3ec43458ba895b31ae423a932d0d3a0ddc7d842bf824e1d0c03192630dc634643bf85ad0c0231647f88e5d024605540ad911f1f6e1a740c78fd30ede163402c809908ea14a457195e304123cba093d2630dc61dfc2d6860124e6125424c93c10e4e049c2eb87c31cba05540ad817d0b1a0afc7db873d15b22772093c5ad24c612649e0849524e61d0c03186e30efe17b40c1872702aa056c62387c3024d0afe3008fbb0ede16346258413189d049e3008c591f6e44342c685d90ede1cf43b68fd3024e3fec0c7840d057e29b23a1d2630dc634643bf85ad0bda014c07e8d8f092a126429293c1156e1c9c0c1815502b6311c07980ad221a31546258c590e861ae41bf8ae2988f056c0aa8601038a43cc8be876f0b1a311c625830518b1363e0299421013221c439387c31cb92ade054817301e513c626493f689231a7455b84f11a9e38d475c89fd0a923b0c5eb849104ae3afc426c26f1d4513c62eb860109e2213414082691ada4e94602c6f71b1d21367ed8d8d1cb6099c4fe8f5d0a92332c5eb8ff689e351e427883fd0ee20b640f9867d8c3a52d2278c4f104ce063c6c244f1831e3d52248cbd72311049e3be82dd0cfa50c2031c1270dc616b4931860100c638343b886e50dd21db4278884d278251c4092816509224c6422680ff0a69213630086e3024e018c70686e50dd21db427887271c1e1f3e07f87c3a872281235cd511172113c660292630b5a0c2c2c681591c0a05546f082bb0e4e0c74707449182720474a8981b905a90c2e24a805908e10aee2f685ad278251c4aa88871092218dc893411d827249b2031c12705321b8c3bf85ad0bda498c36882bb00c6383c1c887272702151c9e081252aa2198438887151c06047443892410a4245da08ecde1020e052465a921302c600a40fb811d0f8645bca048dfb04420c346f44063824e1b4415d86e30efe) (q (ReplayFast.packedGroup 6 0x27f49e08125089a4b7c0c140898b5a17b4371877f003a05649318237056e03cc044951d011a4f0c07f80d3234e0efc0c040f38b5a17b4371877f003a498c11b82b70c0203cc44e873d28ca0fdc07b80ff24260364a7740f78276498c29492730b5a020407e8075298a03dc08f815b234e486c12595e30ba602ca079c01d05d618142d685ed0dc61dfc9f4927324c608dc15b8601079a023415d808101fa01d407980f724da05548d3824b0166174c2c382d90ee20b521e6d27327d216b430280ff01b2034c1e69213024a469c079c0f311fe24249af8902879b17b493993e90b5a18141e6840b24a603cc206847512f1103647288eb26be239a205d27327d2004409181c708d2114c87a840a879b54aca8093450722563c9709210856f0b9453a8475168508de3008173244a47c43b5930882b30ba400e40f782ee05d4056d1f925a90226488823b11bd01b617589b51329018e1fd9224803b01b4371877f0b5a17b4300801d00c61c9c044815502b602b421a85410c6a10dca3282bf2a12443489c8fb70ede05f47d394eb1fa60ccc49440ad8dc601b400e80930112056c11b8155023e16b40318727011a021c03d877f0bda498c30091152a5a03dc62c8fb70bbe02b43b58cfb1fa63e9c2068333169903de00e806d011a018c3e140ad8c02177c886876b19f64812044c5ad0dc601b400e80630e4e0234049808700f61dfc2f692630c02060c0c08177077e022493691332a2618940db8633046e0a440ac86c50a4253d43b787c31f4e3d7c1d68fd281131c9c31a9139057e39747d383031f6e08b41868ec280c7024c15d401d80da1b8c3bf85ad0bda0adc00e9471024a54acaa892cf030606048c0958f0c6e05dc88a83bf268a112c14892e104b208e416082c50919007615b806d24c61b8c3bf85ad0c0a02b400e80630a52532c04486b901ee1b6c5dd8b6717922ea45ea836b079a12cc22f84e9107e211c887882527f60c8c20c40898e4e07dc0a48d9119e6009c23c847503561f643eb87a70f6201ac00280b5016e096c044447997761c9c67994cb011217847d384791fee1d0487a90431fbe3fc424082ef16a511e66c886bb09923f7c22a845322be0024205c61d0cae4842044cd910d963fdc2648fdf077e4d82031c06d0e4e0adc0fb81490112018c3e18d9119e6028c013804900d61e943d880b5016e096c36586bd1fed022605682b70c0a281404480f78db61c840388bb28113281437182b7003a498c29a84fb01ee13d427c8089015a1dfc302840b133601c44eb440b8b5a1c9c2f686e307063edc23c8fd308163f1c246815702fa4432246d2c520a911e6371806d003a541c05685ad0e4e1dfc2f692630c021dbc3b5858d0bbe04e40ab8177222a06043d69373077e0b34ae94469808a49b207bc7270c4618c460f86c501ee0afea4d897881ef3fec7f886f71fed03ce4a3894f00e2238a00ec0ad00da07dc93181490c0a11cc939852508f2018c00e8019003e03ca00ec605029201b40fb80ad08e649cc931852508f2018c04482b70bda03dc09c860101e62adc15f801d03061d5c3aa815725fa4134a3a40f78b5a01b4939808924c6149423980ad0e4e0adc0fb86e30efe17b40a486050c020594091847900c603dc2ec85dd0ece061c8868493077e1234234937b04b647040e487c319e63f7cb078ec288f31c9c3e18d9119e6028c01395f90f4a1ea43d887db016e06ac0388a0481ef02240fb860101ee0afc0098017008e027c23581e10e6e1dbc3b682d7097a44340be847927764bf4aa681c9047111e623987270c3e0934357847922c63ba43e18cf31fbe1fe476142bf81e62adc41c40ad856e01b4371877f0b5a17b4931860102e6489409b8197030607141fd876f0ed605aca8482bf24e6149404495af0bbe02b407a42bf826e05cc0cb92252a0e47c404494d90a690ade03686e30efe16b42f692630c0214ac9f49507056e05cc9128137032e060c0e2876f0ed605ac091811f024a542404495af11010ade931852b056e0afc970952a857f498c29586e3056e307c03695070efe16b42f68601057e1c9c6c88cf30f5a048c731867102d604e49509115096e061c26f9043077e19d414582348ce3009c62c81f70292055c114822f0ce23cbc761904300963fdc035944129591eb60b2816310a2397409a822f1d860bd41868fa6857f4fa43e142b780da498c29593e903ee052415b8123024a0afa36dcab30e422aaa15fc727097e1f0c6c88ff119e6009c9f78fdf09a211647fb86651d860a0443c94ac856f01b4931852b2a0e4fa42d685ed02ca058c0c18851026a0da40bb82f5056e230c4e794bd05de1c9c3e18fa6856f0adc4cc899d05de213a15bc8c913a252f43e289fc824f0f1c1e183c514d501f67e68fd10dee3f3a036c07d0dc61dfc30081270b5a0e740b581370b02484c0928727023e048c0a4806d0f861ae41ce927301fe1a6c56c897915c60afc15b9104857f06e455493d6856f0dfc7d8820b1e4901b66c88fb719e60adc35f87f31fbe01b47fb42b799e6181442b8ec324e6485c10986da80db009c32484c9056e4fdc21f8005105e1eb403642b788e6120485041278b5a1b8c3bf807d24260494393811f02460adc0db87eb0d7e1fcc31e82bf08e6582c65680a1024e36447ef84f11fed11c68a280bc824f1b8c3bf85ad00fa) (ReplayFast.packedGroup 6 0x3045838b050a222c2208ac7a10d9a0fbc1f983c1022a2d1439a875307c6178c2c8840b06f2226a205c3ef12420e64959840a87c70fbc8f58b3c822b0fbc1f98b470ea604dc88f83e308360e6408a8a252a910f8e39986cd0b2a0f041bc83e30bc6226a3d0c6cd07d60fbc1f98927122e247c2ca91d323ce548a366c3ef109e2ce225ec41f0dc50f8e09b83ef223e522c1f1891b25664ad4205d54902290f8e2d691cf24c50de609b91ff07de0f8c1bc840b1236247458f8b2f0a1612f4593440b87c604dc8ff83ef0a3a145458e43e3826e55121bcc13723fe0fbc9f4840b16550c9e3d087ea84cb05cc8e5411587de0f8c1328115037a06dc47995f1036e06f420d939484cb0fbc1f983e30c46007c01086350c62004447a81cf04a2534413288d106f20c9c20d8849267e525c366817f27ba39b2193c0210c6a5344af84265804218d4a6883ef003e0944a45841b04c9045619883ef14ca05cc1f983e3064e04dc25e911f18fa4acc8a791ad2a8a57fc406914b0046045417b86210c5e1b3439383c1275a2c0c5a28b2116624a4c594480dabde020420d8162864f05cc1f783c107c62b9c39a880d2476287c55f8b3907760bbc1b78599038204644d88326901b2b9c39a833107de05cc1e083e322962ba41db841b143e2afc1b7859905de07044068ec71d66205417b917d07621884317924904c609843668d5c95d3452c0b983ef07c645045748a1f157e2ce41dd81c1023238ea574c1732282452c19883ef07c61d2c8be825104cb0bbc1324ae787de0fcc5a34ab9841a3cc2534c235262e08fa50ec3d9142f1cd455c49bf9146210c84649158d0e488a489c45f0a261b4c919927c891707ec7d8438f87c62ba42458a1d122629a41c78afb034e46c4575438f95fa2adc2cf83e315d2244c534848b143a46c4a59923d15d62b9c580838f0d0e3b3a489c48b143a068c0d08afb15d626fc55b8afd0b3e01c457a868709961dfc2428b0087c7122c50e83e314d2068c0d08afb15d626fc55b8afd0b3e0df40388af50d0e132c3bf93c7160112c629e896e87c70f8c57d8afd0e662adc2458a1d026212c45758a17091628749488afc89630f8c57d8afd09162874098861309610f8e2458a1d122a244c0d38aeb02e626fc1f18b0126fe48ec57c8119189d0f8e0b993eb15ce122c50e873507c62ae68e988a12392166609882ef2365122e4df8b9915d62bdc574848b2bd62be2245cb9915d62bdc574839517c62bec5f28af30b32314457a851708764984a16811715fa219c0b192b5244e019c2458ab898a3151c5cc8aeb15ee2ba41ca8be515e62f8c57d8afd18a2058c08b812322224a3cabe4c5197c62bec48a891300ea02340408ab91076045c2284af795fa0cc45f28af714d22e64575891512262cdc57c848d2a5620ccaf795fd25960f5c177926497cb2f9408b8b9915d616bc0478bf515d22f8c57d891310122be4627cafd188f1c84399929697eb0e549684be5811e2bdc5348b9915d6244c0b18369072a2bf457488090f8a2be257bc13717322bac57b91c316012bde5cc8aeb026e303c57383dd17c62bec48a8913223e453caa280c115e62bdc2888afc97c71db455b8afd0d0e167c00e91eb160212145344ba189122282422c45f0a160b9436b8da7108a225a5ccc4070eda2bec1df8913122a069453492b303012d4e06e83fe95b30fec9454ab795e649cc4df4a6b8bd6483a3c7c78f2bc501ce2c9843b0a16117c03949cf827205aa4dac2ef201126c6402880c889700b422549999e76084479249978a5a13724aac5dd033124fe1a59426927305d449bc039025511560208454926b0fbc8d246998c521a62494c5ed0c21244608c884692131efc3f64903a54e4a72415c481005a1af44154035806a2f920eec04b0cd6082c0ee48ab8bde22aa2e2d1550b8923fe01e92ec91cf460436648df898a278a460c1730aa11f963f281ae916349ec0c14847908e4fea455c04326ed22760e285dd250d220606e924c90af49ac2c64851872a1cf41b2475f811a03fa2dac75326b514462cd85110b6a4f9441e884310c6228c2fa85b70ebd16d62cd87310b7e16d444d484f8be204942d491a0909305cc301854118dd211e424883d21191dee972877a907317ac29084d88fdf00ec0b147ad84f634523b1c3d10ec51db63718671803a1e0a2c3d50305a6442a036c06d2a5514962f993fc89eb4a840b544bd8be605cc9598182891b20cc404950088f313ec37844698be64e5c26f444b8c8656e2206c66d0d4a0acc93b42b1a2de456489e86190561102e28c850f16390f360168caa85770fec077877d0bb217742838589033d07b602e82c303d90ade39083891c2d08de8a386af2745056629b855b0a710556180903280db498c29585ad0e4e4e04092806d0c6e554208ec6a3014a03de05e9161049101b62d6806c81e704dc0cb406da782049415d844d023a059200ec06d003a1b8c3bf89de80db0074371877f0b5a17b493193e924e601b411b8089972211d4547406d801e24d449f89372a024d7c49c401d82b201b431281b7037618cc00e93e90d8a0a44489401d80da007417288c1116208ec03188aa80db0074044806d244a0fec966406d803a02242d685ed0c0a01b41728a0502aa227407980f682ab08ec4cb40f784762662079c3831192269c03887c513e6)))) (q (q (ReplayFast.packedGroup 6 0x354a103c2070412482c10d821919b108261038cd51e4a087479d4207840e082410182051a0908261038ce704163ec2103c2010412081c677448b90ba122c76b820104123af242ec85d1332083410a8f2a90bb3a4c748821b1d39122e0fc81ff09150fae30185df0b02066215ed25f077a21741f581f711f224b448d82bd083a24aa15ec85d085604541f795ff273e2ab415e492d883646c491293b69257244c5eb8256924f4e244c749138376002c00f80ab095d21760dd885d04a2095c1f7862f11f739f417d485d8026002c00d801f10ba0bd247cc1cd2296187c005825691eb57fc128817b03350fae1de914707d623d405595f711f2244caff81bb01de025449a804d11f610aa490cd09197e0c0c67e491f9a86351c1828d40923b192c9fa49138c0605cc87985ed0b02177a47dd0f30f02162c99b48f9877a23d4aff80dd136d23d69e483eb877a04541f783eb0836107412995ff04a24e7c30f862f0016006c17c8aad22c60af615e8ea1054e3c6215ece911d820af46f448e383f20bb43ff87e10f2e18566ab86152b5123863dd87ae91a745c417648cf859650023bdc621247d0aee37482ba8ecf0fec37480ef0ef60aec3b39304919b11d411d88b6919717bcacf48bb80e2256245cc8411142244a44dc68726791f163e288e0912f0e6495845698a1a17942b4856b0bea4a9444b47d590c650b23e2c1a711991d3621984370a5e17ac26c468d834623aa04ac09512f1135e3a9927e89630fcc8e8409589ae02543a6868d012a12c403888bb12b11d360d188dc8d1b0254a4484b089af0254258948908664f0425888c929160e64a4e839506d202544b0897112ce1f1447c892b0a2a1a320cac22f21ed02562588541012a17f42f688ef0c2622e204ac8ef096246c43a688e3032a0fcca388095009a108c31a86230e46008417c8011077a458cad3891a812b12c40ca83f3236202541d0842a812b188c31586950962065444d83f32386238c010863523620be4219801100321f5404a80c30a72135c50988cb213e432481383a729460ef483f48cb8d1223ea3eac4b1032a226c471947107e6008431a91b105f218c400f94ab04b21f5244dc6310c461b1429286c68fab188c31a872309620044a4194a92946073ca8684212b4e0afcac293ad119d065631581950c46180c47186310dd618d40b9854118de51c439185f311a506564719471096246c430188e3197618c431586eb0c6a05cc00885410c46006402687290f02249c63785f30d8a226ca55949f03ea06548b187d5046a040c25186929137013423d896108560f0445f851511961cc444d85e313f9238e25891b1002218c400f862b0c4600642bd91c3223e43cc37583ef03ea03d447188f10b62013404882350f02527c8b148f18af6470c0b986030a8223c2471c1730c06150447188f18be231ba471d49302e62524469c6230c561a5431887810d8a1f5615f91348e9b008431a84b123620be430184330022188c9e09225026e1f541f9948b1976013420d815f0fd61ca418444b189621d344b8948d11911d36258894511a61d3445485af11c62bca454c1a711511d364698979128a12c457a88bd0b3610cc9e0808f11ea51dc341838311e2219c42a87470e9a1c84399892c91e34e14a16895691a7251425881a711e2234c46e48f1923e2bca471c01f0032180c09b9225223e238c65d48e58b4e4cc2471c3fb01e9234e2d794cb2939230e09b91fe896325e431a8623096225143c588c30e46307c4a88687057e4382461c5f1123a521446e48b5826225ba258c5fd0a8217b425888b5117305cc63748b5896225144b088b5129e25ec47589211146210c44281a112b623649f488c2916b18c431584b10dd6307c4b088b511c623c428986870da6545486588e50a5e22b245ac945096222d423a81a112c222a4343851308be17dc21985ad2782232c4fe94b10e6214f45d048b58c0a01c44a381a111a64fa445c44b192a2251425888b512f211d44774afb9e2a376c1338f92916b0074a4785ed2be60044010812b264112c64b0845f003a17b42fb801f00322bec48f95f3291e2bf407a83fb21e604b445488c313fa22d434384b095fb447c9e4857b0ed64ba257dc01d115206844564af981ba03ca57bc1a711b12bd60d388dc95e706944564aeb9efa3f24131909495d303749554ae78bde52122e1c5c326de5252062c1710189246e48d8e61060a0c3c71c48bd886610dc2f988bc9293180c2a08948957f43cc5a9911e917722eca41442587e2109250bd4731d511f5609b87d4936357d44d890011d9126c6afa83171d91245e0be91788fab007c00c89168fa308641038f308ecb1f5445387d110861b4c1ef876509d925262f98c6e924f1d4c4bf492187921d8248fc143003e0064a5980f5223d1d863a986d30ec1135e21984370be6135a48ec1a712e1246e730947b06060c3476e49198462580248bd225223e0fbc07a48f58a1251b44a448f38d5e4fe2468c3c5168121265c186d7163519061398daa806b1904240803485ff419c17f9034901b13246dd47a1845a557a366c6a327d9102e2ca9522822b0fbc08a89c887c736046a9825d1ae10de622a8182822b04541f78a1f07e60fbc5a383790782285a1bcc3eb07de2c3208ac7a1026e0fac1f783f3078204545878b0b1232447caa2914f23d6) (ReplayFast.packedGroup 6 0x38ae2f7835e9c2f0d342c64779812a1bbc3bc86ea9c1b08944a44e038cbe0a2c3e54e01858603fa6f0c7550eae46d45ae4d4da0ea40641d68f7c9887056c4134c419dbe0c0c7684c3faa7255e206bc13701ae490a61ed0b3208e10848394831872620c261dc38902321c8473746578cae19548dd4c3986de2d9a61ac59b0b222f52619d1f902c930be2d4919483a300fc0e84c2b8cbe39120cfc14301ba067a609c2c72bfd301e24c927497e3174c29f85c91dea457424b84dc97c30b14a0f4541840a150249fc221127d2dbe10292150a812bbe1648285273d2bb6152890c83b30a8c0ec41f58cf60b3c0fa4adb8446507a56ac61927d921d607b86a5a8261fda326c2a1280d03de150940e81730a8435280f6806b02e46098035123202e46098035007630bc2e985430a7e15142e48c3d0c9a30e45f8882f188621d4704822d180e1fcc2a48c3f09be132456d8205062230ac619834505f121d605c8c13105e310c61a8d71060a30ca417c5430a7e4d8a326c53f0172304c8ae803509323bd46c785d30b92137414586b2806b02e46098d8f10ea30d401a86591b4e08bc4dc8c4322b61afc87b802517e2096c1458c39180e30fc264864d05bf20bc3dc80be806b02e46098d8f185e30f461d8c3d0172304c5f0857d0ae61acc61c84ab09020b7c63789bb188600d460342df98722fc461785d30b9230fc26f827b15d900d65f080b9182621d461a86b318721204617821d0a7e152401a8ad515de20a4026822122de2dbc61582df0c0d30ee1458705187d21d605c8c1306d221d46038d71060630ca601c853054e080c48649b9845e074243ac53f0a8a16042b9803f02d604aa3c9c6750cb21a522a0c66b2b5106fe2eb92a88173378461a80b91c12380205ccc2f017230ec0df8701188106fe05c8c3b037e1c2461e41bf97c202e461d802b041e35343f187ab0a7e19bc71c85410372003c615804b00de11cc23f8e63187102e65f0802b041e35343ef87fd0fc61eac3ee916f037e11cc7068c3d0172300c024806b0f2638ac61547938292380c12d8de1186a0a940eb82ed066221d205ccbe1037e1e4c239802b041e35343f187b70172380c12d84fb0a6612fc05f8bf08f272f840df8e0d187a11cc70b8c40837f2f84015820f1a9a1f8c3d58e031bc230d40df8dfb18060a44037804b185639843c98c3c81732f8461780b9137230f47068e589cc330bc70181bf05224bdc37f8c409c1b380c0df8e0d052139665f0802b185e083c6a687e30f561edc701825b17e238ee0378c37800a02d24dccc2f017200ac1078d4d0fc61eac3ee916f1c06378461a81bf0baa17242b98e3b1bf6300c72c8c4110a630ac114867500ba07cc0f8834b1e2630dc7308531051a40944d683c91371398670b8c2e9cb3083c0158d4d0fc61eac6fd8c031bc230d472c8c2b009601ba72cc229129138ee2398c2f1c2e310433790431c73380c0df82909c57378461a82290d35385e015820f1a9a1f748b78de1186a214c61582290cea46dc37d8c3e90a70a9c42940b98056083c6a687e30f6e1f748b78e0304b6174c29f85c918761c2461e8e1708e611fc61c865708a612fc26e8bf1208602e433486750cde00146158c41054e076a70bcde1186a00ac1078d4d0fc61eac6fd806f1806012c61582290cea25248c58c410df230fa706c53f08e6120461c84d121e91ca633087289a9b380c12d8d4d1aad382629f85451c0b056c49b4e03985e0e3c1398bf08a83150c2a0865325f538062eb85c9030537ee024806e9bc3150c18c8301180e45546194da78caa57626c7c5d70b92061a6b8c5430a8a0bea6a6c63d0c9e57646214d418ae655ca691c7b1016d34163f687bf019533f612f8db699f3096c13187cb1a79339e6738cf91ada09b46c14cf9850609bc7a94ce79b1a3d741358fc299b34cfca3582611ee5335699f8fb2997f32fc139827b04c23aaa65fccbb1aba09746bc4cbb84c609d46a64c2184e609ec6104c71a2be1d248dd415586360552637c65b2bb1315e30e861f0dd9315629f955498a317cc95e4c4f93c6146c4f344c38986371c85e84c72185237e23f88de983f174c27f44c38986434c2628dda8987130c2648dce936326c476495f493633b4c4d8416d82da0ff25f2c6a505660294a04916904912f8e1aa82cd2b592f5e17289c4974353dc6c343e387c62e8475982611d4d2e8613982671ea12e6608b92609707045491248b3916e0b944594b538902110259ec58b1a451cee093873a966300b49f7480f806e203a594c027283111e616984788bcf0a1447c40738bce01ca428c13b10a122f613995e4888b22f4222496f8a8a25ba4acc65112b124b6131892c90ef0a1c43b493f859e24fa590c6a923792c7e1a182f6879b019c1e6409b8076026a58ec22928912c6e3888cb6961f0b243794b0b9c560252583d47d01291e8601d87a0960b0a24a3c4b018162514a57ed22d0129189e16186a10c4e4fe2579c5f929a91f1e2d087c694271ad463849998b2a475a4bdc23329f925be2c094ec92c3179c989495b8706530a4acc037088507ae0f5836492af04dc9e68cf888b717cc2f8845a901f194440781ae929f16b43c5494985a23e524a3c64b1aad24b614f80a7285d11e63b884788227044c883492b861a0c4478d491ba5de3ffa42ec535290e14e2104ced904f6)) (q (ReplayFast.packedGroup 6 0x1b4c4235019812a2aa280bc43b20f9402e09c807502d53bb61fa8eeca0031efc0634b339016204c5994ffb8d164d922dfc5bf07693d5636194049d9f1af45dd49c785ca271a638c65d0951022e045823885770fec15d8e7d012a3d5215dc3fb057603bc2c5819c979b0a24ab349558af215ec4aa4bc195723f225b4c015026a4baa4aac9550eed03ae31480ea94bb0b941758a5c968f1ba404a91b493830f144e04b3386760a6c1d84b2d9cbe45f47d44af3878629fa44ec2e5138103ae31786ee81cb039407580228c0f45bc30346098bee1ccc1be86870a26477c22f8887116a20f499144fd87f2050c39e86010a56071444e819d0bae177427e918f0c12163249ac9350de2438a4acc3952335255e35e838e926b2f0436986d51659228ea9b8536912b1bf47e048438d0e4c9a3c7c08f29310c8e3a98bd883f707ec2454315862a0c8c98045bd8a0e02522ddc5bd0b750b3616686a08ec30a5c146874f2b3916ee2dd91e08adb0d4c1a8878e89af17a42d292e10cae22521f2c6cf0a5257b4917927109ae2ea45ef8bbb17920f9452b85a10ec22d9c39a856c8ec357b45ef922f17761b3c2948bc924e22ea4442884311461d84559888125022d0a3b0c6cf24e22ea42948bc92bda2f7c9178bbb110a210c45183df0ec10f9626b95ed17be48bc5dd86cf0a522f249388ba91fa62c1c9c585a512ae2acc1f295eb16cd167e2cf8bcd0dae2d1a2cfc6d5285115b60988af289d74d14638955f2a5d135e938922f1fa617a4af68b070d9e14a49c585a50c0a135c2758bbd0ada296c4278071156915b6af6922f24e216942f4938b0d9e14a45838fd309ae13ac5de860500e2256455a44eb8d0e167c2848ffb090a0e245b484491d9e24d445c8b3289af1b3c29485092bda48bc938860517562e6c5cf86d309ae12cca5f88a30ada210c3c684eb16aa03049e8807115313fee343859f090a2da44ab8a492aae292a7e9c625270622524abc957083e4d4a5b4caa1168b555c5524aff8b4a563c3a7889492b317b4a558173030e46c41db83bd12b22da45a28aff06de0f54170945e92b30e3c5b58b4702620bbc1ea824321f647b41d847e58fca2562184c1bd036e0c227e8cd171dde085c8474fcb9cae3edc1888f989433256c1c0837f14313f1e2ed95cc9f63256c8784f9d9ffe3c6c1078d2e82ab3e74766827502a93e76180830527550e361c6900b1da20c6c81c4ecd9aa23ac413d8ecc8d33188434c4f9587324ad21c6c38d1dbe0c3c8364f7ba7264e42624c3e3189239627b9d425283a03fa624c301060a31227a2c5cb0b9e02ca55ccab91efa09dc6be4ab984c2097c6dd420184023d1414e8f2284030a6c1518f8283f708047b9943303f63ee40fc8f3e83f707ec55c42019dbe3b1410c820119a250cc7504f739ee6342c1068cf49ee7084c9784f65886a10dc27f80949b4336847b28d8104f236a27b2c28304ee3eca6d0cfab1b4209ec81e4d739ae63d9413882771ac535ce6dd8eef04e63f2267ed55d14e60f745584ce799ce35cc7b9826119f93dce6b98f7b04ee35e26b9c27904f6098c6b94f5f8c521cfca8d4f5ba29600ec07f4ec79f323b1c13a90049eab4ae42574f5383820b9c7594f51827622340ef921b06ca043c91c4cbfa2964a6474843db997e0f6a79dc2611caa39741828e569ca300ec111914a9c9b09ec7a74e4b9c9639347ba83111ec5392e7258e5106063db2725c31d060a392a72dc3051af534f6724827b1a7935ee7af8d7b04f63e426a2cd4504c209bc72d4d459a7e098c6a24f2f8f9618848aa4f2b84a6094430f916499b33b4cadd916299ab336466a4c65a03e411418290aa84bb09741398d7c909b3b147b082671b250f6e1ed8c6505022132632cd4f04d235b2624cd6104c23ab2620cf2b18922fba556caad1882390a626c2751b360c046d44c49989209d4632830118e93126626830118913caea258f2b1847308c13d8c189e570c041408c649e2b3c5460e4f259e4a3cac72b830d1f313cae18c83011ca93c9675993df1c693c566128d7118370c1460d4f139ac63b141308eae989709ec6254ef384123aca76cc27b1db13b5eaed8e719ce20c6c18e8e429ce339c41928ede9da7187c310925504ad3b2617790229d873eb47e983051f393b06112915a9d5700ec8a54ea985ee0bd4317801b04ad258625989609d474e9c13a82731bb521461f688508efb1d54388877c8cff19fca0f4e63a7161b8c095417b8bde180c0bd84b71cc6177c360959495cb18a45724e9d80e22b8a749c03f22aa18843f54e918102058a73dc5d90ee6141a737c7830c21398e2f792dc8ebb16dc3ae4a7d87324e740b14a27826e059239dc11523a10f6e65f8ebf1eba099c6c643d1878e0f0c53e438d86020c1478d438b9996571a093c1270e760f541ed8a7886e70f441c6838b06e6289a72cce591cc63e9c1808ec29cc70c6c1828eb09cc335fc1828d909cb33edc759830f1f312c967d08faf060a3fa2537c715163d28560a183f525752256a4a8895245524164828a15034e06844d14a1593b6068c4cd40f58596014c27d80fd01e90f4e3248033087d03d605580f487a30f4450a838d14310f461e88ac106fa2b3a1e8c375071a2b121e7c3cf07a20f4c53743cf964a0f3c54d47e780d61f9ca044d239a461e92722c645042e355a71cc0272039) (q (ReplayFast.packedGroup 6 0x14451f8141033e07142dd414180a214cc04d8a3f14ca025408a817302822afc2dd813d01ba322c0c380ff0aca0214011824b1e890506028809b147e05cc56c819b1b76061c7e485f10aca0504593814d1005066e0288a3f013614cc08a818d25560504239837303ee024468b819b02a2291a0cdd3690355050608a8b8c80a3026c0b980512a8a037c2c48d210a02026c02880df02e6066c1e08e232a8a04f40a18137025a29942718115031a320c64385270282225c14c835b067e10c423285a120de3f24175834114ca24c44978ac31a4a060407f808302550d0639a91d3114247242b8834108c2118cad48909019d119650e8b508863235c46a8d2526c228f483e433f92ea0cfa1adcb79127624f45b88d2526c2293a0a0c5271c46162c2c484e3191239ec1ad87751e8613cc0278c5526c2159483e825b1b7600cc05180b511c20322028c05125b204540a0437b93e2146462740518daa04541bd908713b6225c07792ab0532138c0b980510a3227c21bdc1150daa14ec23988c3086203bc95592d90532138c0b980519c46320c643819b032e27fc1e0812d2672263c2d18a03139a52c44508855239215c4028837a886303bc95592d9169228c450e8b8e86f704c41be846506f60d04342843091871b5408a8173112e050c0cb8a371389225e1ff907511a2225c1ee8b148dab04540b9876702832e345eb8fc8822b0504a55811523c616ee378909703eb07d436a913483eb2f1c36b8b40822b0504a558a65236205cc06f954127922c2c0fa8527022a0cfe4b98bb91a4a4d8455e907c83eb037caa285890a02172c8d74141947e16ec8d891e30282421c4938a4d140505068f18173067e46c4501811520ea0f744614115822a1b5484b84fb1c46065c0a081f51e860a947e44a4d943a2732461c3d91611225e5b283d5168116ee8d88173190a48945c1813709620fbc50095450de2425c2dd9087112e2ee436c8bac912f143c36a8bc68b7704dc29985af1186225c2dd4a3f8a6e421c91889f0946f4c3484b86d514050e8e51b8a3e86e70dcc1d19040947b29145268a3c957b2f4c21d8ba6951310ec538498b932201c44c549a5933a1a1c4d24a4fa02e2e12523c39f2081238e35787f11a4e09623e9d1370bbd026e04d87d301361b8c34f47d38dc62aba248c47517b5053677a907d0066132443a90948137053424887d301362aba3e9c491029a026c34fcbb700e22f6a2b2c6cb22d2425204dd38b24a24ba42bc809b0d3e4254acd94610aca1f4c32f8abc8acb566c3e988e2893f14ec84344918922127c557856527164d8483e8aa1148e20364069094948f4e2cabf86db2131127e24f849108ea068452385b2893f124424f8a891515127e2488a8916f201c45c54491892208ee4d381a104762642248c90527161244928936115ad12464eb938b24a24d8483e8071092105360a6849f15a615945448a4f238a2a8455a8a99168a2aca527c4750342291e2b2938b26c241f451f8a470876293a544c56527164d845b9907d08ea2a225b9c56527164d8483e8b7316f610ec5c34ad7951241f2569c14d271649449b092e720f92af6847809d0d3a3f4474e48e395a6423a24fc14d11c6026e7e4842d07ca01342b285ed25d2184424f908f0d3a2b4c0388ae3043a08441028d171dde026c7a148e3829a1a7c84a8fc927161f4c92893612b3602748478d170d3a2b4c47e821d00e22b5a34fd38b0fa649449b0869b20fa423c4068ad2829b05348b286cb08523f2412d84072a9236ec55e829911c62d8432f88751efa1b1487b80030d3e07dc85748e3853236ec7e4825b1dde0a3401882c70582388c4718f42957b10b42148fc90d9610141c9834b2b6e28947a1908f1c4608141528abca2cb053484a916522d121be3f8886ea2d3255c5db51659f924254a4f832d2a9200fc8b248758d96096c5b0865f1efa4f6c0528875212d45868b080f6a2cb26e48a8c705211d053652a814d155d340e3108d02a2931adc3ac514192265712544ca89150944f61018ea0a26b1b4c5974ed984e63b627fdceab229600fc0b1473f84b63fea0f5c73f03d5449e4fc848913d5448e54c84891549443635e8a48a20b4cac52b509f860235fa6aecd5d061e366a7fdcee926e21d3c8a44b138fd60a5a2afc5a9213e157a45cc5ad17ea019ca578117140a4fa4939946917762ea47fd8ae28bf31b543698b128b77180c08a83ef083e4f5c7e48f43054a0a6c1538e231efa233c84b44898e621b4c244845f0b75122639885f90d0e22e422f8488a1b71bac27d82d4a1970a047fc4b2785ca2c9a82ec1e5047127061e189c0966714fcae494ff0b19221e59988868f3f0e944a4836486ef0ddc3cf905c938f271c4ee484b8ea6212a7b2cf6522a128662038a1886e7101c1b94cbb84f632ea5a9c64316a52cf62c08b3c92b30fb44ac4e45805639121e9c4c907a5067e1fa819ea17b0174ad848bd8c8a22f2855c5ef26511d963a98764a14317fca6c484b87b2212a468c3c911a1239e32d88e6856f046415b423b8476260284fc715185d41ce32b904aa0ab1bec85645c38d66170a826c3fb0dbd30ce09b91ad18650dd652b837516cd378621a84370b791b7e6f086de8d6344dc35849bf8e3a2d1a3b1c6d9137e4f9a2b4c6d90ad21d8a812c53f0e9e461280fd1830d8d283e1c08a0ea03b) (ReplayFast.packedGroup 6 0x28c69195f88897345c7e4802b08c20ebc12d83d30982421a1e9c25b0cbe06dc01e84bf09a241f46dd8ab9005a1abc1e990972676388c02480a3016e1ecc3d7882d0f76112c847850f0cde3d0c15280cb09c61de416486ee87a71abc37f91bd211d0ebe230802b1a2e3f241d7908707a6194221fc22112910f4e01e802b08c23f2468b83af1b76009c25f80bf0f661e5c3d79159087e13147be83d30c32143c7a1804b04060a6c0ed450f8cde1aa432f81b71c1a08948dc910b0dde13961678778898b118443b802a887f36ec68b8fc9212e214c7a186b7212e421c14388f31c460404a9384e513790ebe01e84bf09a241f46dd802d017e1ecc3d787b70f2e20b43d391591002112c847843f1e86012c1018853212e0ebc7be83d3053618640ed443f9b76134483e84bf0cea08948db8473087e185c1e98a531ef911860158d171f9200f425f90951b76009c13d80bf0f661ebc3db87a722b220042628f7d08c21c1c84344c584f61a8c1e9915088c309ec37d909722a20ebe3dd80270cde0cfc711804901460ebc7a18203054a01ac17681a1018d0ebe33786592206089488586968057345c7e4803d097e3bbc015820f075e36ec6b9857120fa02fc26887b3210e1f8445e93f5211e193c84c846109831c04590909688c3134484384331f92570438090970cde3d5438a8d2912010ebe68b8fc91dde083c015803d097e425413a89470fc61edc05f8dba86a700ac230406f8c9213c2028c3530b1900f61d7907d00a24f14847803d0932421c3848fc880a30ebc83e84c50982010c7e495b3157236ec01e84c5075e41f426080432b663df40528d171f92009c2398051210e125c84780b500de1eca028c4c509820ebc83e80431f92143c02886518e12423a287c1f70fe5014668b8dbb075e41f42608043004e131401e847300a2143c3d987a7223a012c3f982251e85143e28d80be898336ec68b8027075e41f4262865d007a11cc7778fc91ae6083c2608eef1aae193c84c8d1d12021c5489c81890be21caa263ccdf225e37ea262c3af20fa00f484a84c509324f142879086898b42541d7907d007a3f242629087092e4542262cd171b7600f41d7907d212a13147e4827b0ca2388c332804308b63bd40db8027086611cc26380bf0f661e9c3f586b303ee0a4c88e80ab008e54648ab46a184b61aca328c3af20fa19940218dbb004e00f42398cdf0f661e9cafc81f70fd5131668b802708e63bbc1408fc9041e2474260c7e30f6e1eac71d43af807a36ec350865100763f244689095101a00f435084730ca236ec7e488d1212a1314251908f0a1201443028b611efa230c32180a508e213042f280331906321c66f829f0f661ebc3cb882d22b21504220824901ee3d0ca1686a7212e088c33d941f10c60b3c40c83af20e913167e48dbb210e21d42628033112e02fc30b86430f5e423c8ac8e4107a63df2468c47305bd19463508dbb006600f423980510c0a3bbc3288fc91ae6225c84384a3211e22f43f187b719be230e37f8e23212e03f498648978066131497a80be88e300cc238843e90eb2d845e0406f843a1e9c37f806f1bf6425c0258e2325ee3d0a350cdbb007a3f242398d17112e0b7c84a803310e90f4e05293ed04923d0c14c829f0cea08943508e2285bf00cc13d84c905be0f4a44bcdbb1f9200cc7778d73041e06bc3fc87e3000a504a2b2c03f03011186a0b8e44819313149fb403d9b763f24064856520fa457c93a803d278a3bbc6b99501211e00c445e87e30f6e337c2308e23210e03f4942480d84b6558a39ac0a30a82013c68246d581fa026235bcf7d014a03da342c6851ddd15962b28dbb006603247e488751b7600cc7e480510c0a3bbc6b986850fc61edc66f8e2308c24f64843446188c202fa342c1af117a07dc0fc908f1e86194c8ed4565a12a3f2406486fb212e127c8a884398cde10e224fcdbb1f92425413d8465852e0e3a21cc231246d0326064907d0aca345c7e480c920fa457c777820f1ae610cc2328dbb004e425414b891d0fc61edc66f80b51c4602840528f7d03024d840dd804102422aa412840c99b763f2468b849f01924254843802700a2181429984e308722d847be8ab9014a02d43d791590f7603dc84b84fb1c46012414f80ca887310e46dd8d17004e3f247778d73041e19446ab87e30f6e1eac05a8005014a01bc7be88fd0d5e43a484745719b76009c7e48eef1ae6083c328938d017d0326843802700a2181413d84c9017e1ecc3d7882d0f4e1eec22586fb211e425c29984e309f6388c02480a30192032c14c82a505523d0c83a8b1d208208640d18b28893f4c94232cd1700a21814232849f1b76237c2b844638a36118a232cdbb00a2119484a45bb8b964e5a2d0c63f099226ba2c5c25b0d9515c683e8565a1ea062c976450f8e06423a232c6050a76421c26384638a3a278a230c4c7098a425447f907c88631b148748c7087cf0e0c50743a395060f9c5bb4373874628221adcb49162a07545664341a532060219fc4fb259107167428acd05c62c520d5c61f21ed0536a5888a7104a47da0a0c0dd07f64cd204dc80d20f9014604d8173251a014208ac6b72c11014604d811500a228fc0a0814d0b76067e06e8102829b28fc56c9087029a3f241728b270a1e2cba0cdcb97173a14645d6414da55a2de20a0c09b02e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fe15d80f9011228f607c88498576277a1eec3df07ba29b22fcc5f9109128c6a608fa294270b0c9b949e381560b0c7c046418c8250d45a749d791ea27823b2c1710eca06424cdc80105d923d61ef899a8caf03e43c1464187be275a07cc41d08421dfc1de864107ca170c07c838f1ea626da07cc5c30d9e169429f85ed0bfa03e411f8657292a1c948c0958d25c2340c1c5847319aa2ada320c3bd14261904a5589bd11ea14bcac08cd5071d19064f18a1324e61c9c5188a3b0c822f6451bcaab22a62e8a320c3bd071e49cc1db8721187a3edc1978bab26be28245de432f8e420edca748889100a28cc08c8641065d28ce1ef8a1094630ef41c78ab317be0f7ca2f81051b4614bc13d95812089284e1db8a13236243cc08889b494271c9c3e18c3d140e0f7c4d349e382c616b40b58139023e048c1de89e3232e03fcac0838f19aa02aca2749e382c604942d68bf50bc226d207cc23f046a125c33a80f893af0f6453c48a782e6060c53291ad06e920960a183fe86eb4094a8c81b703760a4215dc2bb080e1db215dca1305760edc4f1923d16ce0dd41e18a0524e64b0c56c8ba917922d0c22f851305ca1b5c20c881b107a13b484680c1177614bc4d74381940e275c4538825070228c24ebd28123a6275a518c3c9076e106496694b3143a2742509ca1305762712509c2bb14ad224e1a78e1690832d545ab8b59108a2c32410d2730c0a292450989fe8577101c3c185ed10420e0c518844902e648f415d927314ca4b0c56c8095030613a4068cfd301a113a62598733076e060c08b84d72522224c41283c308320b94595934f1671135e5cd934f174512ce5aa8b5726be2d7a15dc407089248f41cf8173070628c42f684b30576135c0c1917d13d6274434382ef20050aee91e83b7263223144e882bb0e6604c487e83c3259a202c8e344b3a47a27cc4e8954313f911261c185ed080e08ec939847515422a6428c935f155616948c38449154a2104259845f09d128c63028a4913fe264c9398a13a5862b645208a4b108a287a4ffca4900e22842410c9e3070617ac1db89ff0b4a465c5098173242e1b3c96381830a1204a44f588c513f21a1c15d88211391284e4ff85a5232e08ea4ffc40713c60e0c2f589ff02e648f40c1839f22fa28244dac72713a21f0c4da4a0f8e4e4cac98e900893ff27fc0d089a7141314bc08249ff9422575c4c949e3880e1e0a48ac75312291f063e08a8e93af2744a5989c8939b29045289209149127160d08ab2937b17b4879857b0c1926be2f692690c19262e0d089a692eb262c4c04973890242ea4a4cdf31a6e0a0471449478a36275a498c90d03b5165e39e859690af215c498405186a2014249ec02d16a5139633d81b90dd2139240cc6e9012a06ec40c493b8c021dcc50949398cbe1b12088c11105e924c683f8d11090241da0cdcb95033524be01d87ea924f09846d9491d82e61002484c0132629240600682f491ff552449c91ca91fb19ec162919088af115c75a8ce9042e3f02479c225094600eca9d46858c3a187c34281f091c319bc27d8c5290c3015443048df8076557a46bc04b223923562e6928891a319bc62948c38be6543c37943d38c6a10dc5a383d290f30c6c842485790ae41e42418d0e90eb0294238485788fa11fc689438592b628641c28a3290a73154395481985921b7a3fac95717651f8e26484708eaf120416f451f8a3e1a4a129c25b04a51b5635984688d6f447c48246a78c06215a34bd26b223d125624a84a10b191a1600982548ca33154393464f8e26452205dc04309bd000e05d8003017d15fe2bf85d50ee918663ab91c116ba079c0f183fc8c2b0fdcabb45bd8bda1b8c0c08187271615c60ba812a881b456420644c1a5b61dd224fc2752111115e22b8cc7043a3b9a22bc211041e344a225c2c1163910d61a2912a87a710d42de426788e6115a01ec267007908ae01e8c69035d03d6351826f0fe902f605791ca807b00c45f3402b9f9202f48438651098235cc7778fc90056423c01e84bf089500ae777849f01ea00ac12d8b2080573f2401e802b093e03d41158f4303f212fc1e98f7d1b7600c405f87b30f5e1f848ac8d570a1f185c9f6422b8cde194c35481b9045646e4a0f8949221613921e9c0f500563f2401e84bf1b7600c405f87b30fc21e5c4678e2307a63d0c0fc861487a719bc1158be081eb02f48438fc90e02425a05ec02b07a6127c01d880d093e0f4c32f802b007600f46dd84d120fa00cc7e484bf0a1e425c3548439211e190c07a8f7d014a02f423887b308e61e5c2b88f430a82388c07e84fb250a29ac29c4571807606dc02b82230cf6507c04c82cf0a461de207ac02b07a6143c84b8439211e127c32f803b007a36ec268907d00663f2414380f5039e388c1118cdf16de3d0a287c49f07a600ac01e8dbb09a241f40198fc9097e02e47be8e410dfe423a05cc0a501710f4e24f803d1ae63bbc6dd84d120fa00cc7e484bf0a1e0f4c847450f893e00f46b98dbb09a241f4019802b1f9212fc25188790d09127e7e49095093e4542262c25b2295127e24f84c1923200aa230c0530da910e62518438889736ec01883d390f222f21d7c15b1b2d00ae7e4803d097e345c0158461075e096c1e990871b762ae4357844b211e087424184c11c464cec9fc90971e860a9c71c44c1804e) (ReplayFast.packedGroup 6 0x4b42f685a506f21c9c3e192e7218d0df60a58486825b003c2f5920f001e132c2f5800f0c1604b430885090a42264c007938b0f8627f4974857b06fa28144d389eb13f217ec09786870712046402a80c50f8e11dc50389c900d21ccc4db883113a10df6007938b25d215ec8d881730332447c5da83ef100e0bd45028389136904b64ef89930476003c97485a512520df427e87270f8604b21bec38113150d961fb86de82d74edc0d6906c825b0e7caf0906c81a32a043204097801e4e2a02ac3890da60342007c055012e003c3388a34817f14a485b400f801e025c2f68055017e019c5be816b24e62dd428c83650b4a461c43886cf24ce2e0407e8117172202243438389223e04b43e3436596fa49cc5ba8b8926be2e420b5c09700aa003c5be81490bda02fc033860517221e0c22a923d002e2d342d5837d0e66183424c95531712519ca4a81170e3e0f9a007c09700aa02fc0b59273245e14bc3a6800f00724a3c93985ed1cde2dd45c48b9101122e0422f86870a7a48f42fb88b5169905ae04b805513bd025e02a8489012e05ac3b6856e82d7025c24480bf06ca135c0b586579042295a2b7ca112bae295a09ec173027a447a1f3c1310b461b6204bc1a10292122405f809707ce0dd693985ed00ce2acc54c868706ea2a849af8519155616948c3934b154a045c3e3879d0ade477a1bacab324e62a6434388ef00ce14bc917800f0db6045c01c8747251e1e742898aa4812f052426b84892586025453280bf012e05cc93985ed00aa019c2fe878315b248f43b5839f2bc20efc0c1811722fa195c2d28aff06ea315445380b1025a0a448af94950e3e1bb45a18b6705de0b947cc46ed8b46210436cc153231a4b5a32bc1492bc213a45d48bc917762d0c5ea86d71221135e24492c3017e025c9398055245e14bc4d780dd1cf21e0c393923d073e578426b8ba917922d0c28982e51f5d135e32b82e509ae2c0c82c46579f6e3ed458186d72a9d135e1728701160641a2007d249001e176c0048c50891305ac00e84890475128e4ff8a56891305ac00e899302d602fc00e923d2bc2019c4e88a0502620f0c2d190fb1182533c408400fa492176c927800f18a10d9693180fd25550c8e12594f2856f50f416d416b80aa1e0a09ec183027a24da07cc7310eb60e0c26b89cd01f20c8c5df8b390ec62eca07cc73101f2554c06886d9175d03e6aa98b2a802f05cc00b80191161005e0b988b11212002400b80530d2d03462d18731056e1c843ae40558efe108420e80bf00aa2f7c0688a5b140e49cc1f2809717562f643938ab526be2cdc61d8bbd16d600e49a88361232d03465ef860524c6489455a8071177a14bc503409d9fee09cc6ec4055877a108420e80bf00aa49cc1f28727012e0e3c04e80f914761bb41c48a37076e1c840688c3c81f302741de838f017e107402a809724e6108404680810b5a498c9f48d19197e118459d85090a5256040b58949031e448a04ec3bd071e02fc20e8055012e0f94939877f08420edc5d48bd5156605c41ef884b16ce22e452b812f013a560493a8bbb1d9e2f3a04ec3df24e62ea42f6852f06ca040c5e480c10a261d9204bd3c901fa26f2036c03926a101561de877f0842107405f8605071e01b4502809d2b02025c39380f9236243cc4de80550222128c1979535141e2874996432f87121f5a07cc9ff13fa0e2439094a101a30cbc7db409d8bda17f490b80d1013a27f2068d21700aa151c0688727241a30ea068c5950a8e485c32b80f880db108420e8605244a2814068806d248e2ecc15dc071155501b693185090b5a485c03692c7174612245df40d1940a498c284841d244a1dfc21080bf0c0a151c39380d12b021c8415d8093094654d41c387c195ba01c453342bb8e42165415d8aa101e22a6215dc071090a1a1c5cd40d18b5a485c96380d0812f17b42fe853f0b4a1b3c2e1809708e6126455b9495230256341c583da813b16942e1809680ab17b40b990f300aa22c204bc8710a7e027404b929b00aa41ca0b5d0a31f9a1af41738adc81f329045198914817f05ac07c80bf05761e0c3b681ad247a0222396cb9317122dd45c0901d16f911563e08b9082d7212407cc0bf083a1dfc1de816b07ca2824ac080f908a912ce55a8071177903e650483690c0a12cc9e980f9071227fa259ca0924e612ca22acbdf141249cc1b4872d27a603e452b8ba917760e3c5ea8ab30d7a10ec1ef8cbd08aa4272396c3690e5a30e452b472d94121c9c2d685e117760e3c5b386bd07b231920b5c41d017e05ac502838906d2181439693d301f227fa396c37113a112ce1b884b282d70ef43bf80bf02d60e24502416b86d205ac4c94657a42e195c9e989911476296c376ca4122a628421b2c5fd258e1cb42b985770af215ec1b0912506ca1ac433d82d10dd9195e32b89908faf0dc4514465786e226120b5d2170bda17f42d6926329b6058c0b592c702fa048c2c080950cae451c26684b709ea06dc1ed88ae8caf177ca608459203e137a0d6ca2121e103e62d692d081a3449c50340bf947a49cc07c82bb017e1694a38922f011205cc53280d124b902fe51e92730cae007407c85ed0576181435c8727147e06340b9923d073e34240d687d70f62291c1bc83bf209e096c0168dab016a02fc26480a520ca0a247ba4a47897e0efc6d5825b0005)) (q (ReplayFast.packedGroup 6 0x1e42f8818b2c0a061cad584850ba217740f4832d0d76238c1f484290f021cf4aea83d30da2233c3748d2501fe040c033886d0a12163c0a98a4114961a243858837243101e62b681ed2a92045c098839500f2165422885a3955e01c45db445188a24d0a2caca5508a229422b6c1ed2a920ef4ae0813107260e5430283e50bda49cc3a595a7248a061c34d9115075e282401f80ff020a0a349b982c3104e1f020a9c68902a507a609083930d7e557c87b912d1d264cc430f81450af209641f481e882a7168c35d88e307d210a43c095d50da2233c07f810300ce1424385888310fa1f2442a921d02a512162f895c1088a169c3b086bf2abe239203cc3952a924914ad383bd2b82363c1c991cb11fe01e42e89115020a16c434d803f0a4615b441341ed82620e4c4db813103da16542d18605077a269c038868913e612148e59587140d07b60f681310b2b0e544c941ed8dc62802098c1ed0b2a04c436b83e526651b5e50281318b2a07b41de81312a9258141f295c102420e843048a7f03da04c41de85952c0a0f94ae0954902420e84084c1090c13062c3ae85a30e9a2abc47794c912ca4f0c07f8a7525820f5455293550dae2044304886b15324df42228aa08e9b068c9b689710e991d7650888dd26da1d364b29200826327442ca874d0eba04c4af6878d140d1d760f68a110b2a57b40f695648e9b280437181ed132516560f693b680f317cc296807887c3266454c41ed877a54cc1cc83bd06d207b42f6801d2a1e0f84aa495ef160e570408f815b2b5602b407f82590356200a1f0ca0507c253e453f8b5f16d6165424243e187c21b6c5558ab50b2a40821f0c133166e1e345ec41ed87320ef43a687372a9257bcae08117023e056cad586b101fe041405580c103da14243ae8b6715c62acc4bc83e1015a2d0a3aed11116be4db4555474d97b61d1e5b18aaf166e2f4239bca0513a2269c59b89fc86134e0c184432792020c9a1d5d02307563e0a396d56d05ed021604280ff020a149ca2d41fd8e6e1cb40fe913c8e6f1cb466881f919b51cb667a81fd1d890a5e26882968d3f1a7c55746ed865656ac01f828c8dc7068c4d343e187c2075479346d98f5a33a21e9c09501c20f4a0f5c1eb111d1b4e13d8fbe87a7188c1e9417982f230ca259c6f71fcd05e609b860302f2496c0cb82f701be18a438c84b28d63289407f46718af21cdc8ca46578a7e38aa320c36929ad184e0e38a688c23145428e8a388c17147444d45fb879223d22fbc2250f2515be164893a870b07dc1c240b984c202e2273c59309cd121e13d84868a7b490460341adabc206b229ac2cb11c101960a280648a43003c3c54427801e109a27ec6152ba113a62c28b3c89af003c0c044cb8bd22bfa0bdc53f02f512ce2a28b6889130e5c7a8448799f232ea23bcd710d6111561058e38889303bc04a92b887cf4dc4ae28ee887bb238c1464379834629fa1bad1490bbd0d960d08a9c857b3a8c9d390cb1b250976426825d1e2508ee1e483dc82d735f41408eae8283447c41293c8825f272407789f8825b0d940a08094818b17cc1af9100812f069c5084073801e2412034c2611f25015642c82bc801f025c1de838f00d2025c1de812d0d960154af68727001e494437180c502d604bc5258a4114a201cc52b412f801e015404b83bd2bda1c9c09686cb00d203140978ecf21c905ae97485790bda4714983816b13921af41218f90825f003c04b92511252181402a95ed0c26142403480711556269c54c8ab3238a1a1c08c8d0d15490316af686e30f864414af686bd238a24a42849251018a2ea45ea83791791031630995ed298e1b6a034c055012e57b40968bb3001e24a428492e90af6184c92886e317762a845248b9b13e60e2408c87210bf604bc34391c508ee2ebc39980c50f8e2d5c595806910622b720b5c2512bbe44c2039c68700e505063748614812f05ac5c8812d00aa003c3718097047605041f3816b828204b43028455001e1b8c1c18055012e08ec0968657028211d41ba84488283003c04b823b238a49cc2f68055025a05cc0a08183022e05ac5d48bc917762f545a186d7108d05ae007809700aa1b8ca23872702d60e0c00786e3012e08ec02a812d0cae003c02a8141288e05cc93985ed025a13a211dc48713be003c371823a890f28142f6812d00aa003ca23892924a214d497489550ae615ec88f90a10eaa0bdc371839f0e4e121c0b5c6b902d5121e1c189b487cf271432b40f99b2603e47fc43819a3e32c42648d2c81f313247f04055801e04b402a80f9271647149398bdf07ce0e045ea43e78dc6295a1c0cbbb02322f2480e8ba881f3281402ac05501f10de608c896080ab003c9c5872725d215ec1de92510dc604b43028379238a56041c0805517564d7c5de4381976601c44ab90e50db6303c49a4055a7161c9c398838f00aa554c390910d21c901565248055175d0de64fe8a070e6227ccaa9899281f3003c9c580f9025a181425980f9001e1b8c096860506f249cc23a808914760e0c36d889086f325d44c589de81f305cc2f6800f25d2060c08b85ab025a169407c8bbd17260e0c5ec8999175503e60b985ed001e4ba41bc8183022e47142d585a5025a1cb41bc81730bda003c974857b032e060c08b80dd238a06641e085ab0b4a1b8c09680f886f3003c97481730b56) (q (ReplayFast.packedGroup 6 0xafc4bc86350c461c8c3158693080a1e2ca4890e088f7178c4b3440580b2007c00886310c461b1c0108019289e101223bc951057e1d1222ec47708b90ad67b08ffd056a3f5223bc47708ea1f1223bd46311d50fce1f98bc088c70f04578812688bb25a445d88e888a303e448d8bb28827104c20a84172079104e7e184131f65109e04a8433086e17cc987442598d200f2202c059071e0044311916307b50fce55c95831b250a4e6738293071d09b604a8433086e20e20eac1d515d63d841368ff8852b0a5450b838e87c30f1c1e28a7686ef0dac17783b90e42102c443837687bf019c07f43dd831612321ded4b11142215439891f4862b1cc42c8875302e20f7caa3889f1142205488788552a4247cc18a930a876b003c946437b85de0dbc4058813107a166419d83b10ad60acc27785c10b7d0cbe4288780865b206c411881310d617d42dc85b707690c265328d2485c7003ca99428f8bda003c8d742138bda003c95f4131826204ca0eacaeb04be09e47c94191824a4cba0a3c1391fc63fb437c8fee827304e438186fd1fe904e62598fe4826751fc380870721b104c637f870921a104361a281fc82130a0c7fc40fb84de3d8204fc5ef0cae11dc37740858cb244ea03ccf3d1f6e07e410182051dba342448c905e80b30ef403c805908460fcc2168173294901ee52a8bdd143a2d8a033c0e12031016603380592666021403d8079084610b43c083f107da0164ae095492bde522c08f809f01f602343af8105258214ca07dd17d1ee62d9c5a18f3315c5027e03d954900f2108c216878107da0494a4595ef07e201641e095c10be6084c8e5950f23b21d7c0b784f5264a03042c78bdb156656842fa88630f9a06440998b66810b01ec03c8423085a1e043b783f107da1804aa4854f010a03ec922874b051d021603d807908460fc4042842d0ede0fb430095c12a9214fcb02809e81f7363c922814703a9016602c806780f201ecaa495c1085a1dfc58385ed030e176c2ee8067021a49cc1f28423025600fc01c832d14121ac4acd823e80cf17b42d691d92a95016609c807b00f2108c21687810ede1dc41f883ed0c025524ae08d8f00ce062cb028121013e016407d860914fd03ee03d954900f2108c216878107e21dc409c806703165814ae0860107da1dbc6c7809f00b2048408440598262289435895ab0206365c12c853300b212e204fc1210b4e32b4a3890ed2a324a5404f80fe80cf0c2403d81391b1e01e4211842d0f021dbc1f883ed0c02552423d92450e962f440a381d5051e0b8c2d88bb30b1a146c22e937d10ce489c07d8067240e2e8a07dc0ff020a13e407d430980f604e46c78079084610b43c0876f07e20fb43009549022e151c922874b028e075414782e306120cbc1f08aa0861301ec03c8423085a1e041f683f10272151caa486010ede363c922814703aa0b8c8be832f0b46068c50742e3aa924914ad395c100f2472c47f861322290a3e04891fa83ab28943588103092a365a09cc079084610b43c0877107e20fb4aa4812522fa04e45558b3916be0bbc1b89006827301ecaa4812500f2108c216878107e20fb408b8139011a041428491110e8d04e608b8131144a168c0818509222103c6231837a80f701ec8d889a701e201e403d81390c0a2814503807113e6485ca6689ea82730fb421341318be6472c0c082130bae17442ee8041007e0f7423440f1877a01e421283bd00f601e41f6842280f7274417185ed077a46bc502807b05c618144d3807113e6485c20289eb1086281a03dc3bd05c617b4a87807901e225dc4bc8a57120e16b493181d509ea14249238bbb00ce2f540989113027201ec5d493e315c61a2c08b91a28263469c18440f185c601e40988a1103aa2a849238aab051e2a6436d80f082630b8c302807113f60b8c3028131094600745de413185c604c40ea8a5a885354c49fd43098aa20c2488a428f80f2491c1de85ed2a1e52ec8898095051e047c8d382f50e4e06dc4d8428f920e0ef42a891152a2618940db86330d8a0a3a0eac3bd05c6060409287270b5a4b1c04a83bd239605d417a8181024a241c2ed921700f25414ae08459222a11a403d87f3136104c61de807903aa04c2202c3bd05c61dfc03c842c85c70b8c2f883bd235e2804371840513250b8e17183bd00f210963c0842c85c70ef403c82e2880b0ef403c842d084a10143c04425877a54ca202d6030e6d0ebe1f8878087434d9c5ed42e388460fcc39b42138be6472ca8795ab0bb609643579505162507b6437825883d3042c2c6407b80f6273a0eac0790efe10920a9cf0f20c2084c6954131801e108c216877f080901e6098815300f214940ea897912ee2b8c0269387140907560b991b103ee0e84912884f09620f045b38bbb17b62f7c2f2851b186a16d20a9c13100f2075429291b1077a054c0b991b106d20e6442784b115c22b7456f934129b9075603c81f723620e84912884f17064aac20f83ef0e4e50941718fff1e620754996413180f204c41de80792362054e73293b6826312f4912407982620e541c9807902a62b8c50283bd0bda543caa483e524e657040c395a7248a1a6c88a83af007e03fc082828d1426209a0a9c07902620e5499940798ada04c41c9839500f2299c57081a3143501e62b681ed2a92045c1de95c102620e546c7839306d2) (ReplayFast.packedGroup 6 0x1641c781d326de4dac005800d14fa0e24886448789da13e418184871c9113e67268d6e89db3514131826f060635fa1c4d581027e01a402c936f26d600ec331838f09da35141c4848719b913b602c936b00764dbc1c78389029613b466e827b194913b6131826f194d0e2602c936b00160e22270cf5704c23f3c7968cf11fda0abc25944379eba3e147bf8f2119c23e2c21b8d788967120422a44898a4a3352034c059027e1accac084e1218612cc833841b1ff242b4034822f045a1222270c059027e56041c7842109c24dbc9b591430016460412b828199aa13bc181828089c3108409f958100b2138427c8cd904db09b427690050622419227cc42100b256041c78cd509c20164ac0838f09f20c7414044f980b2560427c838e89db09b418e83032065138609f958100b20e3c79784ed09c21496277830509f33fdc6ec82611f2113be7d28d9b04c23daa270c13f00b256948758f2f0842560400791471e56095c05584bd09c254dc451833b21a22c9437f90c889c3003c3c0800f0c021ba43b485370676324c48b44bd80b204fc875825701563cacad29299083a108400784e10206553468384bd0a6513b609f80592b4a05fc87587cb084256041c78c7518e633541c594c10ed2418a270ce511c0112f63748780896712cc872936f228612e67458303206912ce18e83051d163cbc81a406980b20e3c47c8068891308846ed8d2d21ba3d2c21bc48105461152034c0691bb50a066a28e4e84db3a2473383051cd9046602c838f038204641b7891f04f6395a104cecd1f4a09cc6cd405580b205cc9e491b1122609b40bf805483831af45ab413f84120164259925700b208242598ea9086e04fcac080591d5210dc769828122d6016475491b1071e07047699147001e027418d8325091a45540be817f091218bc38d8d41024a46ec12b8983015603fc29e8102891b4c7ca78448980b23aa48a38d71071e45540be817f0c5e1c6c2ef82570e960e54219d44b17f50a060088059029a0e3c1c981df25fe534c27093c5050245cc087803909124cc490d874b10bd0a06a338e75013a0c6c192848d0502350a04ec43305020272246c31b064a39b221bc05907d2495a179c5c70ba2060a0f5c91718462fba09fc011041201642598ed31d5256040a6800f071e10dc21087811de6123400d813f05e607ac128448d8c0201648a38d71071e441c67d93ab122e0c742468e3489675604258c05907b60e3a24ad25d0e4d11de0d1910c841301641c7958104120f6a08cc059071e443408c87f484130824210843780b2560415e838e8713460412b4209ab0201641c78477041210dc02c91472b020e3c24a817f1a3a05f4620847b0856177cafb87130156244c8a48cb70ed21c9c9e08ef309623afc75b8de91a9e3ae4886818f09920e2454f44b1ab0201641c784b104f6357c37b8d5a89633c4437f8f0a892b01641c78f25091a4f7413d8d510606354a246c059071e121671f827b29e111de23b84850502427c6c044859f4a0c047d9447784e63132104c41b086e01648a39581071e11dc104848518821942242c17d1e4a09cc13a93dd29e1082621b847700b2106c20e9581071e3104766848502fe390c79283030411121602c838f2b0211ec8c0838a88ef0164aef83f10c9d10de02c9581071e055421b847688f7305c6108bec88ef560402c838f08424e9a22ec6bd154110de02c838f2b0210dc13982811fee0c3c7d244378866357418782751afd10ce6ec82751b21055672c81551d8e3b646d5830f1aa5109e7658f07060a3b52202ce030fde558a1f5d3b51f310f4e6248f7a867748c419d851513e10cee91889ee865b3c7413d8d6485673d5c6ba42919fe2374c1308f8c84db451c60995f707d5090e0088a65235a54620dec291071d0536121894304da18dc319862d0c4a10140b9814d28b2069c46d8af9118905361e982e5078a0acc49981bd12ee05344be42b3a556030409b82e5078a0ee41b582ef0832206c462880b102620f4aa2833b0762257c159851509da159c196440591da069413643d3834e236a0dec73d037206f41fc814306cd05361dc814c84db09b44b642bf92564ea4721426d801e06ec0db95c10469090e319862500b21b1c02c838f037606dc1ed4235a6e20e3a0b7c01103764c4204ad38f0525008611e95a50469007e0088f95011a047c09192d48033474c44f881507b201641c783bb05de00641d8816f04861cea00cc3bb109500460088019291e22fc00c8433278200444548011080a22da008c011080a006404a8433278251c4a47857b2a8a1172008c01928e210cc04a91bf15ce15eca4784050d6e10cc04a91bf080a22dc136801928e2169c2198095237e523c5738405003e00440108639057e22cc22488cd11590afe311862b0d263fcc454894a84db0064a4784050f15007e00c948f12d210cc9e088d9003e2504346801911e251c200fc0190866523c4b493c115ed006600c82bf0c4618c413686c480330afc57e82bf0c0a0044010801f003225e44ae8071051e532215fc405128a0afc492897112f211ec04a84370c7223241e9927908ee25fa15fc4270da225c44bc859b057e25749be851b05ca21a443f87950e1a48a4485868312a2520457a442792f210146f088c9012a0044010801f0032037c23a94c8857f025421991bf084e)))) (q (q (ReplayFast.packedGroup 6 0x534091811f00b20e3c05680ff04a201740109299003e0f6a173c055002209fc0a691a7096e09fc0bf8123024a01641c7801f132e137c8ae845907660f6c769815484ff0044748816300ea060402a814d107508d677482931ff605bc3af421f80b20d020f9c0590d95054e0a981f3042a085c68541f3843e3b7a040c059010207dc173938f072a08d402a842104fe0e3c12e86af160a1b1c92481f318850b9e0408235084201641c782bd01020e5411a805900aa108413f81f7071e3d6c75581cd0c3a52e41738cf51e62082c7f9427f83ee429c34d423583ee016411a869b011e09fc4b1943e84ff07dc11a805922b614f211ac1f700b2154411a424184823b9c24f8fc084830904138827f1fd9090678582791d7908d611a808103ee016471b88270c4e03fa11ac1f700b2025411a408183ee01647fd808083df3fb47e082831b1504fe3b88c568103020402c838f1dd202040fb80590cfa1b2c9f4813f0482122cade81ee848319f48c5413f80b21b2c9f4808108460ebc21640818022159c20e814d03ee016465f813f071e20cc2f9824107b6451c60984df132e03fc040849d08b2122c16086848acf00440a681f700b232fc09f800f071e10ac00f8567091620cc2f983db228e189c26f899701fe020422c81f31da625643c04567803e07dc02c8cbf027e01641c785f307b6451c4cb869a813b02749d54551abde452a0f9c61d0c3e095c00981f28a9f016429ecee9071d149607f8123023e019a276c00f0f0d0e1e7d58fb706423aca1b6c36d070e2d2a25ec4bd10f23b9225ec313062e3c1a23bc23b16222a42221d45514bd10160d28a5c87d72db45b8851316fd0f8e3c38aac87a7196c73a43a1801e18043c38727047d0d8e4ad8a19159d08fe11f8c7a86c327544ed43339dbe203c828432f8f0e0e32155c2ab183a31dc1878c5e85570aac60d8c2485570c0418d8c66852331ec614830118d908fe614831b194103c6784831b21ad01a67628fb906363ffa00fc0591a06090402a85f30b8a007c8de86af196e2c8420e838f07a6380c2028919065e08fc725892105560ccc0a58a1e803f01646818055071e007c2f985c505220f8c7bd83d300d20c0432d918902fa1aac356885301e20d8c5f7429180b2340c12080550be6171400f841d097e0e3c3599563271e197c70184052a7200ec36381830d5205cc11f8e4b052224841558333029607dc50f8a1125f228a498e8b3107ae406a11fce4b06c20cca05bc00f0741007e02c86af0d8e197431e9189160a21dc1208055097e0e3c00787810c0257148a38ed30142007c2a38c550ed2396423b8273047e00cc05b9145088508fe77e86ff1dfd007e02c80550d5e1b1cae28241160a17cc0c180ab1da62f3420e9141001e1e048c488770cfa0e3c0a6874b23360fac00f823f0126396423b82730f8637dc77b8f0d031e269223bc3ed1aa235841828d5287db0fb46d5830f1b290fb6180831b1b390faeae280130c021abc0f9954d0ed208dc72c8f1504e62fe41808bf6848301646818cd704810e8e2ef835f0c021baa159cc29180209cc62e424180aa01642f982411a060e3c12e8b050746060a120c0591a06015443b865f1c061b1c35586ad00b20e3ca2285f305664ec412082611bbe0d846a443cf806a316c1308bfe87630e348aa8ed6874745541c643898bde335c2b1436384c23062034cf7b1e4a0f8c180830300d10d8618e831107d50cce79d891e865f3b0416b42b38be6093e6b887d2848300d42ef89172272392a0e0c1c11eea0c047b641c186360c3c7b14119879e0e8a078cbf3182a09cc61840699c66098469d4055802201641c7800f027e1acc034838922d2046402a91b108ba07041c9842b07da068c88693c1263603c47ca94cb0f9600fc0bf8f2f023e53043af8a6106c503c63e180f10a76435a0e0c38900d2016409f86b32b020e3c94c88f9048101561c4806900b204fc3599581071e01540e092990483556c15987f4838301a402c838f0382106c0079169071204fc359804d07324cc4886857b034643cc27640558382106c02c838f00d2003c8b4813f11f201541cc824e838301641c7806903820bbc09f913f0232003c8b483890d6656040a683b708560f04197824111f2451c7958c1315de0ec41f7881708ba21ac0d1910d2782007c4fe9537067650b2197c059071e05a61998cd4823301641c78069071204fcac08421023205a47978cd5065e0704177833389f2098c1378e60865f016409f81691e5e01a41c7841d0842003c8b4835d06c246c47288bf5049f11dc22e416980d201641c78119083a10840079169071204fc0b4913f236211740d1910d02c6394419741699c96098c76193af075a395418e8fa68233004420e8421071201a409f814d00b20e3c47c8cd91e56223425e955b02d2187c1279163001a29f408c4169871204fc25e955b00b223e42108cd9083a3cac4468069071e05a408cc119221905a609f805904ae002c8b18659097a0e3c03488f90842336420e8f2b111a07041c486b3001e3e540b48332897b01641c78069027e23e42108cd9083a3cac44681c107121acc00790eb2b4a12f412b833311ca1d2c0499474866703c429d8b2504f636f46d283331b310ace2928d7b0566152469e452584c609bc5d044ed80d2016422e838e87130044034813f029a) (ReplayFast.packedGroup 6 0x122e00784910dba10c60cf8aae883b003c558819f14050cce35487410dd50ade06486a90dd618a43ac80c90d521bac00780590f0e142414582b705a6040c169862907420fd417b92ab07222ed41c642b781921aa402c829905120adc19983a10dba145409743a1801e066c24886ef0a2a2682199c28901921aa415b86eb0cf619e43378677001e01643c384bf0a120a2c06e81fb0722156c1d081050b5e15ec23980590122126c3cf83a5035a122c19943a181b2053425284ad088e02440478067074a15141d0841d09a9032602c852101910ec60078bc48337276c28a89d881931ba435485090516003c02c80c90c42107c32d843103360cec048808f074a0ec2064c6e9029a003c02c856709ea0b4c0fd80c90a26142438581030ddd1c2e284851513b204040478a2e8a272a2c28a8a8681930164374814d0ace07ec27a82d3025a142400784910a2629ec1b586ef0192040404780910735144e28485151342040404781a7141907ee00783eb0922003c0fd870b0a262a520fdc51d0a2a2a4a064c6e90d520a24145814d001e36b47bb80a503f618f420f865d0336414423980c883f73b7c018812d09ea13940fd82d31e7e386c15887af19bd10c620f843103351c2e0078aa309222dfa37ec00f153a12445bc46ef801e268c24889da8ddb52dc5bc46e38b82060a36fc1df05b11b760078a008daf003c59f46d586960b62205d4f30815046e2e0811a8d9704946174491834a101c007849114011b1e7a68ea1061e3cda361c08d07bd0b7620082dc8d831a8426f46bd85ce060a35bd18104ad1ace2d684de8adb04a429f83e50ad6017c2b6413d827a03fa358c71f2a561b6a277d4df09bd051e6bd8ff704de3642099cf4f09de09bc6bf4131828e04c438281328d57367c6a483111bbd096e72f8fa906223ffa04ac25b01290e3e12d8cd88103096c040432386460e3a1f3c25b07cd1a9e401838e8d3b1bb41c74297852e0e3a02cc059071d1a5e12d8d028b87096c2e145518aa20e3a349c25b23551a3612d8eaa8d13096c769468584b6569233ec25b1e5d193e12d8f2a8c77096c760417b82f60e3a31cc25b276518de12d8ea88717096c1c5423784b608da31ac25b182518ce12d95c48c63096c94c462d84b6456a315c25b11cd074e12d81d28c4f096caef462584b657fa311ca25071d186612d8b008c27096c465460b84b64daa304c25b2311181e12d89ba8beb096ca8545ef84b6510a2f2c25b2675171e12d938e8b83096c9b745bf84b6495a2dbc25b0f9516d612d890e8b5b096c8a345a38d820e3a145c28b071d071e0e3838e8b33096c8b1449f84b6332a144c289071d0a1e143838e850b0a141c7424d849a0e3a125c24b071d073612d81cc839f096c0e7425184b6094212bc25b04ad095612d8254883f1b0c1c741c983920e3a146c28d071d0efe12d83be87331cfc3b0838e82f30d040bc437987ee2bc20bcc49f02f10756117822d0442096c1cc804d07261acc89f854703aa107c1dd85990be246bc12d85c30b460bbc1bc931c8b470bbc5b145999f3640348078cf71e6a404c49e82a30c0e20a20eac18104b626ec01f85f103aa542c0578186886f098421b41c183823a9475683051d4d0fbe02c914107de2f32206d16f08190256a26809487bb01641ee838e8b2b1ad40e143dd891a390a008c01107b90c2600883088b270044a8b40d78022035a0bcc01102f1163e00886188adb0044353456b80221a5a2b3c011209902b600880ac8aa300447aa40e5802203922a5c01114f914f60088a1489eb004436f44e780222592257c01109e9128e00892c0893f00448a7449d8022552a22fc01118f910b6008883a88530044515441d8022493a19ec0110679102e0088c9687cb0044a8c43b3802234921d7c011095d0df600892fc86830044959432980221b72173c011234d0aee00891e484ff00448e04269802244ca120c011222908d6008885a8387004431d40238022008a0b5c011029a1c9c2ac95a282372beca9f826902d502fe02c86b31c064e3c00f8d0307120132040c18113761b5203ac21301022ef403a83e5042602045d98593051e18140108aa109462eec3439568810301d414783e5001e49cc10993610c0a01641c786bd0a32020421d811b106a070c34384e708be01c436580bf1549070e007807500b20e3c35e8081023620d421d851907ca49cc10993610042070c52c8235179614a436590b6846b10ec2c9851900b20e3c35e837d12c1070e007811b107e221421d851900b20e3c35e83e5001e49cc10993610d9602fc5e4411ba21e10a2040c3e517aa0a3c1f28605057501d6939821317360a3c9398a990c0a01c49398ba8804301d41cc802080eb01d40408ae280eb020403a8021072a2b1a03ac059071e046c03a800f24e64fa48f595ef0d361a74365914b048101d6040807515c1046e040807515c201641c7800f24e64fa4af7869b0d96452c3a1824080eb166c1b88733029201641c7840700ea178c2058c470e42182c444811b277a2014887854b07760bbc59b83290352070c97987d880eb053403a808115bd01d6008883300aa0f72010c01100b209fc08f8123029a008403a911523961b2c02c8235071d01d60108423085a402c2d6801304fe048c02c878107e209441498059071e558c1f3402180220b9c03a801304fe)) (q (ReplayFast.packedGroup 6 0xaac0be80c30ed60e32076c17d1ae245548be871b01da13b411f80c301e103b60078dbe8153016429080a88187134c44540a980c2168c20f82890516053402c851309a613340c981e322d63b5c05486290a861c6c061896b0745030e1a2812d0686436a054c0610a26134c268841f00b20a2c14485a30326078c8b585631dae05340078551163e19dc33d866f0dce19e416a80a90c06037429c82f7068e030c1d28517011616342a284488187053419140a985ee158c0078347018602a41d280ed113102a60b280fd27fe02a40c140c38a2e05840614517801e0e942d884a11131078e26984d1029a003c55682bf0e4a18a438887270aba15ec2d483a5073e04b40ef86eb06ce148c1fa8904818708e4061419380c2144c26684d309a2107c144828b00b2078c55682bf10f631bc39287130bbe003c3938f670aba4f842d483a5073e077c279889905ae064c07641e380c2144c26684d309a20a24145805903c618a42a1871b0e2a1c643ba8ed70a1a145c16b82db00ba52e41cf8227008a5144a7285de8a2f1004301946e83c7018420f82890516053402c85510e4a3b5c2868b1f03c60b5a289c061083e03241458f091d060c9418690d722d640b2286c34506860b5a0f1c1e3073903c6078905a8a1703449e744c1829a0aec26044f38daa0b6a073c0fd05b60b6436f80e708010e8644c83a486f31c9c3e18f9d05a503b607e890481cf0aec2c7877480c3016414580c906f20184ac785212691034e27693488187209c16940618742018487486ad01860de4145800f00b2034c29b88a301da039c290814d05ce460415f40d380c2566c02c806106f20a2c0a688090a42194c3a0878f2ada0534aac8525057d01861bc828b029a003c02c806107421e2cac7850b09e60afc0af815b2a7a08e40f08aa701fe034c17344f3ab1e54aa1d0c3a1093701640f4c4f3151e28440d3848a80c3030c1bc8289051601640f482db05b2018424d85210a17563c1c6449b86960e6a030c0c3051207a416c82db06f2016424d894f00c1126eac7849a80c31d0400784ed0ede18041fb80612862174c25ac0ff1145126e1458059071a0d2c25a41e986f20a2c007805903d21e2c218d58f057d0b4e533849115a107a60f4800f09360de4145814d00b210c406980d907ca55b4aac852105a513ce0078491146a068c5c6443182fa55b400785370bfe042caac878b05a70e941c641e9829a003c08f812300ce164c29b40c38e820de4144828b001e016435493db21d2197432d81e925ee0b4c24d84fb261a03f437584310186129425ac00f0f160e741c644a58e7a0d9a0f4d3db0cb61d041bc83a105120a2c007805903d20ccc37485330a6e12943b882d501fe0244a1844a5871a0e741cf809301fd0cce1458059061713b425242bf857e0cca0f4d3db0cb60de41458059061607a429082be83d34f6c32d86a90e8255b4007817d03d213b419786eb0eb217fc279891718aa38243e78c9e86174f6c32d86a90e8255b425a81e909da1bac3ac8c6d18d613cc48b41e982fa1d0400786010e7a1ba42998537021603fc1858039011e1284095854503d112d629083339da20ccc81c44a581a210048598ef9061e408a24dd21f0a750fee337867505ad0de639680c905120a2c02c956d0e82455489c925d2642126c1e9852106f23b5c1a282d505ae1aa437580e109f60fea24dc3f7068613b4ac78ed6888f42cc77c83251cfd10c616b8c2b27b50e861d0956d29660bda1fdc7c321ad0e8602c85210742032414583fa82cf180ca59839f035a31e420e408781c603a40a6813729660b9c92d816702ca021c224441d955a0e34aca891687f703bc06e800f0a6e3c24816830f2b1e435a1d0c0590516180c92681732556447c9e483fb0b02003c276839f065e2ab432d817f23090d867848e83061a40b2199c3251cd5021e043839c864705cc191410b8be2169c81240c98192042c36e419f889215aa064c10b00b203241d080c90216003c19d80c9033e042c0a685150be605cc0d3898d06474aac07480e30d7903260648509064603bc2818fc70a090c8e191819f0922042c06484472a06267a191c19f0922042c0648509029a0c8c199836122424b4c88480ed0b96176c0d389812136060a1b0c3330a1a042c4fc4333864612fc08580c90a12003c02c86ef22120cea191c10b033e003c19184910192142414480590dde279c285817313ea1d9c077841d05b64aac1fa8a4d131d0c8e248850d0a2e27944ce80ef2556069c4c4419f80b2003c064810b0337067c0cd8360833f146c4ed419b833e066ca818946833f2de4a81819a8217042c0cf8059056f003c5c6419f8216142400784910861042e28480590a2a040c070810b09222e02085c5150a12067c55240c981920adc02c849b066613b437385090516053425284b50aa217cc26c9561021627542488323030605cc223c51d13390c8e2f984b500824af40908593064638f4280410b8a8617cc25a814d2216161c855844705a203b42c9824106be1c5c38d8713071a060c085811f06ce4eda252c509094a55844a344a589222a84284859d01de4aac0d3938889370ccc02c82b70a12003c24d86fd0b3a27c224dc0590a120adc0078b8d096a126c07781732b9d126e248848b801e2aba199c5090a36003c02c848b17190ade06482b70665) (q (ReplayFast.packedGroup 6 0xd0c37880ed02b2034c0cd833b0ab6030c5eb81f51ff903b60a6958f0aae34a40bd856c80e7016403940e78c0618049ab8403191903260a6850903f6128c08140c3834e184204fc12305ce2534257406980a20a2c00780590f1601a42f8809f019202a41c6871119ad02a638c915480d30164007878b00a20a2414587271dae0e34034823f02fa35c48aa871b017255b426a906d1f2e3c6c8638ddf097e0834115409f801e1e2c2f880a9019205f4061838d00d208fc8aa871b18aa18a4ab6809f0cae133482180f12aea105c1f540c3801e1e2c2f880c902fa14fc0a6865b2b1e4b6c66b916b0aae195c14880eb18aa030c3ba84b7038215b40fd40c99dae2ab4ab7916a8153003c3c580a91dae3d9cac740a98be2169c3a7800f0f1602a439285c5071902a609285f10b4e1d3c29f800f0f160534ab6855b2a3e111496d8291122e12dc2b68904807b00c401e404589a212fc0288289051601640228727010e02a405c90c71f2e3c6c1158dde81731ae41728b1681533b146c98f6104563f82043c72703ee0e941ce80871d8a3ffc192830f1cbe3ea40ad810c810f1c9c04382eb0d71021e0fb8f1b1f3a084468c90e080c307dc393800f0c06317465081c5080a1ae2022c4d309a212fc028828b0a8e01142ba8c5d185209248dd820f03f207dc1c88be9283e30b2022c53f00b2134c2688051051601140fb83a50b5215748ba815b03f901162688059008a4f041d2404580b2133426984d1083e0a2c0308563071215747b392db0b5235049f0839f029a003c0b989050852011411c81e508590186090853f0a8e016426684d309a2107c25f8289051605340928917073e4b6c8dd85770af215ec030827f03ce3d7c3b986810466021c3f28eaf1ac63c647508be519a1018626884d3083e4b6c8dd857b0af2156c02c8125073e151c00785a3097e0144144828b029a1d643148ae50e36410c00b8239069643cc48291bf00c21f94043ccab1fc23e1c86280b91b8d01862cf8f18802f049411383670806090c00b405185120a2c0a6800f00b2018425f841f0b4602a407680c909a2134c26680510072056c704817d010e04ac2a38521073e0e9429e812d03ee092448b87590c5224148df911b01cd021e02c8521015203b4028815b00c2032426685a3083e0a2c02c808702ca18541cf4087821e01640b3849a80a3018406484d103c64f0407680a903c6057c028819300c2032426684d309a2168c144828b029a003c02c8087023e048c19185e107be08a42a8854305aa14e42558583122e1d54aca830a85ab048c08f94230b2653cc1734229829a003c47b853908da164c957408785160a2402880ed0a1a016400781e30f1602a40a684f302be021c1cb811f0246019c1bc41e381da01641cf819301da0a2c02c83a080a303b402c81e3074a0a2c0c981e300a2209c07680a902ae057c02c8061083e168c064816509da13440a6839d05aa154437585430e7208a216ac0590dce23dc42e888105a5092661487e5192108a62ff875082cb13340a68601168e1b9413f8543122d014607680a902be032403085a3083e053402c82cf0cf615440b285430bfe13dc028839c83c7064c06480ed015201842d1841f051605340078059113208e4167867b05a215442a181e302be055c3c5819d09ca1de42ff84f70b1a1c64388833283c703b402c839e807b029401e87b30f5e1f848ac8d570c2e09220c9c06100b2107c2d180a901da14840c980c905120b540f1850d22f9078e030841f0b46032402c80a901da14840c982d50512078c1cf83a504520b5c1fa849a83c70a2c02c806101da148420f85a30152064c06482d50512056c0af81e3072e13cc34a80870cea07f4169432f98da30a41878ca085ab19bc28f86ea83c703b402c839d04520184290841f0b4602a40c9815f05120b6416b80870801064e0a68601025a45f41ce839f024a057c0ab8727137e1c742bf837d2095032607680a900c2168c20f80c905120a2c0a68059032617cc0be81e30a420b5430082bb025a4d240b583910e4e43fc8d4839e85ab148425f80d31e12373c7c48feb192a565401880b906be0e4437590d483c7018425f80c905120a2c02c82d509da3c246e78f891fd6078c86742d5815201840c980ed083e053402c82ab025a0b5438e8727024a0e7a16ac2ab029a018420f85a3057617cc0c980a901920a2c5a387750bb213649a485592ab10aae02c8520832702a408780ed00c2168c20f8289029a01642f9817d1ae245548be8bb10c521c6c286835f02cb14843bc40ed8152018425f80c905320a24145805902ca064c155917301d90aae1558ed51f5e36947b881e320a50aae1558d591d763c0c20b821b0006136c17642ab86023e846cc8f69204e078e21288bc838313b40788f0920b645cc180902c8327018405485a301920a2c02c84cd032613b40e080ed071907062768c6f22e607020c9c061099a02a42d1841f05160164290817d029a04b427a917d071a180426087730ca10596054806102fa168c20f828b00b2059463791730a42064c26681c10c024b6c06141c1852210720c9c05902ca1484054917301920a2c8168f090602416a0b2c0610152107c25f80c905120a2c0a6800f00b203b40e08e59065e26fc38e855107f6059421383ed006202e482b830120510596007832f0c02) (ReplayFast.packedGroup 6 0xfc0958093095626e424e40938a8a14fc01f812b08e606dc049815b011e18c446f87f30fd608ec31e80a104fa323c5fe87e3193509f629f87c284ab09f412a852b0ba615f42e4857309be203430385c7007612ac4bd81bf003e21dc3c583ce84fb06dc2eb85d30b92137c00b82870b460cac01f85d70656150c29f85450afa15cc34e812b06fa43e212ac5d30b9213620d9c2e1096506c60d881b3036a3c7a128cfbf04fa3aea124cf79124e3efa05bd3b7236202da122c4b10487108400f40b78db602dc0d191048477444c17340758efe01d2115d1cb02ee09420e7c565039d08a60c091cb041b00e4120420184a202bc1da41fd8506329a0fdc6190c4e349c12841099f9204246c941f58c0e06020f1c0ab0d2507561e38af283a746740b241c783aa01620e2c2a50e6907061df801683370164a0a41998e364522081c1bb0205064e1c78284832317c40c8417b8c7201620bcc3db037905ae304801682cf095c02c4165a6e20a320acc241030d0516774846481e705340b980f30e9615aa09ec2930c0e4dc2099c05302dd04660e384648223372c13c8d88817f1a842e0872728ce15d42f8866325b64604ab895d9022204641b4838b050218ac1df8369017e0a02088c1110d7604642e086632ae2121a096cd9f0606352208cc0bb077d03b62bc95928177074c07680bb0b82497402640ed81da3354088c60b00161ada085cbf9189631ca076c66301da17cc8c086c881db1b8c05dc0bb0d2e54e205dc60b001a002c0e985c1036e0efc2a583bf0c16173c2ed80bb022600ec35081d30b82460424f8cd5044210841c9822f08364e8408580ed02663d5c08884e11eb90446137832d0992337419c8a228217042c086cddb04c635f2085c27b086d040e337859481db182c01d8ca70b8234fc012800b03a61a846c3842f1b1a1924a9c862f0e1e1c546bf81b50606041c6c0822f0442362c6b380ed009619ac14c82551ada1a8c122861a81e308b434640ed8f421a84653882b1b0d03960be81432966065c3f88115122d035e1c2836281a7034c380870721c5034e86986fb21a903268118e7f06064122062c1430221030e1aa95ac810f3bfc2408cce80d3155c393405188fa190c44b404588ee08ec1e2849114ed005e02c85210516021c00b84310be649bc02c828b00a2005c043806908624dd415f865b001e011466b92db0e4e0d8438887771ece33f428e811880d30a2c0438017057e31bc43d806900a2053402c80452b1e335c39383610be61c447b380c30bb605cc26c83fd03f6154c226834d0b1a11bc12040c3802e0a2c0438495057d021e00b806900a20a2c02c8d710556021c8f480c306862c7c1ff93590c521c6438d956d018a1dd2061c087088e030c912839f068e0662061c087024e0d240618182810f17740ba817312d6044c5d883490eee021a061c5cd0be21ddc1e98087810e111c20784768173505c6ab408b963e23ea043cec51cbe0c947ff4045808a01a201ecec51ffe0c3c7d44017810e0aac01e917d002e045c03480510516053402c815b02be022c0bc8105024e0ff477c9023061e42cc022c0452b1d022e028800f00b21c9c3e18fff2072271c4fe935d188e22744e54087807a45f400b817f022e01a41b4805100b2021c04580c30192069c248806906d20144245813d0182037c1d886d705ca003c1db83c516c602e420c40c9801e29540288a1f00d201641cd81f706d20a2c1db82e501920f1420c40c98bc6164440e8823221e21ac2a6937d23ba4c744078eb081872944248800f076e069c2458b5b166a04f41e582e50182037c20c83b101730dec40d408b971228d415b81a3151e04f406080df076e2d3458c8b8107aa14541bd87d4810f0164030c9df1326069c36e403d80b2148401e80170f8601a4043839700b20a2c028801700c21c9c01e8289001e3e5c7ff8f1b1bbe02940188905016a050c87987b30f5e0d2c3f091591e9a143c9f9408780b20a2c0288069002e0184393803d0f86021c7ff40739ae201ca030c72703ee01841d2815b02be07f47ce91750172316a043c9ab05ca26b201ec01702fe05f403480510516003c02c878b0e4e00f408f810f074a021c0829349046602440f4923d0b3a1bc41f580c3016e549487340878a8a0a2c02c800f0f161c9c197918300d2011424d9185247a04f406f8a30807b005c3938059001e1e2c0be80690516381408280ff008a021cab69155065e00f409183a503d2050c06f90f30a660d3c1a5808b092601ce6358c27061e327a01ec14d02560e5c06b82d2802f01a4144828b029a003c02c8125025204843c5839f074a01cc072801701a603b42228045007a0324082834300ee05ac9a440ed8c020484094817d001e55b4ac7810b0a664554064934881a7128c2054017829a01640928069073e01cc07283a5001e1e2c090812900a20a2c20180ed007a563cab69155029a0394090812902fe05f4007832f02164094064857901a6005c29984a301fd00f60fb8059001e1e2c03482890516053425f8445008a03240828f091fd6373c7c48227040200f2076c14d00b20494034839f00e60394007878b024204a40bf817d051615ec2c28347028a4094222804502d6032406940e58286090a039c06900b204941cf800f0f160484094805105160534039923d028643cc88f80e5069e))))) (q (q (q (ReplayFast.packedGroup 6 0x51c09e814502f601643188147030105ee0a381c7048a051c02c842302f618d407f417b828e016409e81cf1326058c342817a839f36840a881cf02a207f41358277195d07f613c81fc839f1b64654417b82f608f410389b682f701640a3817b0cb208940e7417b848a051c21182c100b208ac122814708460b0402c8201048a04f40bd8131048a051c211832b00b20b0430c817b09690cae31a805885231dc4378426b99e205447d94245828e04f414942379f86422437f9090827b051c0f980590302472c2f985d70ba2177411b813c84873d641358d8884131c0c3848fc283d744e40c3417180b205fc359414782e21484210805902fe07ac35080bf1c0600fc33e81470bea4b7402a41eb83d6015429041eb8a42016412285ad03d605c40bf84210412137c69481548413090c29041eb82e21484210805922e609142d6801f03d505c62908421003e015402c81710a42108402c824504120164344811306c202720b8c6a1068d01f603e81710e0a1bec852417182e2428a04bc097155d044e73a811324b906666b8819883e3557ca9c80090c5207c2131c491078a29d2044c08913bd08d638f952b0671067e89b825882d3139c82e4147891205a466a8263060a09ec0a341938096464c0ee41718dfe42a20aec5ad02e1050e8cc83f9028608d204fc09f069e005c0c98291071a195469495d925b61c9c9e08917037a04840948059029a1fc4058819f03d1027e1a7817f002e01640c9814d001e45f48b980a922aa35c438d823f013e54ac0de832b01ca0f9419e89052b861a6204fc34f22aa1c6c6b880a922e645f40bf817d032608fc2ef835f0fe202c403694d30ef501b60a6806d02ba027a1afc01703790d3e0c98ed72232064c55640c1801e03041cf41938a42064c02c842104860d3c0bc8155188208242d686551b4e4b6c48b434f84860d3c02c4193a232148402c842104860d7c0c985ad03d735c404e836122aa1c6c48b81eb063610ca1b0c32d1de60c742428e3486bf1484121805902f20d3e34286a1069b01541a3c5f309dd0cee2a489fc86731ac424886b8866709040c1432d864a1232195ca9703790c56013806a861700cc32484c910e509fe01380b484db09b413f827b062a3f2a104c2091e4909fe185891e84eb47bc8fe95208367101c96682e512460ba413f8b3f0366287c0c08341285506ce1728407259a0ba413f81a7167d043675181b3021a376c19682791bba36ec2f28aef017e34e46e186a11bbe0cac13a82a91b8e166431086592bd237546cf83051b5a03c41108cb1105635aa0d9c27b04ee098484a8f93017e43940d9803f2b7604ba0d9c27b04ee425435090c3017e43941308f930b32131431086592bd2437481a830520ce03c41108d2d03663d2a196c6fb1bb509d601f8274865713143188275ab761aaa104c2092af63bcc766827b060653c2104c27304ea36a41808208862b0c5418e83031f4d0c5672e83051ca9098e66a84891cc2098c72d84f886170c2c6ce83031b550c2e18e83111b290bee0078787057d0b8e24889de85c320643ba41eb88f607aa16bd0b120aa3f52069c0d31ff23ff437c8fea803303fc00c849101dd0b56110874882d746041b4816b05aa016421080bb05790b568c0816b049e1c9c007814d0f160e7c1d28129024252cc16a82bd037a092c1f293c312090b560a687a107be241215bc6ed15090aae00785bc84ff17b400785fd030e175c2ee828b0aca09fa146c3c12baa049a145c28d11c60512144c0050ff109fe00785ed030e05d426b876d0256003c13f4287836e06ec14a41998332177a140c223286109461288d8884ff48bc2f49129031605341d9801309960054ab582e30b4a45b41cc829309d630fc21483df2b2109f600783e284ab17eca1b89d6849f0494393423b8b5a0dd20dfc1bf06fe0e0c1b58ac4837f0db45678371158105c6127838a825f40d41888e8a82173dbc72983111f2d006600c89e081df00644d440e987a22a341eb8b4a81c7398c0ba83b4818348f4482406190c2090200cc3b700c200640b8884b13a1006603089d1134e030400c8a1d1325006600c83be818328744c9805923a6229443583b7109616e41ec80610dba05343ad8137244a4aac1ff829901de03a407182e729ce03044fb93d513d1030606086dd025e14444f540618216277c36e806113fa16440c4c3bd140901860858189178601820d1c1a71325062608585fb134e1b7424889dd0b3633340d188a1130e2154a9586412405042e36e91b1134e281418a81a313fa57ac4c94035806a042c350801717e20164007878b193232743828c5a821700d429f8ef50bae472a049c29f125a012480087f6806b024c0c4803b006a182c40680f102160a241438beb063a2ff201ac09308e6150c2a281bf105e005c142803505f608ec13f827d0c92132443a40b38166008a0dfc093037d06262b9857d09561964253809304aa175c2c085c903120a042cc862d0c7625ec88b80550516042c4b781ac851701545b08521079d0a260858c0d063a326a143c6bb04f6042c604831d18b10a062e485d7012606242b9857d0956196423985430a7e151400b828505f61cac01a823b04fa192413f80a509e109fe5f58bfd06222fda13ecc0d19360c44631423b991e302c1888c60812706dc2ea85d30a7e15142be85c90ae6) (ReplayFast.packedGroup 6 0xbb43fd82b11c5a03f44ef40c18536098400b80a5028e437435190ae816f098400b82231232051c7a487051e9501ee00581471f723ddc1308017037a419c48c806c80e7051c6a4831d1b590156116892e807b0c747dc401b8016051c0868ff901f6364a005c03d0922006c0058059028e003c039807b03aa2abc53f81a705de2844811823523aa57f402a407b80e600f400d8147001e489405b807b16c647541e18ec8816f00f40d3803d00e6006c912800b00b2051c514836b07860e7c824407380e600f4248801b001e2abc0608aab0b22033c05b8ab5077a2aca067c491028e29d4131902e816f1cf400d81470eee1d542e69577016e0b142e284a4818302dc007803d09222abc0a689a7034e117c50840b78016016409d81e8807b006c0058059007a2d349e98088813f028c05c407380364f4a01ec00b00b2003c5c6803d06de0524198800b050a005c02c8147073e027c103406d8e0a418201ec3310016016401e8a350036002c1428059029a051c9128b890be20494a95855f278207bc0e7866109e900f6198801b00160a1402c81470a8e00f491287270d7242cc02a80e923aa311c08b82be807b002c02c8a3480370304005828500b2051c39380730036033c0be817f007a08fc1c680b701ca0d5c12582c707ee01b400c403d80160a1402c80c10e4e006c067814700e60d2c1a186c7065e00f4072809d03d23c6c1cb81f905a5033e0a38ed706860afa00dc0c10e4e002c02c8285028e0a1c06782bf05ea2c7c17e801b0c4218bc38d8719161e096417082c704d60b72067c00b00b20a14143839d276e051c039817d02fe45f419780cf2bba02ac0f640cf82ae048c08f817f022e0da40058059029a003c12582c7019e1b0c17390ef05c627f4a0889a504ea268a060c00b050a01640a380c10592034430a80ed024a0e7c0d6809f04f103b600580590be20a140a386710eea1d5417b8c2f073e2ab2068c00b00b203040b482c70be20a1404f80cf003208cc1d2877b0d95033e0a6832307ea2ed2060c5f10a7e002c14280590fe2033c06083ff080605cc0728c55016e0342060c5f10a7e15bc060800b002e051c073c24521be437437d8ff2819f180c30084028183002c02c814701ce002c142809f0fe214fc02c80cf046609ec1a180c1080605cc0728c5501a3563417d40c180160a1404f8059046609ec1cb85f10a7e051c2b784fd015603fc06040cf874a0084a9540b9806202e2057c0af033d02de3f8819903da177c3aa9254813b1ae424886da80ab051c20080d1216500863938b1b074a56fc1ce93c10276123c876400b877e01540f98b05028e17cc5e68633013a106c1f7818302d602dc005874b072a00843e180ef28ba42ca005c0b700aa2c140f985f30c66002cad981470a7e0acc34b823a816f0154319809d160a07cc2f98183179a05ac20d8147029a13d4344865d016e194c31e83ef001656cc05580a1097e00f406780ed1e1e3be46b18f011bf2063c9cc868727ed03b60a3827329f5033e6cf82731da102de20d8147072a55dc3a5863901da4cc204ec01f00ab02dc04e841b019e0fa431b815504da1a840b88054819f16fc3278154816f16b439391810a7e17c424f825704a6006c88380b703fa31543aa80cf00a902de05f8c4102d60bca04ec09d02fe02dc14a8054816f051c15e409d828e10ac04e86a10bce0d1caad804c813b0bcc9908147013a0f74196831108f63b3431b815d072a17c405b42958b5a1b02143c147071a45f476b427d9382277a0f7c14703dd09ee2f88147073e04942d48a270abe07ba13cc017028e081e7dc90610e0a419a0b4c14d028e0a1416482c70496081c090812907ca04942b5840102d24bfc13c4169829a003c1d281691209081e00b82c9058e0a142f8826b080209ec1a18147040e0914818830d1e1d09ee0a392ff04fa157c13cc0d72ae909ae0a392ab07ea2ed413e95fd1dad09163488ff90dee1c147fe422b8e0a40c210fc03f1371081e7458e8d0dee3a1a100cfbf112a3f120f5c00f028a170c0f541fd84ae56542d68d2683d702c4007876d0bda1594071c1810ae2061a058c0b100b2003c07185b70301038e03a938b0e4e01d400791cd001e016407181f30d2e17ac0f540e3801e153a058c0750162135c01f80e2816307f405881f30c4217ac00781ea83fb02c432d8075001e4732058c07503fa4e2c2f6800f1b1e1c9c058866683fb4e2c2f6860f001e4d8422782aa816301d49c5860f001e17f434d804d084602c414a4109821a04220fdc2c5066d07be1fe812726e9073e0a3850a838f376c0bdc7051ba9059e3828f8e827b430c38290c0825f051c09740c9828e0322067c5d911aa4c843098728819b01d43c240b18c3e059c05780b100b207ec2ef83f1298101d603a8147027a087c0a240cb819a0014067407582f6051c09e8075045a051203ac1f702f609140a3813d00b2108c0e385ef0446073c14c82c70592081c03a807701220a1c09881fd03de08046c68e0b1e5a3fd4051804f281a1fb43df80cb09c608a42994207828e108c12281cf05920fa40bd81c7044601642f7813d1b4207f40f7818122fa081c100c6f704023f12103cfa513a20cd47964201850630120fec1fd04f609e43828db483fb07f413b823683fb375c37f8dd0839f0164122864f038f051c09e814482f7)) (q (ReplayFast.packedGroup 6 0x5c00581471ca639ac07282250cea0eb416680c88117086400b80a90016051c07883031ca6022c6f240f18016051c7b78e1501171a8c045849122cd03b6006806d012603b432c811281db005c028800b028e3a3c7cb8d2f1ffe377c872814f014a034410c87b30f5e1e9c8ac8b290d9a03dc7188f4d1c1a439a049c017028e024c7ff90e10e0a4392049d571002e024c0548705018502760288147013a3302061c1471cbe0c0c7d440a9828e12e2049c14701263a1a036c00d00a2002c0a3906d1a163ddc1df801720ce36b405280a91f7203443d791590d9a24b407b8f3f00da386a054c147002e419c76f864b155a002c7bb8dad014a0144089865502a602e2006c3bf0019029e0a380451cbe09840394047807e0302022c00b028e3ddc18e831b060a394c757867d1edd003600680510016051c0228ce31eee35f418e831b060a394c7578f6f021e3a4c67d8f6102a2105c05480470f521f6c0d4818d014d02a6054917d0016051c1aa835903be3e0c87980f0808b003400b8051028e01146858cb11a5a0c7418d8305014a1a8c6608cd119fe3a4c0fb8cf5082e42bc14c829d0536346c0618cda81cb397c74580e91c8d01160068045002e051c07280fb014a009c05a87b30f5e1e9c8ac80ed008f35c403d8147063a1f440a883151652011c0258dff185a391c01f817f021e09a467d917a81f703940a38dad00e6364c6b587d122fa105c025829b0662234a072c14701ca36b41828d9e81cb005c0a380a5004e02d43d987af0f4e456407280ed9f723cfc366906681cb051c3e8830502a23cdc0258314808b005c006814701da03ec35180e51b5a01cc6c9841704320c140bf91671b3e171469c917d1d2602a438d8be303be1ddc9e980451b8503ee006814720ce0c741828e8b206a45f40878e9301520d5467d81df27a642b4078c777008903b6006871f028e39c41c6917d06aa03c2072c027014a01ec07286a5285d039635180a5001a002c0a681470532039462e8c5b1f720c7418280ed1cbe3ea459680430d7e043c8aa80a9018607940f38cfb004618bc15a89170eee12ec37a40e585320034150829f01ca56b406180f1a7a6029a072c14701ca386c1828e1481cb051c07290371c1a08aa072c147060a01b68358e0d00d90346052827e818b364c7fc8fd5014a0abca1740b78096075c0ee829b1fe5003603d800d1c06006c03d800d043e380c0a380b70d7e0884062811700a2002c0a380d11ec233d47f98f31014a009c05a87b30f2e077419882ef16590346028814701a234ac3828d2c81a307dc0058147004e033c7c990dd1e960294025866b053648d2067c0270016051c3828f8f01a23d2205bc07b001a087c7018147019e02dc09e8fe0819f003403d8e03043e051c062c1c71b2502de006807b1c06087c06780a500a2051c05b8cf51ff216847f940b7801a01ec701821f019e029401980b50f5e45643d987a7105a00fc38f8051028e039407b8d2d21ba438c240893d043a00042a380f1029204ac0f4893f1cf9003603d871f00a2002c0a383bf002e029c0b9925f256e3bd405b80c508a243cc0cb8bb1068642f40068327137207dc0788f9319c635f47c380f58eae3e3a078c0170e3e01440a380ef038e005c0288147014a00cc05a87b30f4e039469690dd1e96120446b40ef9a3e3d1c6e390c301d3009c068c6cd014a1a9205bc07b077e029c92f92b71dea05cc00b871f0016051c085812f0d56096c35180a5016e26e41178009004a0e7405a8eed0f5e1ee4a0d91590f361b343238f46816f005c09781470e3e1aac00580e90215029e11a81e8813b01440a38d0b060633fa049c14720c20c0c818408b814e024a026c1f311560132030c0510016051c671826f1a590146028814700c200ec48c8d930182005c0e3406180a201840a38dad1ac60c6c18c83011bbe35248b98d9e80c303bc0288147016e034403080550f421afc3108ddf0d560e940b0808b0ac20272030c05101de051c6a48d63064a377c06880b700c101ee005814700f50346005814701a103be005814702b602dc1d280d180b203c412e40b78016051c116807b84ba0d7a028c00b00a201ec1af4061829a0e9439381610a7e55442f8887124ba0bcc388806080f70144005814704b9014602880d1014a00ec05b87eb0c3a1afcaaf80c1002e24640a380e701d23fe486e90c30e1200cc86980b501fa1ecc3db8e2d0f2e200414f85411e960a0456d82cf215a103c1d682ed206a086c1a2807a81d3029400b81470d4603a407640e589920392076c14701dd014606880a5007602dc3f5863d0d7e557c06080171232051c0768ff921ba4394861803300a202d486987b30f5e20b407a84730882151c3e140f5aa7611847a58e2d040a0ac2076c0d1014a02dc35f803b0182051c35180ed01df0c2c7f040ed81a2051c48c803b0182005c05b86bf2abe03a607284c90279039600b814700061ee43cd813d028e1a8c382864721c1034601d80c1002e2464067c00b028e033a05bc03b0182005c48c800b028e02dc067cf8f1f261c147b040b7807602dc060c80d003502de1118147016e3cc448c8ff30cd602940fb800f002e3fe4073863f01ea1c0c7088feb01fa13ec9868539097e11cc24c84711fc102de116807b03ee24640a3826100b2005c05b829b082e0304382870921a6) (q (ReplayFast.packedGroup 6 0xa4c0008fc3003e01140138db7009a3d04336802f0076387cad480a30fd21ec4001403b800200ec116955f21260094230958b094212640ad907b1cee158419d404d80020114368802511e608da017c001004e36dc01787e90f62013470f80a300050136000804500761b440128053046e08c4a1d402f80023f0c153866d207a007c01281d9281a41c470f82c70826270a013c001008a3f0c2f786ff2111000e0008045016a000c01984bf27e241ea00fc0011f86011400f8d15004e40f410d802e804f0004022801f1a2a015400080450da2196411b401f8002007c70f8fc31b6e0a4c15681f7008a012410c821d0406009c81e90891e82196433a844b032a07340008e7720e207dc274801f1c3e36dc0518045036e1b440128059009a09340e18051068a0c9a028c00120e200944639015036a041c3c887bd018e063412a877d0e390136000924b033a0a3412a401f800207dc0268d151f86007c149404d808a000401281f70076562c02980990b5e31fc6408fc3052605bc09a804d1e820814017404d858619fa012c001004a0512023c4730d3500be48c9088804b00047e1802521221c0411b9081008e34640174047846200ba012c001008a00947a082930cf60b148818adb159101160008144804b00040a2802501fe24640008293000242240008fc3004a387c2a087ed0f7e0a940278db70146071406384e3031e41c416486f10ee24252017c0ff004b00047e1802f01fa34541498025008a0cfc29a84790bca13ec8818669211241c47a0821d081e012c1518930808b000401780fd1a2a36dc01381451f86424411b86590bee3d0401f8151029640f40ca8e76807f080c02582a70fcd00be017803d80320092017c001210208248448fc30e024244939808502890096000909480430004132401f8002080c10e8f411cd2422200dc00127720004128827104ee356200cc0750f15005e000903a801f00044d8400d80020612005c0010ac9001e0c0800180f6000402c800706d202ec00740078002016435080070b820d3400f8000800f001c00080590016051c00d8607001a022c7cb400d800e000402c8147008a029c130803c800f01ec003800100b20034007c01b018201342e3400d800e051c6ef807b000201640238072800f01ec00080bf00b100060058147001a001c0e080011bbe046c0038147000200346ef800b1afa01446588d291b8e00b403d80170e9200140fb8d93001e36b40a8841700d61eac123899a802f00040038147001a377c12781c11bb6002c6be86a317fe30040288cb102fe05f403d874903ee364c0078dad0722054420b89930c9a42bc07f81051bba0a6427d9100801f051c00380010382087c0e3400180f600040e08007001a01440058147001e338c6978061014a1a8c694830b1a3d003e000800f000e00340a381d10e9243843828ffe801f07dc1df8001000e00340058147002e34a40078f611fc2029400c400f877e001c006800103ee005c69480270016051c007804b01d23e1c26482df0902000c7c787b3043e1e9ca058f76801f0efc003800d000207dc00b8d290016051c00780a51e463e1c11282df0902024a007c3bf000e003400081f7002e34a40e080510016051c0078f2301de0066351830a801f009c1df80b5000e003400081f7002e34a40a382d5044a003cacc806f20a1003e3da87db000e093c0078151082e264c0d48475031a16ca00bc00b028e3e5c7ff80a9014a034483687b30f5e054420b87a722b22ca432686cd1c621c148738f4d1c1a4382000c1c100a2051c6968ff9000e0034005814700f600fc70180c11f26439469480d10e92430c3d987af03ee1e5c3d39159002e3d2c16a822520ce43740a884810001005e025829b0041001e028800b028e0efc00b8019013a001c6968f931ff23d2c068829b0406012c3d987af0f2e4564010cad503b5001e04e8019001a01b41df807b0152002c0a380b70d7e00bc0038c2d1e463d1c01080a50b423d22003c3bf002e01ec00c809d001a01b405b86bf005e02a4aaf80252a721c54003800b028e03a40618c450041001e00581b1028e3d8472f80f91fc23cc47d480a5229a10bc0258107000d030e005814701d2059a017c01700a2002c0a38ce3198233d466d8381053600bc08e40b7845e01440a380b719ea1c1469540b7815208bc0fb800b028e009c0618f611e62029405a814700163d8400b87b30f5e1e5c8ac80b7018a0bbc5378fa8818708bc067409d877e01ec00b806d028e364c04e822f038d02761df807b028e364c00b8ddb1802003403680a9004205ea00cc06d00f6002c0a38221073a0d141a580191afa370c1d68d9e803301b403d8221073a00341df80a903e20a641a58351028e30442cb955f004a1afc028809d01860b440ce8018813b005c028800b028e338c04e8d2c8187003403683bf00f602a411081f105321afc00b800b028e030c6228f931ec23e1c01080f4818702940618ff921c6458406840c3814a50bc3fb87b701a102a600b80510016051c7cb8d2f1bbe3ffc87280a501a21ebc8ac892d0d9a03dc7188f4d087e439a04ec3810239024e00581471f1e02946ea406d877e01b2045c2611ffd01b603d801700da00340058147012603b409680a90186027404580c906063dbc05280d10f5e456436680f71e6e383481b40c9813a) (ReplayFast.packedGroup 6 0xea026c04d0b15003e0368097013100260b38067000e002401c800f0032005c049811f024a04cc07980888127019c00b800f029a035c00f807f026a004a03fc727035241b203cc0450cb6014a034c1891489019e004814903090026071814d000e002408f812302ce02ac03380ad003d019e071800702ce019c09581ab2c1100260c28008802701fc0ae40098012038c003801302cd019e04a81e30089004e31a810680130024071801300ba06fc48180d68027038c0b380ab0012053400382e701ad002600480fb01c6053400380f700ce004c17380ab0219019e00f81050a12003c0038117001606a43938d091f6e3b74107819f032244440c54013829a03dc07d8007048203d40d48727021e024c80483a7208d002600f80e3000e002400a8a6500ce0364009810d015e03d2009c01f01c6036402e8013001203ec0a6800729b612bc03481a91e7a3edc03c9047054605f2033c01f01c601741ae80fb002a0024007814d000e019c09381650022402c03481a9037e411a0b2c35d02ca34047d68f390406074c0da4161838242c207fc14d07be0582071c0ff003d030606084151d89003e071800f003e084c029400f81c60114003862122aa196c0e7800e8347380400f400f830a003a071c00700161d243f5800b039e17b4332949501c5067633581ff0e5d066615d80cc83130d940ce41878c0a069c0e640978902034203fc097034201fc52a41598952056400e407f834a025a031ca0b034a061a029c0452b3a00ea015c07f0039007e0158993039e28040cc94e3178627f42c8801f0312281a015c199034e00aa00fc199003e2812028c467003900ae50081cf03ae264a00fc05303b228040d1801f00a200ac2cd89fd13a20ddc4e4405383b248f4a71405180c618140d381a500a2264c1c194b30d62076a028c60500c603340d3899313a60ee402881bd27961f0c393805280c7538403181a283b7268c4d4859b112107660e789930332075e147898a83ab16ac00e4075839601d418382f0805700ac13e41d38056110a044c02b011106fe01581be83a300ac14641cf80561db20e6c02b056d035e01580d6838f00ac23b41c38056118a0a0c02b028106b601581ac838300ac2fc41bd805624720dac02b06b506ce0158788824f00ac093416d805605b20d8c02b157d06a601586b8833f00ac566419d80562de20ccc02b13bd065e0158b90832b00ac5be419180562b2a0c5c02b159d061e0158a2c830b00ac1d2418380562e4a0bfc02b080505f60158aba82f700ac546417180562a3a0b5c02b07f904de015839e806b14fc01a915c811f023c00e411189520072014c02b0f160096088802510ee00a201fc027127200ea00ec9eb003a2a640a6817b007e0a3c0b8403f807e290200ec17b034a04dc5d2801d02f606340d08ba502fe262209bc02b026e05ec0b58183174905ae09b89ed026e254c0bd817d1536001c1a0816a83071db452181a1051e2a6a0c0c02b0f0e00b20bfc21306e504de0bf802b026e1db40bd8a4103422a620bfc28f026f04dc0bd417d834a05ee0158b74826f27ac5d281a502f62a645748021026e55145cf8b230ad22e6a0bdcba5034e29020b8c1a7174905ae0d38a4282d300ac3c5802c82cf0434005803a82cb00ac7d8403f8682001a01ec03f007a000a0b1c5cd0bba029a0b0c02b1209057601594568003000410041598002215a04dc0010135055e00081b281c7000407141558002062a0a9c001051505460008248829f00040ac414b800208a208cc001023105260008e36828f00040fa40818002020204ac001012900460008010828b00041c3413b800212f209ac001061104be00085ba825b00041f3412b80021a9a08ec001052d046e000845682270004461411180020fca086c00103a5042e0008d4c8213000423441078002188a07dc0011f7503de00083b281eb00048b640f1800235a2077c0011d2903b6000908481d300046d740e5800236c2068c0011f79033e0008e1c8193000484140c78002422a062c0011b71030e0008e208183000477740bf80023baa05ec0011aa902ee0008ee2816f000477040b180024042054c0011ce5029e0008186813b000483f409980023f02049c001207d022e0008fbe810b00046d9407b80023b9203ac0011a2101ce0008dfc80df00046c1406d800233a2035c0011bd501860008d3480b300047034055800236ea029c001213101460009074809b0004026402b800201641dd80750055013605e8632807f000401f86d31b6500fe1418110807b3f9413b8dca807700040b2402f8002472a016c001005500a60008d72804b0004084401f800254ca001c001003e000c84890950ee201d43c1401f800200f48388025003e02c44ef401f8002103c7e140038002000c00f9080804f0004149401f8e023f0a001c001004e000c68a8fc30a12007c02280250076013401789ad1366103c0d281a720e226544c992ab032242f44fe8f410b22178ca16803f10ca00a40168798805f00042848003004e00ec017804d80023454012903d082605444ed899302c6536c08b89fd2222277201dc001000634540138025007640f40a8876d132500ee013801f004a00ec4d6876d13260684147899480770004017c0450da208bc11b4027800201d484a400380020114368800300b217bc11b40038002)))) (q (q (ReplayFast.packedGroup 6 0x23403b8083007e09040b1812f076a3154031843b268d00ae0488008801f0604026800f002a36240158ca701fa34cc00e8d87006e00240d787dd22de010c1138d67009e067492c829905720cc46c2803f02d5010e03783131b0100ae026800f002a362400e8d870902085c09287f9009601246b380591a65003e35786830086003c06c8068801f010c3228877009a1a0c00e800f00da0284015406d8c8a1a0c1a980b9104e488418f8307064232e46728cf3021e10d2015c04d00860074051808b00da00aa045c8770d5e1a0c10b8827196a0b0c12c406d81460014341804d10ee1914021801d001e01b42408079064233ca036c04d10ee04943fc8cb500bf002411c8059807e278a007c11b00da003c06882890171010e43b80790c8a21dc0268043014602e40fb868b042a023c0c2814480870054021805901fa022a021c01500860c84707404381fa0c847f440158e12017c00a86af10ee036475c802b81a20c841838fdf23d23e7a00ac70900be1c0c7ed801500be1c24381850902723f6c2f280450cca010c2da81010056024202fc50908fa017a06cc65d015900ae015826681a700ac0a34079805601e2031c02b00c5014e0158052819300ac22e40c780561a7a059c02b21d102be01593da815b00ac36240ab8056065204cc02b149102560158aa08127007c0468012810305340048007076a007c079820c80bf05e4004405d81b60f9201ec02b176d006e01580df00362d8401e404182763b52017c231008900ae015802f02ee0204096402b8012053405580410012025401c8093005608e2020c05f003a04242d1841f005e05dc2e885d702c6001c2f9803f012a0594acb815300120534005824100ee038c02e8041047a057c00940958132002411880950072024a04cc05f008a194c0b2812b02d200649cd8099007e0ee403e8183299a065a055c077029502560568659007e017c0b28151025600240b1822f00324e6c04a919f002e19bc05540ad8be600a401785d70ba217740a940ab819a05fc0b0407d877205c2033d0bf1fba1c2485c406588de036c280405f829a002400f80f30295016e0d18020806b0c4c1908e188057068c01d401d803a049409a8011007e00ac0be803a8057007409b81350022008611c8008803b004408e80450cba099c0aa8146802b00440224001819200043848701018d004633280430042099c0088137278a007a008c06700be00845b081b70086199422d8ef5002a099c00886bf006a55b4267807d003a016c08b802b00ca0be401f816b0155016e12080b2803b01f4ab680f7023e045c015805b003a029c2e285d102e62ccc0b680ab8032042a03ec01500fa112405680fe80fb4f6c16c82db03c2077c120819b2309019e0108ef50cca010c133806680bf1994021802104ce3bd403386bf004e03d40db80430cca116c0108ef5002a099c08f8035022605bc06c80db022e016c02e805f024604dc00c8c5301a5017e01380ab007e08f402f80a700fa180405788930949044e07a80e280bf033402f4015802a048419940f580423bd4332804304ce1afc0db80ad805603da010c021000d017e37880e6808301748bf816d0332017c085402181260054332804308b6004435f8035248a155407a802102c604bc2e8814109a2010403b8039004e038c089917f015a05b400c82d68283024c35f80f380ee007a008c0430cca06dc0088ef5028203ca0c4c7750eee2d1c0b54187919e04020c0c1f70011049e0198cde8217049c08540c98002027437f80c8824f0eac1d483a71edd01f60b581270de601f20bec9e301c503ce047812b003d017e6b8801500be016c17a80f3243505e6048801e82b7043c0ad80f4821b17b408641678b96537a082c32909fd019e03386ce807303640714023807201dc011404182ca1b3c30684dd09b2075420f8041028101460288500803f041400f412b8256007a092c125003d0246048801e811f023c00f41658a5e007a0a8c523003d053e294801e81fb03f400f40838106007a070c0e1003d01de03b801e81b3036400f40db81b6007a06ac0d5003d00fe01f801e828706e40a141498416064a001c2ff000502560e18094828f11cc229414188e6116200ec4ad003904de24b801c826b126400e412b8a5a0072092c52700390246048801c82471a3c00e411f8b4e007208bc46b00390046008801e821b0074894801e80cf019c00e408d811a007a080c101003d041e7818321219903ce1a4928281bf0544121827704be35da034c4a9003a037c079806919d903ce23e848319d5037e254801d1fc633bc23f8fd881bb437469684812185035e126803a815b074404a407f9ab634c42a08d4a807f02b40db8007007e0d0491e8137015a001c0b980a70be206dc1a0803f247a0ed400c81ad002e01fa056c0ad007e2b64010812b0b1618940bc40ad81e604bc88f8589015a140201fc12f0042035ca5980dd251606c42c48107007e141a06bc173076a050405385f101be035c39386f1019a06a40e090e6807f0b24370803e815b02b4071410781ba03ce0b983b50042529c00440d782e60ed41dc8180815b05cc05385f1000e00e407e80f28133058c8cf40978ce619bc2824095838e0f241f04093836e17cc005814e80d33f5c2408fe280cf14c400f406380d2061c0314029805207ac026c04d028e) (q (ReplayFast.packedGroup 5 0x40a007c03f029a0024046808300ee09041da815c800b01340108645001e0844002809f0dfe005401a802b018a021402a801d01ca06bc3ee87df22de1eec3fe854101e200c488180e909c60aa406583c705d900d643b807880570084189804d004219140078211000a027c00a80351b9a0074015403586420082015c04d004219140078211000a027c18f83071a8e36ac6ce8dc5021e06bc5d887df1b821ff4015403185920162015c40905520bb2002c00f00421bfc43b802b006e03f400280c300f20c847174005806e00ac0108035005600dc07e800f00420844322804d00c200c405c80a1000a1bcc14c82c5033a01ca01ac87700f20024041807701fa06ec18f8307064200d46f18e130482056a01bc0e30d06002443b82390346207a015c6af0d0600ac021802110ee0054341803702b201e403a832112e500de35780d88057008443b80150012020c0158133004221dc00a803700f203b419280a9021e0c3c058403790ee0c7c183832100f240ac0878e808057033c03c83211c4d0086010802b0d5e008406c800f0dfe013443b8015006e3c146ac8efb00823a6c024804f1be1012600a8877006e003c010868b1e121bfc78280411d361abc06c8efb009a3564019807b0596105402482a31de204fc056404190ee01e402b81fb044e010201bc6af0042036400786ff009a21dc07e8009006e3bfc05f8df51abe01e40938f170f661e5c2a08e9f044e0c5c76d4037804203f434586af01b2003c43b804d006e012c05d8e991bde1054152890d0a81012e345803700960084004808301fa1a1c00781bb00be0f04207818f075e05ea02fc04b001e21dc02f8415018202dc05e80ef05920a4427181c480bf012c01080fd001e013443b868300be352c576807e80bf012c0078877009a049c3d987b70f2e20042a082ed1d423a5c14c805980b20a42025c877009a008407e800f1bf201ac6988de7082a00cc02482a3009637b402cc14f0365012617687ff0ffa1e5c3d88c37280500de0108009010601dc04680fd0d0e440c47e82c5029e050c9994021801e1bfc02688770d0600dc024801d010e038c97b8020809300dc43b86af002a072c24080d91df500de3578683006e010e06c8110806f003c02688770d0600740928043006e440c6698049196633246518cc3009f00cc5b78cde80931a0c1e680491bf234c46f3804b096637ba025c29905460a446f640499bf61e8c3d2916f0f62337c03f40378dfe3bfc6678df51abe00cc10e84c6801f013443b80150d06003c75d801d1d7200dc6628481024a038c021c87700bd00de026800f10ee005475d801d1d7230640dd802b0012) (ReplayFast.packedGroup 4 0x3f9200dc0210a32006c01b800d829a003409081291eca035402e400d8be200ac0a685ff2642059c006806509fe140c120857701c24d140a940378046008402082e50102004c01f8031273600dc23680e109fe29cc5388b9902cd010601080810a32004c0a68feb019a4e6c314846d025e0412009c6530cb20112003c0d501b6001c1738012807b04bc0284037812e4e6a01ac02100461464022803b0d5e00140268053016618f40198f031fc6372404f815701c23892019c02100461464175868b1fc500c60c680090102024a015c57d183d00960d08023807e0222010c0ab007e025401081a1007a073c04c4021834a025200ec3b5000e00240bb81750045005e00c807d0059005602d803a8023041c04e400f80ce1bfc85a4003804a009c022801101f2130c001813d21861bec86285350872038a001c025008a004426180f9004e05340018ddb0e0a1bec6ea8ddd0cb219bc007939b0249003e33786b511a20b243bc40038012132401280450022026c07c8027001e0e0400a822f20ce10440014015808a0054007c00f045a005a00ac4c921ba039c0128045039200cc00884c301f2009c0a6803f0702037409291031e9611540a48299054a0cc462986f101d638b433b81150311000e32c822f044a419c0018f4b062e300c87290e30e2a))) (q (ReplayFast.packedGroup 3 0x295a006c00d156500460a6801c801f0434002c019000a00b2006c021108a008a003c071004100161dc80228007069401140018002043401f803111da001c01e8001803e0084018803f010200040018045002604c4019802314ce06cc11680fa800300840098031007e1464015801b00220034069800f000201e40024001804200cc28c802b10ee00047f38d891fae3d6421e843b014a298c05a82230f5e1034794400180461054000400f8046008428c8031020201a407082e51512003a008c01b015d001601080130a3200ec00280108037197c01a40138026006c057801b008e009c01781868057008c02682e90192) (q (ReplayFast.packedGroup 1 0x29c0a68009002200e4120800b0232035c0598014800300fc00080c70006005c000c007001a2a940a78000801b001c006800e800f073c3028007004a) (ReplayFast.packedGroup 0 0xa400281cf000200fc0018a1f004a29d2001c0050bda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34646 : (runProg 6 (evenMask 217) (s34646,get4 s34646 0) p34646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,Z7688,(R u1 Z3 1)⟩,⟨Z994,(R (R (R Z4896 u8 8) u62 62) u126 126),Z994,Z994⟩,⟨(R Z1621 u93 93),(R (R Z6100 u64 64) u70 70),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7095 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z178,Z3830,Z7783,Z178⟩,⟨Z1114,Z5257,Z1114,Z1114⟩,⟨Z1853,Z6588,Z1853,Z1853⟩,⟨Z2626,Z7281,Z2626,Z2626⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4286,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1309 26),(R (R Z5508 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2044,Z6840,Z2044,Z2044⟩,⟨(R u56 Z2850 56),(R Z7473 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4734 u8 8),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1425 26),(R (R Z5772 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2234 107),(R (R Z6972 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7610,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z7710,(R u65 Z32 65)⟩,⟨Z1017,Z4992,Z1017,Z1017⟩,⟨Z1664,Z6334,Z1664,Z1664⟩,⟨(R u113 Z2508 113),Z7142,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3883,Z7806,Z194⟩,⟨Z1152,(R (R Z5290 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1881,(R Z6712 u64 64),Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R Z7410 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4412 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1325 26),(R Z5556 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2077,Z6869,Z2077,Z2077⟩,⟨(R u26 Z2962 26),Z7497,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4777 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5804 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z6992 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z7637 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R Z7740 u64 64),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5027 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1755,Z6438,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,(R (R Z4038 u8 8) u124 124),(R Z7826 u64 64),Z300⟩,⟨Z1185,Z5353,Z1185,Z1185⟩,⟨Z1950,(R Z6763 u64 64),Z1950,Z1950⟩,⟨Z2770,(R Z7431 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z556 107),(R Z4580 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,Z5580,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6906 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3047 u124 124),Z7535,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4814 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1572,Z5842,Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z7014 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3403,(R Z7655 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7762 u64 64),(R u65 Z128 65)⟩,⟨Z1098,Z5199,Z1098,Z1098⟩,⟨(R u43 Z1792 43),Z6506,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),Z7238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z336,Z4216,(R Z7848 u64 64),Z336⟩,⟨(R u56 Z1205 56),(R (R Z5410 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1995 u70 70),Z6814,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2829,Z7453,Z2829,Z2829⟩⟩,⟨⟨Z611,(R (R Z4668 u62 62) u126 126),Z611,Z611⟩,⟨Z1409,(R Z5699 u124 124),Z1409,Z1409⟩,⟨Z2205,(R Z6944 u70 70),Z2205,Z2205⟩,⟨(R Z3235 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z968,(R Z4867 u8 8),Z968,Z968⟩,⟨Z1589,Z5978,Z1589,Z1589⟩,⟨Z2329,(R Z7041 u88 88),Z2329,Z2329⟩,⟨Z3491,(R (R Z7672 u64 64) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7695,(R u65 Z19 65)⟩,⟨Z998,Z4928,Z998,Z998⟩,⟨Z1627,(R Z6186 u88 88),Z1627,Z1627⟩,⟨Z2478,(R Z7110 u88 88),Z2478,Z2478⟩⟩,⟨⟨Z182,Z3859,Z7787,Z182⟩,⟨Z1130,Z5271,Z1130,Z1130⟩,⟨Z1862,(R Z6600 u64 64),Z1862,Z1862⟩,⟨(R u56 Z2646 56),Z7288,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z429,(R Z4304 u124 124),Z429,Z429⟩,⟨(R u26 Z1313 26),Z5527,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2049,Z6846,Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R Z7478 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4742 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1429 26),(R (R Z5777 u62 62) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2239 107),(R (R Z6976 u70 70) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7622 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7720,(R u1 Z37 1)⟩,⟨Z1024,(R (R Z5000 u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6348 u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z7163,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3976 u8 8),Z7812,(R u65 Z231 65)⟩,⟨Z1156,(R Z5300 u124 124),Z1156,Z1156⟩,⟨Z1886,(R Z6722 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7414,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4476,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1329 26),(R Z5563 u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2084,(R Z6873 u64 64),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7506 u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4783 u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1468 29),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2272 107),(R Z6997 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3355,(R (R Z7642 u64 64) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7747 u64 64),(R u1 Z89 1)⟩,⟨Z1065,(R (R Z5034 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1771,(R Z6452 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z7215 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4044 u8 8) u62 62) u126 126),Z7833,(R Z322 u8 8)⟩,⟨Z1189,Z5362,Z1189,Z1189⟩,⟨Z1962,Z6786,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7435,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨Z1390,Z5667,Z1390,Z1390⟩,⟨Z2175,(R (R Z6916 u64 64) u70 70),Z2175,Z2175⟩,⟨(R Z3075 u64 64),(R Z7560 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z922,(R (R (R Z4824 u8 8) u62 62) u126 126),Z922,Z922⟩,⟨(R u29 Z1576 29),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2314 109),(R Z7022 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7659 u64 64) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z7766,Z161⟩,⟨Z1102,(R (R Z5220 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z6527,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z7246,Z2575,Z2575⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨(R u56 Z1216 56),(R (R Z5452 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2018,(R Z6820 u88 88),Z2018,Z2018⟩,⟨Z2833,Z7457,Z2833,Z2833⟩⟩,⟨⟨Z615,(R Z4700 u124 124),Z615,Z615⟩,⟨Z1413,(R Z5706 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R Z6950 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3239,Z7582,Z3239,Z3239⟩⟩,⟨⟨Z979,(R (R Z4873 u8 8) u124 124),Z979,Z979⟩,⟨Z1603,(R Z6028 u64 64),Z1603,Z1603⟩,⟨(R u109 Z2356 109),(R Z7070 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,(R Z7676 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z7699,(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4935 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1636,(R Z6232 u64 64),Z1636,Z1636⟩,⟨(R Z2485 u80 80),(R (R Z7117 u64 64) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z186,Z3863,Z7791,Z186⟩,⟨(R (R Z1144 u70 70) u88 88),Z5276,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1867,(R Z6652 u64 64),Z1867,Z1867⟩,⟨Z2670,(R Z7399 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),(R Z4360 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1317 26),Z5542,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z6850,Z2054,Z2054⟩,⟨(R u113 Z2921 113),Z7483,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4748 u8 8) u124 124),Z750,Z750⟩,⟨Z1433,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R (R Z6980 u70 70) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,Z7628,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7726 u64 64),(R u1 Z41 1)⟩,⟨Z1031,Z5016,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6404 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7172 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3994 u8 8),(R Z7816 u64 64),(R u65 Z239 65)⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨Z1890,(R (R Z6730 u64 64) u70 70),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7423 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4496,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R Z5569 u124 124),Z1360,Z1360⟩,⟨Z2093,(R Z6886 u70 70),Z2093,Z2093⟩,⟨(R u43 Z3005 43),(R (R Z7511 u64 64) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4791 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1487 29),Z5823,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R Z2294 u124 124),(R Z7002 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3373,(R Z7647 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨(R Z1089 u93 93),(R (R Z5045 u62 62) u126 126),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1777,(R Z6466 u88 88),Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z7225,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,Z4068,Z7837,Z328⟩,⟨Z1193,(R (R Z5380 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1981,(R Z6792 u64 64),Z1981,Z1981⟩,⟨Z2787,(R Z7443 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4616 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨Z2179,(R Z6935 u70 70),Z2179,Z2179⟩,⟨Z3105,(R Z7568 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4847 u8 8) u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1581,(R (R Z5855 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z7027 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R Z7664 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3773,Z7772,(R Z166 u8 8)⟩,⟨Z1106,Z5229,Z1106,Z1106⟩,⟨Z1833,Z6550,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z7256 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,Z4252,Z347,Z347⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z5478 u124 124),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2023,(R Z6825 u88 88),Z2023,Z2023⟩,⟨(R Z2837 u120 120),Z7462,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4704 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u26 Z1417 26),Z5756,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R Z6961 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3246,Z7591,Z3246,Z3246⟩⟩,⟨⟨Z985,(R Z4878 u8 8),Z985,Z985⟩,⟨Z1607,(R Z6050 u70 70),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7076,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3517,(R Z7680 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7704 u64 64),(R u65 Z27 65)⟩,⟨Z1006,(R Z4949 u124 124),Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R Z6304 u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2495 49),Z7135,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3875,(R Z7796 u64 64),Z190⟩,⟨Z1148,(R (R Z5283 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1876,(R Z6686 u64 64),Z1876,Z1876⟩,⟨(R Z2678 u124 124),Z7404,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4376,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R (R Z5549 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u56 Z2061 56),Z6857,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2934 113),(R Z7487 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4772 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1456,(R Z5793 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2247 43),(R Z6986 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R Z7633 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7732 u64 64),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5022,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,Z6422,Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z7192,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4016 u8 8),Z7820,(R Z270 u8 8)⟩,⟨Z1165,(R (R Z5325 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u109 Z1930 109),(R Z6752 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7427 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4566,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R (R Z5575 u62 62) u126 126),Z1371,Z1371⟩,⟨(R Z2100 u120 120),(R (R Z6900 u64 64) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3041 107),Z7523,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4798 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z5831,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u45 Z2301 45),(R Z7006 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3380,(R (R Z7651 u64 64) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7757,(R u65 Z118 65)⟩,⟨(R Z1094 u93 93),(R Z5055 u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1781,(R Z6486 u88 88),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7233 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,(R Z4112 u124 124),Z7843,Z332⟩,⟨(R Z1197 u88 88),(R (R Z5388 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1991 u70 70),Z6801,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,Z7449,Z2807,Z2807⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨Z1400,(R (R Z5691 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2201,(R Z6940 u70 70),Z2201,Z2201⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7572 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z958,(R Z4861 u8 8),Z958,Z958⟩,⟨(R u29 Z1585 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2325 109),(R Z7032 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3471,(R Z7668 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z174,Z3825,Z7777,Z174⟩,⟨Z1110,Z5248,Z1110,Z1110⟩,⟨Z1841,(R Z6566 u64 64),Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z7263,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z351,Z4268,Z351,Z351⟩,⟨(R Z1304 u90 90),(R (R Z5497 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2029,Z6831,Z2029,Z2029⟩,⟨(R u56 Z2843 56),(R Z7467 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1421,Z5763,Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6967 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3261,Z7599,Z3261,Z3261⟩⟩,⟨⟨Z990,(R (R (R Z4887 u8 8) u62 62) u126 126),Z990,Z990⟩,⟨Z1617,(R Z6062 u70 70),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7081 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3525,(R (R Z7684 u64 64) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7692,(R u1 Z4 1)⟩,⟨Z995,(R Z4897 u8 8),Z995,Z995⟩,⟨(R Z1622 u93 93),Z6118,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7107 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z179,Z3831,Z7784,Z179⟩,⟨Z1115,Z5268,Z1115,Z1115⟩,⟨Z1856,(R Z6597 u64 64),Z1856,Z1856⟩,⟨Z2628,(R Z7282 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4292,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1310 26),Z5522,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2046,Z6842,Z2046,Z2046⟩,⟨(R u56 Z2852 56),Z7474,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4735 u8 8),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1426 26),Z5773,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2235 107),(R (R Z6973 u70 70) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7611 u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7711 u64 64),(R u65 Z34 65)⟩,⟨Z1018,Z4994,Z1018,Z1018⟩,⟨(R (R Z1672 u80 80) u88 88),Z6336,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z7144 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,Z7808,(R u1 Z195 1)⟩,⟨Z1153,Z5293,Z1153,Z1153⟩,⟨Z1882,(R Z6716 u70 70),Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7411 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4414 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1326 26),(R (R Z5557 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2079,Z6870,Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7500 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4779 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1464 u124 124),(R (R Z5805 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2252 43),(R Z6993 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3351,(R Z7638 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z7743,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z5028,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z6442,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z7201 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z314,(R (R Z4040 u8 8) u124 124),(R Z7829 u64 64),Z314⟩,⟨Z1186,Z5358,Z1186,Z1186⟩,⟨Z1955,Z6779,Z1955,Z1955⟩,⟨Z2779,(R Z7432 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4582 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6907 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3067,(R Z7538 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u26 Z901 26),(R Z4816 u8 8),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u29 Z1573 29),(R Z5844 u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2311 45),(R (R Z7015 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3412,(R Z7656 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7763,(R u65 Z130 65)⟩,⟨Z1099,Z5202,Z1099,Z1099⟩,⟨(R u43 Z1793 43),Z6518,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),Z7239,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z4220,(R Z7850 u64 64),Z340⟩,⟨(R u56 Z1208 56),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,(R Z6817 u64 64),Z1996,Z1996⟩,⟨Z2830,Z7454,Z2830,Z2830⟩⟩,⟨⟨(R Z612 u80 80),(R Z4682 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,(R (R Z5700 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2206,(R (R Z6945 u64 64) u70 70),Z2206,Z2206⟩,⟨(R Z3236 u64 64),Z7578,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z969,(R Z4868 u8 8),Z969,Z969⟩,⟨Z1590,(R Z5982 u88 88),Z1590,Z1590⟩,⟨(R u45 Z2330 45),Z7051,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7673 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7696 u64 64),(R u65 Z20 65)⟩,⟨Z999,Z4929,Z999,Z999⟩,⟨(R u16 Z1628 16),Z6206,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,(R Z7114 u88 88),Z2482,Z2482⟩⟩,⟨⟨Z183,Z3860,Z7788,Z183⟩,⟨Z1139,Z5272,Z1139,Z1139⟩,⟨Z1863,Z6622,Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R Z7289 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4308 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R Z5529 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2050,(R Z6847 u64 64),Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),Z7479,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4743 u8 8),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1430,(R Z5780 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R (R Z6977 u70 70) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7623,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7721,(R u1 Z38 1)⟩,⟨Z1025,Z5001,Z1025,Z1025⟩,⟨(R (R Z1676 u80 80) u88 88),Z6350,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z7165,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u8 8),Z7813,(R u65 Z232 65)⟩,⟨Z1157,(R (R Z5301 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1887,(R Z6724 u70 70),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z7419,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4480,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),(R (R Z5564 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2086,(R Z6877 u64 64),Z2086,Z2086⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7507 u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4785 u8 8),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u29 Z1471 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2273 107),(R Z6999 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R Z7643 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,Z7749,(R u1 Z91 1)⟩,⟨Z1071,(R (R Z5040 u62 62) u126 126),Z1071,Z1071⟩,⟨Z1772,(R Z6454 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7216,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4048 u8 8),Z7834,(R Z323 u8 8)⟩,⟨Z1190,Z5376,Z1190,Z1190⟩,⟨Z1964,Z6787,Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),Z7438,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4604,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1391,(R Z5669 u124 124),Z1391,Z1391⟩,⟨Z2176,(R Z6932 u70 70),Z2176,Z2176⟩,⟨Z3076,(R Z7563 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z930 u90 90),(R Z4839 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1577,(R Z5851 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2315 109),(R Z7023 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3439,(R Z7660 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,(R Z7767 u64 64),(R Z162 u8 8)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u107 Z1819 107),(R Z6530 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z7247 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,(R Z4244 u124 124),Z344,Z344⟩,⟨(R u56 Z1219 56),(R (R Z5471 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(R Z6822 u88 88),Z2020,Z2020⟩,⟨(R Z2834 u120 120),Z7458,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4701 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1414 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2222 43),(R (R Z6958 u64 64) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3241,Z7584,Z3241,Z3241⟩⟩,⟨⟨Z980,(R (R (R Z4874 u8 8) u62 62) u126 126),Z980,Z980⟩,⟨Z1604,(R Z6034 u70 70),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z7073,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,(R (R Z7677 u64 64) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7700,(R u65 Z24 65)⟩,⟨Z1003,Z4940,Z1003,Z1003⟩,⟨(R u16 Z1637 16),Z6298,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),Z7126,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z187,Z3864,Z7792,Z187⟩,⟨(R (R Z1145 u70 70) u88 88),Z5278,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1869,Z6658,Z1869,Z1869⟩,⟨(R (R Z2675 u120 120) u124 124),Z7401,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4362 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1318 26),Z5544,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2055 56),Z6851,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2924 113),Z7484,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z764,(R (R (R Z4749 u8 8) u62 62) u126 126),Z764,Z764⟩,⟨Z1444,(R (R Z5788 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u43 Z2244 43),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,(R Z7629 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,Z7728,(R u1 Z42 1)⟩,⟨Z1035,(R Z5018 u124 124),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z7189,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3996 u8 8),(R Z7817 u64 64),(R Z244 u70 70)⟩,⟨Z1161,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1161,Z1161⟩,⟨(R u45 Z1892 45),Z6733,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z7424 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4506 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1361,(R (R Z5570 u62 62) u126 126),Z1361,Z1361⟩,⟨(R Z2096 u120 120),(R (R Z6889 u70 70) u88 88),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3009 43),Z7512,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4794 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1488 29),(R (R Z5826 u62 62) u126 126),(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u45 Z2297 45),(R Z7003 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z7648 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7754,(R u65 Z115 65)⟩,⟨(R Z1090 u93 93),(R Z5048 u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1778,(R Z6468 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z7226 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,Z4088,(R Z7839 u64 64),Z329⟩,⟨Z1194,Z5382,Z1194,Z1194⟩,⟨Z1983,(R Z6794 u88 88),Z1983,Z1983⟩,⟨(R u56 Z2795 56),Z7444,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z589,Z4618,Z589,Z589⟩,⟨Z1395,(R Z5677 u124 124),Z1395,Z1395⟩,⟨Z2195,(R Z6936 u70 70),Z2195,Z2195⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7569 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4848 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1582,Z5856,Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z7029 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7665 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3816,Z7774,(R Z167 u8 8)⟩,⟨Z1107,Z5230,Z1107,Z1107⟩,⟨Z1837,Z6554,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7259,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,Z4258,Z348,Z348⟩,⟨Z1296,(R (R Z5479 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2025,(R Z6827 u88 88),Z2025,Z2025⟩,⟨(R Z2838 u120 120),Z7463,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4706,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1418,(R Z5758 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2226 107),(R Z6962 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3252,Z7593,Z3252,Z3252⟩⟩,⟨⟨Z986,(R (R (R Z4881 u8 8) u62 62) u126 126),Z986,Z986⟩,⟨Z1608,(R Z6052 u70 70),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7077,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3519,(R (R Z7681 u64 64) u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7705,(R u65 Z28 65)⟩,⟨Z1007,(R (R Z4950 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1652,Z6306,Z1652,Z1652⟩,⟨(R u49 Z2505 49),(R Z7136 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3880,Z7798,Z191⟩,⟨Z1149,Z5284,Z1149,Z1149⟩,⟨Z1878,Z6694,Z1878,Z1878⟩,⟨(R (R Z2679 u120 120) u124 124),Z7405,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u26 Z479 26),Z4402,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),Z5550,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u56 Z2063 56),(R Z6862 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2937 113),(R Z7488 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4774 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1460 u90 90),(R (R Z5794 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2248 43),(R Z6988 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3328,(R Z7634 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7733,(R u65 Z64 65)⟩,⟨Z1039,Z5023,Z1039,Z1039⟩,⟨Z1742,Z6426,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z7193,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4020 u8 8),Z7821,(R (R Z271 u8 8) u14 14)⟩,⟨Z1166,Z5330,Z1166,Z1166⟩,⟨(R u109 Z1931 109),Z6758,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z7428 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),Z4570,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1381,Z5576,Z1381,Z1381⟩,⟨(R Z2101 u120 120),(R Z6902 u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3042 107),Z7526,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4805 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u45 Z2306 45),(R (R Z7008 u64 64) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R Z7652 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R Z7758 u64 64),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5056 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1782,(R (R Z6490 u64 64) u88 88),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z7234 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z333,(R (R Z4114 u62 62) u126 126),Z7844,Z333⟩,⟨(R Z1198 u88 88),Z5391,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1992 u70 70),(R Z6805 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2813,Z7450,Z2813,Z2813⟩⟩,⟨⟨Z605,(R Z4640 u124 124),Z605,Z605⟩,⟨Z1403,Z5693,Z1403,Z1403⟩,⟨Z2202,(R Z6941 u70 70),Z2202,Z2202⟩,⟨Z3211,(R Z7573 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z959,(R Z4863 u8 8),Z959,Z959⟩,⟨(R u29 Z1586 29),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2326 109),(R (R Z7033 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3472,(R Z7669 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,Z3826,Z7778,Z175⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨Z1847,(R Z6568 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7264 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z352,Z4280,Z352,Z352⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5501 u62 62) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2032,Z6833,Z2032,Z2032⟩,⟨(R u56 Z2844 56),Z7468,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4728 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1422,(R Z5765 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z6969 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3262,Z7601,Z3262,Z3262⟩⟩,⟨⟨Z991,(R (R Z4891 u8 8) u124 124),Z991,Z991⟩,⟨Z1618,(R Z6064 u70 70),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7083 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3545,(R Z7685 u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7693,(R u1 Z8 1)⟩,⟨Z996,(R (R (R (R Z4901 u8 8) u62 62) u124 124) u126 126),Z996,Z996⟩,⟨(R Z1624 u93 93),(R Z6122 u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2435,(R Z7108 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z180,Z3854,Z7785,Z180⟩,⟨Z1126,Z5269,Z1126,Z1126⟩,⟨Z1858,(R Z6598 u64 64),Z1858,Z1858⟩,⟨(R u56 Z2633 56),Z7285,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4294,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1311 26),Z5523,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2047,Z6843,Z2047,Z2047⟩,⟨(R u56 Z2853 56),Z7476,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4739 u8 8),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1427 26),Z5774,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2237 107),(R (R Z6974 u70 70) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7614,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7716,Z35⟩,⟨Z1019,Z4997,Z1019,Z1019⟩,⟨(R Z1673 u88 88),Z6342,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2510 113),Z7158,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,Z7809,(R u1 Z200 1)⟩,⟨Z1154,(R (R Z5296 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1884,(R Z6718 u70 70),Z1884,Z1884⟩,⟨(R u49 Z2694 49),Z7412,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4416 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1327 26),Z5558,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2080,Z6871,Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7502 u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4781 u8 8) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5809 u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R Z6995 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7639 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3686,Z7744,(R Z87 u70 70)⟩,⟨Z1045,Z5031,Z1045,Z1045⟩,⟨Z1768,(R Z6448 u64 64),Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z7213,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,(R (R (R Z4042 u8 8) u62 62) u126 126),(R Z7831 u64 64),Z320⟩,⟨Z1187,(R Z5360 u124 124),Z1187,Z1187⟩,⟨Z1956,(R Z6781 u88 88),Z1956,Z1956⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7433 u64 64) u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4584 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R Z5585 u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6913 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3073 u64 64),(R Z7545 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z906,(R Z4821 u8 8),Z906,Z906⟩,⟨(R u29 Z1574 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2312 45),(R Z7020 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3432,(R Z7657 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7764,Z139⟩,⟨Z1100,(R Z5205 u124 124),Z1100,Z1100⟩,⟨Z1807,Z6520,Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z7240,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4224,(R Z7851 u64 64),Z341⟩,⟨(R u56 Z1210 56),Z5423,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2006,(R Z6818 u88 88),Z2006,Z2006⟩,⟨Z2831,Z7455,Z2831,Z2831⟩⟩,⟨⟨(R Z613 u80 80),(R Z4684 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1411,Z5701,Z1411,Z1411⟩,⟨(R u43 Z2211 43),(R Z6946 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3237,Z7579,Z3237,Z3237⟩⟩,⟨⟨Z970,(R Z4869 u8 8),Z970,Z970⟩,⟨Z1591,Z6006,Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R Z7052 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,(R Z7674 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7697,(R u65 Z21 65)⟩,⟨Z1000,Z4930,Z1000,Z1000⟩,⟨(R u16 Z1631 16),Z6218,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),(R Z7115 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z184,Z3861,Z7789,Z184⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5274 u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1864,(R Z6628 u64 64),Z1864,Z1864⟩,⟨Z2648,(R Z7291 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z4337,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1315 26),(R (R Z5530 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,Z6848,Z2051,Z2051⟩,⟨(R (R u56 Z2865 56) u64 64),Z7481,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z724,(R Z4744 u8 8),Z724,Z724⟩,⟨Z1431,(R (R Z5781 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R (R Z6978 u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7722 u64 64),(R u1 Z39 1)⟩,⟨Z1029,Z5013,Z1029,Z1029⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z6400 u64 64),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z7169 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u8 8),(R Z7814 u64 64),(R u65 Z233 65)⟩,⟨Z1158,(R Z5304 u124 124),Z1158,Z1158⟩,⟨Z1888,(R Z6725 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7421,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨(R u26 Z1331 26),Z5566,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2088,(R Z6880 u64 64),Z2088,Z2088⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7508 u88 88),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4789 u8 8),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u29 Z1477 29),Z5818,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2275 107),(R (R Z7000 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3359,(R Z7644 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,Z7750,(R u1 Z92 1)⟩,⟨Z1072,Z5042,Z1072,Z1072⟩,⟨Z1775,(R Z6456 u88 88),Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z7217,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4056,Z7835,(R Z324 u8 8)⟩,⟨Z1191,Z5377,Z1191,Z1191⟩,⟨Z1972,Z6788,Z1972,Z1972⟩,⟨(R Z2785 u126 126),Z7440,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4610 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1392,(R (R Z5670 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2177,(R Z6933 u70 70),Z2177,Z2177⟩,⟨(R Z3077 u64 64),(R Z7566 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4844 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1578,(R (R Z5852 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2316 109),(R Z7025 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R Z7662 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,(R Z7768 u64 64),(R Z163 u8 8)⟩,⟨Z1104,Z5225,Z1104,Z1104⟩,⟨(R u107 Z1827 107),(R Z6532 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z7253,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z345,(R (R Z4246 u62 62) u126 126),Z345,Z345⟩,⟨(R Z1222 u8 8),Z5473,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2021,(R Z6823 u88 88),Z2021,Z2021⟩,⟨(R Z2835 u120 120),Z7459,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4702 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1415 26),Z5754,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2223 43),(R (R Z6959 u70 70) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3242,Z7586,Z3242,Z3242⟩⟩,⟨⟨Z983,(R Z4875 u8 8),Z983,Z983⟩,⟨Z1605,(R Z6042 u70 70),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7074,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3505,(R Z7678 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7701,(R u65 Z25 65)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨(R u16 Z1639 16),Z6300,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3866,(R Z7793 u64 64),Z188⟩,⟨(R Z1146 u70 70),Z5280,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R Z6670 u64 64),Z1870,Z1870⟩,⟨(R (R Z2676 u120 120) u124 124),Z7402,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4364 u62 62) u126 126),Z455,Z455⟩,⟨(R u26 Z1319 26),Z5546,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u56 Z2057 56),Z6852,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),(R Z7485 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,(R Z4768 u8 8),Z767,Z767⟩,⟨Z1445,Z5789,Z1445,Z1445⟩,⟨(R u43 Z2245 43),(R Z6982 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,Z7630,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R Z7729 u64 64),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R (R Z5019 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6410,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7190 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4004 u8 8),Z7818,(R (R Z268 u8 8) u14 14)⟩,⟨Z1163,(R (R Z5312 u62 62) u126 126),Z1163,Z1163⟩,⟨(R u109 Z1918 109),(R Z6736 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7425 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4554,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,Z5572,Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R Z6892 u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3018 43),Z7513,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4796 u8 8) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1489 29),(R Z5829 u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2299 45),(R Z7004 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3376,(R Z7649 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7755,(R u65 Z116 65)⟩,⟨Z1091,(R (R Z5049 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1779,(R Z6474 u88 88),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z7227 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z330,Z4102,(R Z7841 u64 64),Z330⟩,⟨(R Z1195 u88 88),Z5384,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1986,Z6796,Z1986,Z1986⟩,⟨(R u56 Z2796 56),Z7447,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z593,Z4624,Z593,Z593⟩,⟨Z1397,(R (R Z5678 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2196,(R Z6937 u70 70),Z2196,Z2196⟩,⟨(R u109 Z3143 109),(R Z7570 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z941,(R Z4859 u8 8),Z941,Z941⟩,⟨(R u29 Z1583 29),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2323 109),(R (R Z7030 u64 64) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R Z7666 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3817,(R Z7775 u64 64),Z172⟩,⟨Z1108,(R (R Z5233 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1838,Z6556,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z7260,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z349,Z4260,Z349,Z349⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5486 u62 62) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2026,(R (R Z6828 u64 64) u88 88),Z2026,Z2026⟩,⟨Z2839,Z7464,Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4708,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1419,(R (R Z5759 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R Z6964 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3258,Z7595,Z3258,Z3258⟩⟩,⟨⟨Z988,(R Z4884 u8 8),Z988,Z988⟩,⟨Z1615,(R (R Z6054 u70 70) u88 88),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7079,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3521,(R Z7682 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7707,(R u65 Z29 65)⟩,⟨Z1008,(R (R Z4964 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1655,Z6310,Z1655,Z1655⟩,⟨(R u113 Z2506 113),Z7139,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3881,Z7799,Z192⟩,⟨Z1150,Z5287,Z1150,Z1150⟩,⟨Z1879,(R Z6698 u64 64),Z1879,Z1879⟩,⟨(R (R Z2680 u120 120) u124 124),Z7406,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z481 u14 14),Z4404,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1323 26),Z5552,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u56 Z2066 56),Z6863,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R Z7489 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(R Z4775 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5797,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),(R Z6990 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3335,(R Z7635 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7737,(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z5024,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1744,Z6430,Z1744,Z1744⟩,⟨Z2522,Z7197,Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),(R Z4028 u8 8),(R Z7822 u64 64),(R Z272 u14 14)⟩,⟨Z1167,Z5335,Z1167,Z1167⟩,⟨Z1939,Z6760,Z1939,Z1939⟩,⟨(R u56 Z2750 56),(R Z7429 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1382,(R Z5578 u124 124),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6904 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3044 107),Z7529,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),(R (R Z5837 u62 62) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2307 45),(R Z7010 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3384,(R Z7653 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7759,(R u65 Z126 65)⟩,⟨Z1096,Z5194,Z1096,Z1096⟩,⟨Z1784,(R (R Z6492 u64 64) u88 88),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z7236 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,(R (R Z4116 u62 62) u126 126),(R Z7845 u64 64),Z334⟩,⟨(R Z1199 u88 88),(R (R Z5395 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1993 u70 70),(R Z6806 u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2827,Z7451,Z2827,Z2827⟩⟩,⟨⟨Z606,(R (R Z4644 u62 62) u126 126),Z606,Z606⟩,⟨Z1407,(R Z5695 u124 124),Z1407,Z1407⟩,⟨Z2203,(R Z6942 u70 70),Z2203,Z2203⟩,⟨(R Z3232 u64 64),(R Z7574 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4865 u8 8) u124 124),Z960,Z960⟩,⟨(R u29 Z1587 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 Z2327 109),(R (R Z7035 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3488,(R Z7670 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z176,Z3828,(R Z7781 u64 64),Z176⟩,⟨Z1112,(R Z5255 u124 124),Z1112,Z1112⟩,⟨Z1849,Z6582,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z7270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z4282,Z386,Z386⟩,⟨(R Z1306 u93 93),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2041,Z6837,Z2041,Z2041⟩,⟨(R u56 Z2846 56),Z7469,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4730 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1423,(R (R Z5766 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3263,(R Z7604 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z992,(R (R (R Z4892 u8 8) u62 62) u126 126),Z992,Z992⟩,⟨(R Z1619 u93 93),(R Z6094 u70 70),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7086,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3546,(R (R Z7686 u64 64) u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7694,(R u1 Z18 1)⟩,⟨Z997,(R (R (R Z4903 u8 8) u62 62) u126 126),Z997,Z997⟩,⟨Z1625,Z6182,Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R Z7109 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z181,Z3858,(R Z7786 u64 64),Z181⟩,⟨Z1128,Z5270,Z1128,Z1128⟩,⟨Z1859,(R Z6599 u64 64),Z1859,Z1859⟩,⟨(R u56 Z2645 56),(R Z7286 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4302 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1312 26),Z5525,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2048,Z6844,Z2048,Z2048⟩,⟨(R u56 Z2856 56),Z7477,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4741 u8 8),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1428 26),(R Z5776 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2238 107),(R (R Z6975 u70 70) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7617 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7718,(R u1 Z36 1)⟩,⟨Z1023,(R Z4999 u124 124),Z1023,Z1023⟩,⟨(R Z1674 u80 80),(R Z6346 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2511 113),Z7161,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,Z7810,(R u1 Z206 1)⟩,⟨Z1155,Z5298,Z1155,Z1155⟩,⟨Z1885,(R (R Z6719 u70 70) u88 88),Z1885,Z1885⟩,⟨(R u49 Z2699 49),Z7413,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z500,Z4418,Z500,Z500⟩,⟨(R u26 Z1328 26),Z5561,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2082,Z6872,Z2082,Z2082⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7504 u88 88),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1467 29),Z5810,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2270 107),(R Z6996 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,(R Z7641 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7746,Z88⟩,⟨(R u29 Z1056 29),(R Z5033 u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1770,(R Z6450 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z7214 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4043 u8 8) u62 62) u126 126),(R Z7832 u64 64),(R Z321 u8 8)⟩,⟨Z1188,(R (R Z5361 u62 62) u126 126),Z1188,Z1188⟩,⟨Z1959,Z6784,Z1959,Z1959⟩,⟨(R (R Z2782 u120 120) u126 126),Z7434,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z559,Z4592,Z559,Z559⟩,⟨Z1389,(R (R Z5586 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2155,(R Z6915 u70 70),Z2155,Z2155⟩,⟨(R Z3074 u64 64),(R Z7551 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4823 u8 8) u124 124),Z921,Z921⟩,⟨(R u29 Z1575 29),Z5846,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2313 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3436,(R Z7658 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7765 u64 64),Z141⟩,⟨Z1101,(R (R Z5206 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u107 Z1815 107),Z6526,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z7244,Z2574,Z2574⟩⟩,⟨⟨Z342,Z4232,(R Z7852 u64 64),Z342⟩,⟨(R u56 Z1214 56),(R (R Z5429 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2017,(R Z6819 u88 88),Z2017,Z2017⟩,⟨Z2832,Z7456,Z2832,Z2832⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4688 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1412,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R Z6947 u70 70) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3238,Z7580,Z3238,Z3238⟩⟩,⟨⟨Z971,(R Z4871 u8 8),Z971,Z971⟩,⟨Z1592,Z6008,Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z7068,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7675 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7698,(R u65 Z22 65)⟩,⟨Z1001,(R Z4934 u124 124),Z1001,Z1001⟩,⟨(R u16 Z1633 16),Z6227,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(R Z7116 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z185,Z3862,(R Z7790 u64 64),Z185⟩,⟨(R Z1143 u88 88),(R (R Z5275 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1866,Z6646,Z1866,Z1866⟩,⟨Z2664,(R Z7292 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z4338,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1316 26),Z5531,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u56 Z2052 56),Z6849,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2893,(R Z7482 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z732 16),(R Z4746 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1432,Z5782,Z1432,Z1432⟩,⟨Z2242,(R (R Z6979 u70 70) u88 88),Z2242,Z2242⟩,⟨Z3318,(R Z7626 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7725,(R u1 Z40 1)⟩,⟨Z1030,Z5014,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7170,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3990 u8 8),Z7815,(R u65 Z237 65)⟩,⟨Z1159,(R (R Z5305 u62 62) u126 126),Z1159,Z1159⟩,⟨Z1889,(R Z6727 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7422 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4494,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1333 26),Z5567,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2090,(R Z6883 u64 64),Z2090,Z2090⟩,⟨Z2999,(R Z7510 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4790 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1480 29),(R (R Z5821 u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u107 Z2277 107),(R Z7001 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,(R Z7646 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z7752,(R u1 Z100 1)⟩,⟨Z1084,(R Z5044 u124 124),Z1084,Z1084⟩,⟨Z1776,(R Z6458 u88 88),Z1776,Z1776⟩,⟨(R u49 Z2531 49),Z7223,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4064,(R Z7836 u64 64),(R Z325 u8 8)⟩,⟨Z1192,(R Z5379 u124 124),Z1192,Z1192⟩,⟨Z1975,Z6790,Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),Z7442,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z579,(R Z4612 u124 124),Z579,Z579⟩,⟨Z1393,Z5671,Z1393,Z1393⟩,⟨Z2178,(R (R Z6934 u70 70) u88 88),Z2178,Z2178⟩,⟨(R Z3078 u64 64),(R Z7567 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4846 u8 8) u124 124),Z932,Z932⟩,⟨Z1580,(R Z5854 u124 124),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R (R Z7026 u64 64) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R Z7663 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3767,Z7771,(R Z164 u8 8)⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z6538,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7255,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z346,(R (R Z4248 u62 62) u126 126),Z346,Z346⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5475,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2022,(R Z6824 u88 88),Z2022,Z2022⟩,⟨(R Z2836 u120 120),(R Z7460 u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z618,(R (R Z4703 u62 62) u126 126),Z618,Z618⟩,⟨(R u26 Z1416 26),Z5755,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2224 43),(R Z6960 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3244,(R Z7587 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z984,(R Z4876 u8 8),Z984,Z984⟩,⟨Z1606,(R Z6044 u70 70),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z7075,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,(R Z7679 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7703,(R u65 Z26 65)⟩,⟨Z1005,Z4943,Z1005,Z1005⟩,⟨(R u16 Z1642 16),(R Z6302 u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2491 49),Z7133,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3868,(R Z7795 u64 64),Z189⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5282 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1875,Z6682,Z1875,Z1875⟩,⟨(R Z2677 u120 120),Z7403,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨(R u26 Z1320 26),(R Z5548 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2060,(R Z6855 u64 64),Z2060,Z2060⟩,⟨(R u113 Z2930 113),Z7486,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4770 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1447,Z5791,Z1447,Z1447⟩,⟨(R u43 Z2246 43),(R Z6983 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,(R Z7632 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R Z7731 u64 64),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),Z5021,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6418,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z7191,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4012 u8 8),Z7819,(R (R Z269 u8 8) u14 14)⟩,⟨Z1164,(R Z5324 u124 124),Z1164,Z1164⟩,⟨(R u109 Z1925 109),Z6742,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z7426 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4558,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R Z5574 u124 124),Z1365,Z1365⟩,⟨(R Z2099 u120 120),(R Z6896 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7521 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1519,(R (R Z5830 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2300 45),(R Z7005 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3378,(R Z7650 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7756,(R u65 Z117 65)⟩,⟨(R Z1093 u93 93),(R (R (R Z5054 u62 62) u124 124) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1780,(R Z6478 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z7228 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z4104,(R Z7842 u64 64),Z331⟩,⟨(R Z1196 u88 88),(R Z5387 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,Z6800,Z1990,Z1990⟩,⟨(R u56 Z2797 56),Z7448,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z594,Z4628,Z594,Z594⟩,⟨Z1399,(R (R Z5685 u62 62) u126 126),Z1399,Z1399⟩,⟨Z2197,(R Z6939 u70 70),Z2197,Z2197⟩,⟨(R u109 Z3145 109),(R Z7571 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z957,(R Z4860 u8 8),Z957,Z957⟩,⟨(R u29 Z1584 29),(R Z5861 u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2324 109),(R Z7031 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3470,(R Z7667 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z173,Z3823,Z7776,Z173⟩,⟨Z1109,Z5234,Z1109,Z1109⟩,⟨Z1840,Z6562,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z7261,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z350,Z4266,Z350,Z350⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5492 u62 62) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2028,Z6830,Z2028,Z2028⟩,⟨(R u56 Z2841 56),Z7466,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1420,Z5760,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z6965 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3260,(R Z7596 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z989,(R (R Z4886 u8 8) u124 124),Z989,Z989⟩,⟨Z1616,(R Z6058 u70 70),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7080,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3524,(R Z7683 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7708,(R u65 Z30 65)⟩,⟨Z1009,(R (R Z4977 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1658,Z6318,Z1658,Z1658⟩,⟨(R u113 Z2507 113),Z7141,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3882,Z7803,Z193⟩,⟨Z1151,(R Z5289 u124 124),Z1151,Z1151⟩,⟨Z1880,(R Z6710 u64 64),Z1880,Z1880⟩,⟨Z2681,Z7408,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z486 78),(R Z4410 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1324 26),Z5554,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2076,(R Z6868 u64 64),Z2076,Z2076⟩,⟨Z2946,Z7490,Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4776 u8 8),Z776,Z776⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5800 u62 62) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R (R Z6991 u64 64) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3337,(R Z7636 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7739,(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),(R Z5026 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1754,Z6434,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7198,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4032 u8 8),Z7824,(R (R Z273 u8 8) u14 14)⟩,⟨Z1168,(R (R Z5338 u62 62) u126 126),Z1168,Z1168⟩,⟨Z1943,Z6762,Z1943,Z1943⟩,⟨(R Z2759 u62 62),(R Z7430 u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4578 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1383,(R (R Z5579 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6905 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7530 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,(R (R (R Z4811 u8 8) u62 62) u126 126),Z883,Z883⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z5841 u62 62) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2309 45),(R Z7011 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3388,(R Z7654 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7761,(R u65 Z127 65)⟩,⟨Z1097,Z5198,Z1097,Z1097⟩,⟨(R u43 Z1789 43),Z6494,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z4196,(R Z7847 u64 64),Z335⟩,⟨Z1203,(R (R Z5406 u62 62) u126 126),Z1203,Z1203⟩,⟨(R Z1994 u70 70),Z6812,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2828,(R Z7452 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z607,(R (R Z4666 u62 62) u126 126),Z607,Z607⟩,⟨Z1408,(R (R Z5696 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2204,(R Z6943 u70 70),Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R Z7576 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z967,(R (R (R Z4866 u8 8) u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1588 29),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2328 109),(R (R Z7036 u64 64) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R Z7671 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z177,Z3829,Z7782,Z177⟩,⟨Z1113,(R (R Z5256 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1850,Z6586,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z7271 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4284,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1308 26),(R Z5507 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R Z6838 u64 64),Z2043,Z2043⟩,⟨(R u56 Z2847 56),Z7471,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4732 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1424 26),Z5769,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2233 107),(R (R Z6971 u70 70) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3300,Z7608,Z3300,Z3300⟩⟩,⟨⟨Z993,(R (R Z4895 u8 8) u124 124),Z993,Z993⟩,⟨(R Z1620 u93 93),(R (R Z6098 u64 64) u70 70),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7094 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3547,(R (R Z7687 u64 64) u88 88),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34646 ok34646)
