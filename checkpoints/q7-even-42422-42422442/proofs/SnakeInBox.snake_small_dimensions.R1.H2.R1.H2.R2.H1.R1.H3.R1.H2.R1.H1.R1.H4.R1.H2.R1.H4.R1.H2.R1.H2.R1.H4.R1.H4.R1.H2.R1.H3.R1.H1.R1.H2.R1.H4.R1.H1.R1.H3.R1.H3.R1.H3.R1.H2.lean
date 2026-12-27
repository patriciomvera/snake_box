import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 954868685662224448) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858317001) (lf 1062965523153518652) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368015970476) (lf 1153052359107919932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2885804043) (lf 3342697) (lf 2885804043) (lf 2885804043)) (node (lf 100617327796375) (lf 1008918473160097838) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 792721504743063564) (lf 16711885013) (lf 16711885013)) (lf 66528306159701)) (node (node (lf 12282159251) (lf 136350985551939) (lf 12282159251) (lf 12282159251)) (node (lf 106115557171361) (lf 1117002666804314170) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 1098968479770247204) (lf 876647) (lf 876647)) (lf 16980599019)) (node (node (lf 12282290311) (lf 1135017070347386952) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769540) (lf 9150512914241415659596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 140750240399398) (lf 66528037642313) (lf 66528037642313)) (lf 3375377))) (node (node (node (lf 1597579) (lf 3408201) (lf 1597579) (lf 1597579)) (node (lf 16174817457) (lf 1135019267827138636) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 5239505895649074839560) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 1062963874422947908) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482449645572) (lf 3178869) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16711622839) (lf 1135043453861691438) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 1062963870664851468) (lf 2056413) (lf 2056413)) (lf 16712114389)) (node (node (lf 10805797013) (lf 100059450884131) (lf 10805797013) (lf 10805797013)) (node (lf 46734412161093) (lf 1117015860944044090) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1062950677867495480) (lf 1990851) (lf 1990851)) (lf 9445872513900345131196)) (node (node (lf 11879620745) (lf 1117009268907638868) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 9298276019115222040654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 1153055656434892842) (lf 136905372803273) (lf 136905372803273)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 16443220147) (lf 100059450884142) (lf 16443220147) (lf 16443220147)) (node (lf 9002984002601856041108) (lf 114359947821064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792527921200) (lf 1153055660864077932) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 113259295359110) (lf 3441021) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423205656265465914) (lf 7527172402059630149686) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389369941) (lf 1153014972625010702) (lf 8389369941) (lf 8389369941)) (lf 16577781943)) (node (node (lf 19193348110) (lf 112163272884282) (lf 19193348110) (lf 19193348110)) (node (lf 4899528711) (lf 9298077853035035983936) (lf 4899528711) (lf 4899528711)) (node (lf 15638241477) (lf 17181573280) (lf 15638241477) (lf 15638241477)) (lf 141303956250849)) (node (node (lf 58827831894059) (lf 11543199790) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 950352989259120652) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 1062963873080770608) (lf 16846282987) (lf 16846282987)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675118133396) (lf 131948912001070) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1630359) (lf 114361961086984) (lf 1630359) (lf 1630359)) (lf 141303419314385)) (node (node (lf 3422724115) (lf 11543199779) (lf 3422724115) (lf 3422724115)) (node (lf 1573055) (lf 9298167919530025418806) (lf 1573055) (lf 1573055)) (node (lf 193520556802136) (lf 1098992667818098702) (lf 193520556802136) (lf 193520556802136)) (lf 141303956283577)) (node (node (lf 160531180961796) (lf 1008911880586788928) (lf 160531180961796) (lf 160531180961796)) (node (lf 12101532535098123534344) (lf 8265060189303468556360) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927719) (lf 114361961316388) (lf 7449927719) (lf 7449927719)) (lf 3260675)) (node (node (lf 103915728511141) (lf 1008906383632629814) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197556295) (lf 950356289807319082) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 1062963873617641528) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 1135012670757371968) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595529) (lf 140752455172156) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211051) (lf 127557309022312) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 1080977167783411758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 936838891842076684) (lf 761931) (lf 761931)) (lf 13724936103172250681444)) (node (node (lf 5973155861) (lf 13086703662) (lf 5973155861) (lf 5973155861)) (node (lf 106115288670369) (lf 1008918473160097850) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 140748898172970) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 68727329366077)) (node (node (lf 1035927981061849222) (lf 1008918479804039244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 9298113888429124780108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860044872) (lf 1153051258119880742) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 11289920815357227327522) (lf 1117005968829251662) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 720654014831771656) (lf 1728707) (lf 1728707)) (node (lf 131957436268750) (lf 1153051260133146692) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 16711688377) (lf 927841584031416374) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 1153055654421626892) (lf 1728715) (lf 1728715)) (lf 9298276040563618513108)) (node (node (lf 12684845197) (lf 1008906378532012067) (lf 12684845197) (lf 12684845197)) (node (lf 97926681115943859833552900) (lf 1135043453861691450) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1044938478381236284) (lf 7315726437) (lf 7315726437)) (lf 9445872510601273245884)) (node (node (lf 15637717129) (lf 1080987068958376032) (lf 15637717129) (lf 15637717129)) (node (lf 59929625468997) (lf 9150666041026793046100) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579048063176) (lf 855787295105056816) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 12685090981) (lf 927841584031383598) (lf 12685090981) (lf 12685090981)) (node (lf 680007) (lf 140748226887688) (lf 680007) (lf 680007)) (lf 141303419363561)) (node (node (lf 113259295359110) (lf 3359103) (lf 113259295359110) (lf 113259295359110)) (node (lf 1581245) (lf 7822338321638029361206) (lf 1581245) (lf 1581245)) (node (lf 16980386013) (lf 1153022669206519822) (lf 16980386013) (lf 16980386013)) (lf 66528440393785)) (node (node (lf 19193348110) (lf 131954482479162) (lf 19193348110) (lf 19193348110)) (node (lf 15503794375) (lf 9150512907644345892928) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1071986464424575084) (lf 15906676901) (lf 15906676901)) (lf 1157563659344281824)) (node (node (lf 10994736881380117200906) (lf 113261241024558) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 140751649488910) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 1153051258790969392) (lf 15772246187) (lf 15772246187)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 918839882200645678) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1044949471886901256) (lf 6510288981) (lf 6510288981)) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 107215270019136) (lf 12013756563) (lf 12013756563)) (node (lf 35738222010417) (lf 900825483422728250) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709890896033) (lf 1153052356020912142) (lf 123709890896033) (lf 123709890896033)) (lf 9445854497302812229816)) (node (node (lf 1417381) (lf 1080969471201927232) (lf 1417381) (lf 1417381)) (node (lf 110514274869385) (lf 8265069196502723313736) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1062963872275464228) (lf 16577798375) (lf 16577798375)) (lf 3326211)) (node (node (lf 130304812916909) (lf 105564659515450) (lf 130304812916909) (lf 130304812916909)) (node (lf 1504262753983447054) (lf 116011228807210) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 130307900154029) (lf 1062953978281427004) (lf 130307900154029) (lf 130307900154029)) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 4362477615) (lf 1008916279237279816) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353741) (lf 129756533604460) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 1062977068159828072) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023607) (lf 1080980466318344238) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007699) (lf 1153018271025725452) (lf 1007699) (lf 1007699)) (lf 16712114419)) (node (node (lf 153937533927432) (lf 113262784528430) (lf 153937533927432) (lf 153937533927432)) (node (lf 9445602263833815416992) (lf 1080977167783411770) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876163) (lf 114361021759536) (lf 1876163) (lf 1876163)) (lf 14020088513050138345532)) (node (node (lf 15637733541) (lf 954876383787122766) (lf 15637733541) (lf 15637733541)) (node (lf 7181279307) (lf 9150666036628746534988) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915977) (lf 1153024870108856362) (lf 136904835915977) (lf 136904835915977)) (lf 3195157))) (node (node (node (lf 2483134469) (lf 3440973) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 1117009267364134996) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 936826796945555464) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 140753059315816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 33539064422427) (lf 1116992771199549494) (lf 33539064422427) (lf 33539064422427)) (node (lf 1663131) (lf 104464343220238) (lf 1663131) (lf 1663131)) (lf 974963)) (node (node (lf 12684894349) (lf 1116992774085738550) (lf 12684894349) (lf 12684894349)) (node (lf 117111478853765) (lf 8855337980866691924032) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 107764891516996) (lf 7852630117) (lf 7852630117)) (lf 25636552814)) (node (node (lf 15637880969) (lf 1117024659922944112) (lf 15637880969) (lf 15637880969)) (node (lf 12249052438445024641036) (lf 9298240000213807661152) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315742763) (lf 114361961414704) (lf 7315742763) (lf 7315742763)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 16443187365) (lf 1116992771199516718) (lf 16443187365) (lf 16443187365)) (node (lf 1777875) (lf 936842190108573704) (lf 1777875) (lf 1777875)) (lf 141303419363505)) (node (node (lf 3288440841) (lf 3473791) (lf 3288440841) (lf 3288440841)) (node (lf 16980123837) (lf 9298077847537477845046) (lf 16980123837) (lf 16980123837)) (node (lf 1810645) (lf 114361961136142) (lf 1810645) (lf 1810645)) (lf 13872496543863466164312)) (node (node (lf 319523) (lf 136352529055802) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 140753461575790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1157561459784024256)) (node (node (lf 1053936882281627786) (lf 136350985551918) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 12751994963) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478797) (lf 140750240497714) (lf 68726792478797) (lf 68726792478797)) (lf 3244337))) (node (node (node (lf 598025) (lf 3260771) (lf 598025) (lf 598025)) (node (lf 1396180759429439526) (lf 1116998268757737518) (lf 1396180759429439526) (lf 1396180759429439526)) (node (lf 6510288969) (lf 140751448113160) (lf 6510288969) (lf 6510288969)) (lf 7852679219)) (node (node (lf 5704425477) (lf 116561320181844) (lf 5704425477) (lf 5704425477)) (node (lf 1441187618913452080) (lf 1008911876090232890) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345375905) (lf 8707709960891962720276) (lf 141302345375905) (lf 141302345375905)) (lf 2056315)) (node (node (lf 15369347237) (lf 918844288233209928) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 8855392028460266979400) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1153052357497307172) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 8707709976289488486564) (lf 116559775957050) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 1062965521945559082) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 1153029269363392572) (lf 139104396091565) (lf 139104396091565)) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 1369155863667154990) (lf 927853684967718988) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1080978823360118984) (lf 129756533751916) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7449927759) (lf 140753327603820) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 1117015860944044078) (lf 12953526455) (lf 12953526455)) (node (lf 1007643) (lf 114361961119756) (lf 1007643) (lf 1007643)) (lf 139104933028053)) (node (node (lf 483355) (lf 123158389325870) (lf 483355) (lf 483355)) (node (lf 1614019) (lf 1080980466318344250) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 104465551327282) (lf 1892547) (lf 1892547)) (lf 141304224768189)) (node (node (lf 12416508041) (lf 1117005970372755534) (lf 12416508041) (lf 12416508041)) (node (lf 15772262603) (lf 9150593980134220103758) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 1153029268155433002) (lf 16175145189) (lf 16175145189)) (lf 3408153))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 12416606373) (lf 1135030262943416416) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 792721504474628104) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171752) (lf 1153051262549065832) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 647183) (lf 3219847) (lf 647183) (lf 647183)) (node (lf 11585104749883086422042) (lf 7600923349557583544374) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 140748226936846) (lf 6510321749) (lf 6510321749)) (lf 16712130803)) (node (node (lf 990895282853200020) (lf 109955995164730) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 130854635700334) (lf 7852564517) (lf 7852564517)) (lf 141304224751809)) (node (node (lf 1044936279761125512) (lf 1135039060579942512) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724082885) (lf 114358336774152) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 140750240481328) (lf 16040960235) (lf 16040960235)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 16443023509) (lf 112155286781998) (lf 16443023509) (lf 16443023509)) (node (lf 1728711) (lf 936849886690082824) (lf 1728711) (lf 1728711)) (lf 132507057856689)) (node (node (lf 149536802717708) (lf 100067101294627) (lf 149536802717708) (lf 149536802717708)) (node (lf 16980091053) (lf 8855392018564662329398) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 1153029266276384782) (lf 1843423) (lf 1843423)) (lf 13872496542763149099064)) (node (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 9298167925027583557696) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1153019372147982372) (lf 7047274567) (lf 7047274567)) (lf 3195139)) (node (node (lf 130304007577771) (lf 900819992575541302) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 14161674400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 1153024871048380472) (lf 68726792429645) (lf 68726792429645)) (lf 3227955))) (node (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 1117002666804314158) (lf 135802102669491) (lf 135802102669491)) (node (lf 729161) (lf 6936615359831718608908) (lf 729161) (lf 729161)) (lf 16577880243)) (node (node (lf 1220741) (lf 131952938975299) (lf 1220741) (lf 1220741)) (node (lf 141300197744825) (lf 927851479636181050) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 1062963871201722388) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1007675)) (node (node (lf 10846928735012479320070) (lf 1080973869248479267) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595131529) (lf 9298167929425630068808) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 936852087726637094) (lf 1908841) (lf 1908841)) (lf 3195149)) (node (node (lf 8707709976289488437388) (lf 138550008840250) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 114361021128752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1153049060572987452) (lf 139104127393965) (lf 139104127393965)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 1008911881190768704) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085573325) (lf 1062972120223285308) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298226494919463764140) (lf 1153055657642852412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5033287691) (lf 3178861) (lf 5033287691) (lf 5033287691)) (node (lf 7010591510958326464662) (lf 1117004865827602478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 846764700271607820) (lf 15101272265) (lf 15101272265)) (lf 68727329415253)) (node (node (lf 12282159239) (lf 136352529481848) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 1135017065582231610) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 140748495519780) (lf 942183) (lf 942183)) (lf 138555311407338)) (node (node (lf 15503646887) (lf 927853686511222860) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 9298086866831360507980) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196226605860044900) (lf 936856485773213734) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408145))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 131954281685164) (lf 954876382243618894) (lf 131954281685164) (lf 131954281685164)) (node (lf 696403) (lf 720652915320127496) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 140751448604740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11610988683) (lf 3195253) (lf 11610988683) (lf 11610988683)) (node (lf 1581241) (lf 864791188308705334) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 140751448145932) (lf 1810587) (lf 1810587)) (lf 139104664461525)) (node (node (lf 10805797005) (lf 100066497347638) (lf 10805797005) (lf 10805797005)) (node (lf 46734412128261) (lf 1135030259721961530) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 140749837697080) (lf 1990819) (lf 1990819)) (lf 9445872513900345000124)) (node (node (lf 15637815461) (lf 1135023667417153620) (lf 15637815461) (lf 15637815461)) (node (lf 1679437) (lf 8855446078252865290324) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 936846590839504944) (lf 16712081641) (lf 16712081641)) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 12013838485) (lf 864791188308672558) (lf 12013838485) (lf 12013838485)) (node (lf 9003002017000365523092) (lf 1062937482117349384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107241)) (node (node (lf 113259295359110) (lf 3473789) (lf 113259295359110) (lf 113259295359110)) (node (lf 173731159187514) (lf 7600959378354602573878) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389369933) (lf 855780695753490446) (lf 8389369933) (lf 8389369933)) (lf 1117028513516142774)) (node (node (lf 2342938) (lf 113262784528442) (lf 2342938) (lf 2342938)) (node (lf 6912860231) (lf 7822347334334842257472) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 1062977066146562152) (lf 15638241445) (lf 15638241445)) (lf 141303956250817)) (node (node (lf 10994520702000933650442) (lf 105564659515438) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323589) (lf 140751649472524) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1098992670099800112) (lf 16040943819) (lf 16040943819)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675520786580) (lf 136347495383086) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023575) (lf 140750240153608) (lf 2023575) (lf 2023575)) (lf 132506789224625)) (node (node (lf 10109185075051814354963) (lf 105564659515427) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 12886466742) (lf 9150666024534118629430) (lf 12886466742) (lf 12886466742)) (node (lf 193520556802136) (lf 140751448162318) (lf 193520556802136) (lf 193520556802136)) (lf 141303956185273)) (node (node (lf 160535408844834) (lf 1008913531800387648) (lf 160535408844834) (lf 160535408844834)) (node (lf 12101532535098123517960) (lf 8855355999663247949896) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798631) (lf 140750240383012) (lf 7986798631) (lf 7986798631)) (lf 3285391)) (node (node (lf 97318390243469) (lf 1080963977670688822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504262753983479878) (lf 950357389318963242) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104396091627) (lf 140751448506424) (lf 139104396091627) (lf 139104396091627)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 918844286689706056) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353743) (lf 13960200275) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856929871) (lf 129756332277868) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651826838) (lf 1117005965339246638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1153011673955860492) (lf 1007709) (lf 1007709)) (lf 13724918087124272316500)) (node (node (lf 153935386148872) (lf 107215269134382) (lf 153935386148872) (lf 153935386148872)) (node (lf 141300197630113) (lf 1080976068271767610) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 846773497706807344) (lf 1892581) (lf 1892581)) (lf 68726792364093)) (node (node (lf 11879637157) (lf 1080976073842098252) (lf 11879637157) (lf 11879637157)) (node (lf 8560262142083443753096) (lf 8855446073854818779212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196226605860028488) (lf 936845490925207594) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391763))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 11289920813158002606098) (lf 1135020367338766414) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 6051171642093026263048) (lf 1990867) (lf 1990867)) (node (lf 131957436235982) (lf 1153052359644790852) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33539064487979) (lf 954863182198292534) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 738678309348737038) (lf 2056403) (lf 2056403)) (lf 2023543)) (node (node (lf 10805747853) (lf 1008906383028650038) (lf 10805747853) (lf 10805747853)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1062952876890751036) (lf 7852597349) (lf 7852597349)) (lf 210014909153390)) (node (node (lf 12416589961) (lf 1117015865977405536) (lf 12416589961) (lf 12416589961)) (node (lf 51132458639373) (lf 9298239993616737894484) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 936852088397725744) (lf 1925227) (lf 1925227)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 12685090965) (lf 954863182198259758) (lf 12685090965) (lf 12685090965)) (node (lf 974931) (lf 936838891573641224) (lf 974931) (lf 974931)) (lf 132507192074449)) (node (node (lf 1006739465) (lf 3383707) (lf 1006739465) (lf 1006739465)) (node (lf 16980123837) (lf 8265060179407863906358) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 936852086116024334) (lf 1843421) (lf 1843421)) (lf 66528440295481)) (node (node (lf 15101075617) (lf 136347495383075) (lf 15101075617) (lf 15101075617)) (node (lf 13490512007) (lf 9298086860234290741312) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1099008062188847212) (lf 16443547845) (lf 16443547845)) (lf 1157563659344281792)) (node (node (lf 94569476931722) (lf 116559775957038) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306960629957) (lf 950352989795991572) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1153052358302613552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 1396146674501828646) (lf 927847081589604398) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 5973385289) (lf 1062963870396416008) (lf 5973385289) (lf 5973385289)) (lf 9445818464106941382832)) (node (node (lf 7748434236364146507923) (lf 109964250415176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223011896) (lf 918839882200645690) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345441489) (lf 1153055654555844622) (lf 141302345441489) (lf 141302345441489)) (lf 9187586568371679461560)) (node (node (lf 1351813) (lf 1080971125838446656) (lf 1351813) (lf 1351813)) (node (lf 128107132035271) (lf 8855365006862502707272) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 140751448342564) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 130304007577741) (lf 109962706092090) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920480632667160590) (lf 950367284923760682) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104396091621) (lf 140750240579644) (lf 139104396091621) (lf 139104396091621)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 1080973873275338824) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 130856045232238) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 1071984267414585448) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 1117009263874179118) (lf 8120639543) (lf 8120639543)) (node (lf 679963) (lf 936852085981806604) (lf 679963) (lf 679963)) (lf 139104664576213)) (node (node (lf 1269787) (lf 116561319460910) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1117005965339246650) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1062946279820984368) (lf 1876131) (lf 1876131)) (lf 14020088509751603462204)) (node (node (lf 12416589991) (lf 1008919579315667022) (lf 12416589991) (lf 12416589991)) (node (lf 5167996939) (lf 9298239989218691383372) (lf 5167996939) (lf 5167996939)) (node (lf 16712016103) (lf 114361961365546) (lf 16712016103) (lf 16712016103)) (lf 3277077))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 1135023665873649748) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 1152999579059339272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 140753327751276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122887) (lf 3473785) (lf 122887) (lf 122887)) (node (lf 67624059232299) (lf 1135007169977466934) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056347) (lf 1044923084010487822) (lf 2056347) (lf 2056347)) (lf 7986896951)) (node (node (lf 14832377997) (lf 105564055535674) (lf 14832377997) (lf 14832377997)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 13960200352) (lf 7315693637) (lf 7315693637)) (lf 210014909153390)) (node (node (lf 828759099600830600) (lf 1117024657037197379) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12249124496039062568972) (lf 9298276029010826690656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960523) (lf 1044939578966605872) (lf 7449960523) (lf 7449960523)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 16443187349) (lf 1135007169977434158) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 936845488643506184) (lf 1777863) (lf 1777863)) (lf 132507191877809)) (node (node (lf 1225005487863463944) (lf 3506559) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1548461) (lf 8265069186607118663734) (lf 1548461) (lf 1548461)) (node (lf 16980353229) (lf 1071961174449176590) (lf 16980353229) (lf 16980353229)) (lf 13872496543863466164280)) (node (node (lf 352291) (lf 138549404860474) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 9298113881832055013440) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 936842191987621924) (lf 1892455) (lf 1892455)) (lf 9482761497348356702400)) (node (node (lf 128654337392778) (lf 138550008840238) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132676) (lf 14161526944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930661) (lf 1153029268692303922) (lf 68727060930661) (lf 68727060930661)) (lf 3309873))) (node (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 105015777091763) (lf 1135012667535654958) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 1153051256106614792) (lf 8120967257) (lf 8120967257)) (lf 16577896691)) (node (node (lf 1243039678052057092) (lf 123156846370912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691421873) (lf 1080969471201902650) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005191888) (lf 1153024868632461332) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1024123)) (node (node (lf 1368103) (lf 927851479636181059) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 9298113886230101524552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1153055656032239652) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 8707655931444491223180) (lf 123156845822010) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717199) (lf 1071972721200316458) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1062963873886076988) (lf 132507057627309) (lf 132507057627309)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 12953460909) (lf 1008918478260535372) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670284) (lf 17181573203) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7449731119) (lf 140753461821550) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1515703) (lf 1135030259721961518) (lf 1515703) (lf 1515703)) (node (lf 12765696388744587329562) (lf 140750240186380) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 16980582645)) (node (node (lf 3959644179) (lf 131954482479150) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 1117009263874179130) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 140749435043890) (lf 1990891) (lf 1990891)) (lf 139105067245805)) (node (node (lf 15637880999) (lf 1135020368882270286) (lf 15637880999) (lf 15637880999)) (node (lf 13758980235) (lf 9298167932724164952142) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 1044949474168602666) (lf 136904835899593) (lf 136904835899593)) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3440975) (lf 9463472261) (lf 9463472261)) (node (lf 12416606357) (lf 1117024660526923888) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406084) (lf 846764700003172360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992432) (lf 1153052362060709992) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1153011674090078222) (lf 6510321741) (lf 6510321741)) (lf 16712130791)) (node (node (lf 990895282853200012) (lf 109964249595962) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 17181425824) (lf 6778560549) (lf 6778560549)) (lf 141304224686305)) (node (node (lf 1044936280432230536) (lf 1135043456478969976) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912724082829) (lf 116012436488200) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 936856486444302384) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 846777896962130068) (lf 113254932627502) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2023635) (lf 936852085713371144) (lf 2023635) (lf 2023635)) (lf 141303419347153)) (node (node (lf 149536802717704) (lf 100067102187574) (lf 149536802717704) (lf 149536802717704)) (node (lf 12886466742) (lf 9150539923744552026166) (lf 12886466742) (lf 12886466742)) (node (lf 1827023) (lf 1044949472289554446) (lf 1827023) (lf 1827023)) (lf 141303956300021)) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 9150666030031676768320) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 936852087592419364) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 95119232770189) (lf 918834391085056054) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 17181179987) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 114361961480248) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277107))) (node (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841255) (lf 1135017065582231598) (lf 105015642841255) (lf 105015642841255)) (node (lf 991321) (lf 936826797213990924) (lf 991321) (lf 991321)) (lf 16846315699)) (node (node (lf 14295408773) (lf 131954482970736) (lf 14295408773) (lf 14295408773)) (node (lf 106115691323553) (lf 954873077803057210) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397715736690848) (lf 792723705108496420) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 8255332411)) (node (node (lf 10847144912193109418018) (lf 1080973869248479299) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107668971721) (lf 9150666034429723279432) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642343) (lf 8707709970787567370278) (lf 66528037642343) (lf 66528037642343)) (lf 3244301)) (node (node (lf 26941189349415) (lf 900825490133680192) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 116012436815920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 8781713131959281877052) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 25841409253391) (lf 1080969475228827712) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 140750105501756) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 114362364182596) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885902347) (lf 3195245) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925158) (lf 1135019264605519918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 104464343203852) (lf 16711950553) (lf 16711950553)) (lf 68727597867093)) (node (node (lf 100065692762246) (lf 3892690979) (lf 100065692762246) (lf 100065692762246)) (node (lf 141300197728433) (lf 927853678659469370) (lf 141300197728433) (lf 141300197728433)) (node (lf 942187) (lf 792724804620124198) (lf 942187) (lf 942187)) (lf 2072701)) (node (node (lf 15503515783) (lf 954875282128011340) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 8265096220299510841420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 140751448358950) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1008919577772163150) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 936825697433911304) (lf 679955) (lf 679955)) (node (lf 131957436268774) (lf 9003056050843736145988) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13758472331) (lf 3277173) (lf 13758472331) (lf 13758472331)) (node (lf 16711688377) (lf 900819985864540214) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 1153049057351761932) (lf 2056415) (lf 2056415)) (lf 16980549861)) (node (node (lf 12684894363) (lf 100060054896694) (lf 12684894363) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 1117024657037197370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 104466222415932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445872513899808129212)) (node (node (lf 12416491657) (lf 1080987063388209187) (lf 12416491657) (lf 12416491657)) (node (lf 59928551710789) (lf 9150593983432754987092) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 936849889374437424) (lf 16175145161) (lf 16175145161)) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 16443138213) (lf 900819985864507438) (lf 16443138213) (lf 16443138213)) (node (lf 729159) (lf 1071944681372106760) (lf 729159) (lf 729159)) (lf 141303419363565)) (node (node (lf 13825597578) (lf 3506557) (lf 13825597578) (lf 13825597578)) (node (lf 173731159212093) (lf 8265042165009354391606) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101305045) (lf 936845489046159374) (lf 15101305045) (lf 15101305045)) (lf 2039929)) (node (node (lf 19193348110) (lf 116561319460922) (lf 19193348110) (lf 19193348110)) (node (lf 98531217785703672605851654) (lf 8265069192104676802624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1099005863165591656) (lf 16443613413) (lf 16443613413)) (lf 141303956119745)) (node (node (lf 10994736881380318601250) (lf 109962706092078) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912724033677) (lf 950352989393338382) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 140751448440880) (lf 16040943787) (lf 16040943787)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 138546787074094) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 936856483759947784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303419117745)) (node (node (lf 12013707411) (lf 105564660326464) (lf 12013707411) (lf 12013707411)) (node (lf 1564854) (lf 9298239977124063477814) (lf 1564854) (lf 1564854)) (node (lf 23623114844) (lf 1153049057485979662) (lf 23623114844) (lf 23623114844)) (lf 9445854497302812360920)) (node (node (lf 1315106069256880132) (lf 1080969471201902627) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614661) (lf 9298077857433082495048) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 936856485638996004) (lf 6912794663) (lf 6912794663)) (lf 3293443)) (node (node (lf 130304007577765) (lf 1116992774689718326) (lf 130304007577765) (lf 130304007577765)) (node (lf 1504245711217672206) (lf 950360687853895722) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507057873069) (lf 1153051259327840312) (lf 132507057873069) (lf 132507057873069)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 11142328842871013457934) (lf 927851485944463432) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085556937) (lf 14161674430) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 130855843905646) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3162479) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1135020364117164078) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1153012773467504652) (lf 761883) (lf 761883)) (lf 13724936101522781798484)) (node (node (lf 153937533632520) (lf 109964249595950) (lf 153937533632520) (lf 153937533632520)) (node (lf 7121298999747529801888) (lf 1117004865827602490) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925349) (lf 104465417109552) (lf 1925349) (lf 1925349)) (lf 14020088513050675347548)) (node (node (lf 12416508069) (lf 1117004870861127756) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 936852087995072554) (lf 136905372803303) (lf 136905372803303)) (lf 3522835))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 11289920815357025861650) (lf 1008922876307046484) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 6272532570977943535624) (lf 1728659) (lf 1728659)) (node (lf 131407344877774) (lf 1153055658179723332) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 33539064487963) (lf 1008906378532044854) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728667) (lf 792721504877281294) (lf 1728667) (lf 1728667)) (lf 991351)) (node (node (lf 12684894357) (lf 1008906378532118582) (lf 12684894357) (lf 12684894357)) (node (lf 125907840344261) (lf 7600959383852160712768) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1071960076145508412) (lf 7047258181) (lf 7047258181)) (lf 25636585590)) (node (node (lf 15637881009) (lf 1135030264486920288) (lf 15637881009) (lf 15637881009)) (node (lf 59928551661581) (lf 9298276022413756923988) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8707709976285125509168) (lf 7449976939) (lf 7449976939)) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443220153) (lf 1008906378532012078) (lf 16443220153) (lf 16443220153)) (node (lf 974919) (lf 1153011673687425032) (lf 974919) (lf 974919)) (lf 132507192074417)) (node (node (lf 3288457229) (lf 3408255) (lf 3288457229) (lf 3288457229)) (node (lf 12953559213) (lf 8855355989767643299894) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 8707709957593427836942) (lf 14832804045) (lf 14832804045)) (lf 66528306077753)) (node (node (lf 15033958561) (lf 136350381572154) (lf 15033958561) (lf 15033958561)) (node (lf 15503843527) (lf 8265096213702441074752) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 140753327358060) (lf 16443547813) (lf 16443547813)) (lf 1157563659344150720)) (node (node (lf 128654404575394) (lf 123156845821998) (lf 128654404575394) (lf 128654404575394)) (node (lf 121509793800333) (lf 116009886548010) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1153055656837546032) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 73735) (lf 3195235) (lf 73735) (lf 73735)) (node (lf 1396180759429439538) (lf 954868679756480558) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 8120901717) (lf 1071971069651173384) (lf 8120901717) (lf 8120901717)) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 113262785298510) (lf 1220629) (lf 1220629)) (node (lf 175926223011888) (lf 927847081589604410) (lf 175926223011888) (lf 175926223011888)) (node (lf 123709622460577) (lf 104464343269396) (lf 123709622460577) (lf 123709622460577)) (lf 9445854497302006923448)) (node (node (lf 1876133) (lf 1116999922857476160) (lf 1876133) (lf 1876133)) (node (lf 114912455614601) (lf 9150512912042392404040) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1153049058962374692) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 130303739076749) (lf 112161729380410) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967755) (lf 116012436766762) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 936856487249608764) (lf 132507057823917) (lf 132507057823917)) (lf 3326265)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 1117002670294368328) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966728) (lf 17181425747) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7449960527) (lf 140753059168360) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 1135023662652096558) (lf 8120705081) (lf 8120705081)) (node (lf 1007691) (lf 8707709956493916209164) (lf 1007691) (lf 1007691)) (lf 16980549875)) (node (node (lf 221203) (lf 123151745138723) (lf 221203) (lf 221203)) (node (lf 581699) (lf 1135020364117164090) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1071953479075741744) (lf 1925351) (lf 1925351)) (lf 141304224768245)) (node (node (lf 11879637129) (lf 1080977167783411747) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 9298276018015710412876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 140750240432170) (lf 15638257865) (lf 15638257865)) (lf 3293461))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177395601554) (lf 1080987067414872160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 936830095480487944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 140753461969006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 11585104750433446281242) (lf 7379562420672666271798) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9224371956932425629850) (lf 1062937482520002574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 974951)) (node (node (lf 846764701211852940) (lf 107215269134394) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7822338331541218279556) (lf 9298059838636526469184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 127556100817000) (lf 7315693605) (lf 7315693605)) (lf 141304224751857)) (node (node (lf 1044936280432230564) (lf 1117024662070427760) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124504285601153036) (lf 9298276037806919712880) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960491) (lf 1062953977476120624) (lf 7449960491) (lf 7449960491)) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 12684927125) (lf 105557411708974) (lf 12684927125) (lf 12684927125)) (node (lf 2023641) (lf 1153018270757289992) (lf 2023641) (lf 2023641)) (lf 141303419347177)) (node (node (lf 149534520999944) (lf 3539327) (lf 149534520999944) (lf 149534520999944)) (node (lf 16980091053) (lf 9150512902146787754038) (lf 16980091053) (lf 16980091053)) (node (lf 1810637) (lf 140750240202766) (lf 1810637) (lf 1810637)) (lf 13872496543863466033208)) (node (node (lf 417827) (lf 138551552344122) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1153014974101405732) (lf 7449944167) (lf 7449944167)) (lf 3162371)) (node (node (lf 97318390292645) (lf 100067101327414) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 14966833312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662989) (lf 7231970454783723536440) (lf 62129722662989) (lf 62129722662989)) (lf 3162419))) (node (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 927851479636181038) (lf 101717107957927) (lf 101717107957927)) (node (lf 794713) (lf 1153055654153191432) (lf 794713) (lf 794713)) (lf 16846332147)) (node (node (lf 1220755) (lf 123158389948512) (lf 1220755) (lf 1220755)) (node (lf 106115691421857) (lf 1116998268757737530) (lf 106115691421857) (lf 106115691421857)) (node (lf 8302034753247350751392) (lf 114361961185300) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 8389615675)) (node (node (lf 30239724199943) (lf 954873085252239432) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 8855446071655795523656) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 936845490656772134) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 8707709976289488486540) (lf 131952938975290) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1098994318964588586) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 140751448539196) (lf 139104127590573) (lf 139104127590573)) (lf 3178813)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 16174686381) (lf 1080976072298594380) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670280) (lf 140753326932051) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110620845065368920025317422) (lf 140753864474740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5167489035) (lf 3482023) (lf 5167489035) (lf 5167489035)) (node (lf 16711622839) (lf 1117024657037197358) (lf 16711622839) (lf 16711622839)) (node (lf 1810643) (lf 936856484028383244) (lf 1810643) (lf 1810643)) (lf 136905641205973)) (node (node (lf 1269907) (lf 136352529055790) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1135023662652096570) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 846777895753318456) (lf 1925315) (lf 1925315)) (lf 141304224719085)) (node (node (lf 15637733513) (lf 1008922877850550356) (lf 15637733513) (lf 15637733513)) (node (lf 15772278987) (lf 9150666037728258162766) (lf 15772278987) (lf 15772278987)) (node (lf 16712016101) (lf 140751448391722) (lf 16712016101) (lf 16712016101)) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 16443187379) (lf 1135039059036438640) (lf 16443187379) (lf 16443187379)) (node (lf 8117540287063797563540) (lf 104464343171080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662171696) (lf 1153055660595642472) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 8855301946572114755638) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402717) (lf 936839991487938574) (lf 8389402717) (lf 8389402717)) (lf 16712130743)) (node (node (lf 990895282450497676) (lf 112155286781987) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1044942876427747396) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 1044936280432214152) (lf 1135043458626453624) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 130305886871749) (lf 122609506254856) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1153029268558086192) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520901284) (lf 116553870164014) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728663) (lf 8707709954294892953608) (lf 1728663) (lf 1728663)) (lf 141303419347121)) (node (node (lf 149536802701320) (lf 100067101401142) (lf 149536802701320) (lf 149536802701320)) (node (lf 12886466742) (lf 8855446061760190873654) (lf 12886466742) (lf 12886466742)) (node (lf 1843297) (lf 1062963870799069198) (lf 1843297) (lf 1843297)) (lf 141303956299961)) (node (node (lf 1466531) (lf 927848738507571264) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534404) (lf 9298239982621621616704) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986864231) (lf 8707709969688055742500) (lf 7986864231) (lf 7986864231)) (lf 3227907)) (node (node (lf 130303739125925) (lf 927841590339813430) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 950352990869733412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788193594314408036) (lf 140750240546872) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259))) (node (node (node (lf 2885787659) (lf 3260777) (lf 2885787659) (lf 2885787659)) (node (lf 105015642841239) (lf 927853678659469358) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1152999579327774732) (lf 15101272277) (lf 15101272277)) (lf 9224480056519836713138)) (node (node (lf 1745045) (lf 136350985551907) (lf 1745045) (lf 1745045)) (node (lf 141300197744817) (lf 1008916274136809530) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 846766900637040676) (lf 843877) (lf 843877)) (lf 8255266875)) (node (node (lf 10847144907794593103878) (lf 1080973874818842696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013001) (lf 9298239987019668127816) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454243913) (lf 1153024869840420902) (lf 62129454243913) (lf 62129454243913)) (lf 3260685)) (node (node (lf 26941189349391) (lf 918839888643194944) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 116011228872754) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 9003074060844199149628) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))))) (node (node (node (node (node (lf 548875) (lf 3506497) (lf 548875) (lf 548875)) (node (lf 61026049810471) (lf 1116998272247857216) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 140751649865788) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 140750643249220) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3244397) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 1008919572671741998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 140748226920460) (lf 16711885001) (lf 16711885001)) (lf 68727329300565)) (node (node (lf 3825377289) (lf 10939220014) (lf 3825377289) (lf 3825377289)) (node (lf 141300197728417) (lf 954875276826345530) (lf 141300197728417) (lf 141300197728417)) (node (lf 942147) (lf 104465014456362) (lf 942147) (lf 942147)) (lf 68727732084845)) (node (node (lf 127005875298439) (lf 954875284275494988) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 9150539935839179931724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 1153049059096592422) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 11289668611578869858322) (lf 1080977171810222158) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 1152998479547695112) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 1153049061109858372) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11610988677) (lf 3309941) (lf 11610988677) (lf 11610988677)) (node (lf 2039993) (lf 918834384642457654) (lf 2039993) (lf 2039993)) (node (lf 1826971) (lf 1153051256375050252) (lf 1826971) (lf 1826971)) (lf 16980549845)) (node (node (lf 10403094669) (lf 927848737836482614) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 1135039055815114810) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 882808891795603516) (lf 1876069) (lf 1876069)) (lf 9335178535360133824700)) (node (node (lf 15637880997) (lf 1080987063388209219) (lf 15637880997) (lf 15637880997)) (node (lf 42336231399437) (lf 9298167936022699835476) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 1153022671488221232) (lf 16712016073) (lf 16712016073)) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 16443138197) (lf 918834384642424878) (lf 16443138197) (lf 16443138197)) (node (lf 974937) (lf 1098966279136378888) (lf 974937) (lf 974937)) (lf 132507192107217)) (node (node (lf 13825597574) (lf 3539325) (lf 13825597574) (lf 13825597574)) (node (lf 12953559213) (lf 9298059833138968330294) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1153018271159943182) (lf 15101305037) (lf 15101305037)) (lf 66528440393833)) (node (node (lf 2342926) (lf 123158389325882) (lf 2342926) (lf 2342926)) (node (lf 13893181639) (lf 8855365002464456196160) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 140753058922600) (lf 15906676933) (lf 15906676933)) (lf 141303419248833)) (node (node (lf 10994736874783047434250) (lf 112161729380398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301325) (lf 116012436537358) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 1153049059767681072) (lf 16846250155) (lf 16846250155)) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 900825483422728238) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1153029265873731592) (lf 1777753) (lf 1777753)) (lf 9445818464107210014896)) (node (node (lf 12013723795) (lf 105564659540032) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 9298276005921082507318) (lf 1581121) (lf 1581121)) (node (lf 23623114840) (lf 1153051256509267982) (lf 23623114840) (lf 23623114840)) (lf 9445854497302812360888)) (node (node (lf 1315106069256880132) (lf 1080969474624847936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147973) (lf 7822347338732888768584) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1153029267752779812) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 103915728511117) (lf 1135007173199233078) (lf 103915728511117) (lf 103915728511117)) (node (lf 1504262753983479822) (lf 950362886877184042) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104127639725) (lf 114361961513020) (lf 139104127639725) (lf 139104127639725)) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 954873083708735560) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 127557510348904) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211023) (lf 17181573310) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3211631) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 1008922871206674478) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 936845488911941644) (lf 680011) (lf 680011)) (lf 13724936103172250566740)) (node (node (lf 153937533927444) (lf 112163272884270) (lf 153937533927444) (lf 153937533927444)) (node (lf 9445602264933595545776) (lf 1135019264605519930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 882802294725836848) (lf 1990885) (lf 1990885)) (lf 14020088513050675216444)) (node (node (lf 11208532105) (lf 1135019269370642508) (lf 11208532105) (lf 11208532105)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 8707709972986590625834) (lf 16175145191) (lf 16175145191)) (lf 3178773))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1080980470345105492) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7231763262812585050120) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1062977069367787624) (lf 1974385) (lf 1974385))) (node (node (lf 122891) (lf 3424633) (lf 122891) (lf 122891)) (node (lf 67624059232307) (lf 1080963973643714614) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056395) (lf 846764700405825550) (lf 2056395) (lf 2056395)) (lf 8121147447)) (node (node (lf 14832378005) (lf 1008913531129298998) (lf 14832378005) (lf 14832378005)) (node (lf 125908377215173) (lf 8265042170506912530496) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 140750106132540) (lf 7047258149) (lf 7047258149)) (lf 25636585582)) (node (node (lf 15637815433) (lf 1117024657037197347) (lf 15637815433) (lf 15637815433)) (node (lf 12249124504285601153092) (lf 9150666047623862812768) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742795) (lf 1153024870511509552) (lf 7315742795) (lf 7315742795)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 12416491669) (lf 1080963973643681838) (lf 12416491669) (lf 12416491669)) (node (lf 1540295949653000262) (lf 936839991085285384) (lf 1540295949653000262) (lf 1540295949653000262)) (lf 141303419363537)) (node (node (lf 3288457225) (lf 3441023) (lf 3288457225) (lf 3288457225)) (node (lf 139101174472877) (lf 9150503894947532996662) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353237) (lf 1153024868229808142) (lf 16980353237) (lf 16980353237)) (lf 66528305946681)) (node (node (lf 303139) (lf 136347495456826) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 8855392024062220468288) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1099009161700474990) (lf 15369543845) (lf 15369543845)) (lf 1157563658807279808)) (node (node (lf 1053936882281627786) (lf 131952938975278) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 103364831109180) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 114361961431090) (lf 62129722712141) (lf 62129722712141)) (lf 3178801))) (node (node (node (lf 73733) (lf 3228003) (lf 73733) (lf 73733)) (node (lf 11437512781245968695334) (lf 1080969471201902638) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 729173) (lf 1098992667415445512) (lf 729173) (lf 729173)) (lf 8255348851)) (node (node (lf 5704425491) (lf 116559776604244) (lf 5704425491) (lf 5704425491)) (node (lf 175926222979120) (lf 954868679756480570) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345441441) (lf 1062937482922655764) (lf 141302345441441) (lf 141302345441441)) (lf 9445854496202495295672)) (node (node (lf 11611185285) (lf 1135014321366990912) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013061) (lf 9298086864632337252424) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 1153051257985663012) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 6936768500368374268044) (lf 113261241024570) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1044951123436044330) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 8707746011679214305340) (lf 139104396091597) (lf 139104396091597)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 7583834161) (lf 1135017068803883080) (lf 7583834161) (lf 7583834161)) (node (lf 1008921229322191048) (lf 17181597886) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449960495) (lf 1071986466437841004) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058732695606) (lf 1080987063388209198) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 614427) (lf 1153024868095590412) (lf 614427) (lf 614427)) (lf 16443662549)) (node (node (lf 221195) (lf 123151745310766) (lf 221195) (lf 221195)) (node (lf 614467) (lf 1008922871206674490) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 140749300826160) (lf 1990887) (lf 1990887)) (lf 141304224768237)) (node (node (lf 15637815463) (lf 1080977173353726030) (lf 15637815463) (lf 15637815463)) (node (lf 13893214411) (lf 8855446074954330406990) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 936856486041649194) (lf 136905372803301) (lf 136905372803301)) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 12685090995) (lf 1117015864433901664) (lf 12685090995) (lf 12685090995)) (node (lf 102762974726248130400632852) (lf 738678308946083848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 140753864622196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 385039) (lf 3187075) (lf 385039) (lf 385039)) (node (lf 11585104750433446215706) (lf 7527136373262611120182) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1810525) (lf 1071944681774759950) (lf 1810525) (lf 1810525)) (lf 974903)) (node (node (lf 990879889287708812) (lf 109955995090979) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412634141899923931268) (lf 7600977398250670227520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 129755124072556) (lf 7852564549) (lf 7852564549)) (lf 141304224751841)) (node (node (lf 1044931881714614408) (lf 1135039058432458864) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249124504285601103884) (lf 950352988990685192) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7181262891) (lf 1071961176730878000) (lf 7181262891) (lf 7181262891)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 16443220133) (lf 109955995090990) (lf 16443220133) (lf 16443220133)) (node (lf 1777815) (lf 936846588155150344) (lf 1777815) (lf 1777815)) (lf 132507057856721)) (node (node (lf 1225005487863463944) (lf 11543101475) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 2072765) (lf 9298086854736732602422) (lf 2072765) (lf 2072765)) (node (lf 2072797) (lf 936856484162600974) (lf 2072797) (lf 2072797)) (lf 13872496543862660726840)) (node (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 936845490522554404) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 97318390292621) (lf 864791195556511798) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 116011631378500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 936852088934596664) (lf 68727060930637) (lf 68727060930637)) (lf 3195187))) (node (node (node (lf 109960357789828) (lf 3178857) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 1008916274136809518) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 720654015100207116) (lf 8120901705) (lf 8120901705)) (lf 16443662515)) (node (node (lf 14295408787) (lf 131952938975267) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744829) (lf 1135012667535654970) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397716005191840) (lf 936856484565254164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1007731)) (node (node (lf 56628540203047) (lf 1008916280780783688) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 9150593976835685220424) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1153018272770555942) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765)) (node (node (lf 8707709974640019669132) (lf 136350985551930) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 140751649718314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 8707908141265799938108) (lf 130307497500845) (lf 130307497500845)) (lf 3195197)))) (node (node (node (node (lf 1335435) (lf 3375433) (lf 1335435) (lf 1335435)) (node (lf 132504104607917) (lf 1117004869317623884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 140753327775852) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090831) (lf 1044949475913433156) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5167489029) (lf 3506545) (lf 5167489029) (lf 5167489029)) (node (lf 136902151184567) (lf 1135039055815114798) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 1044949472155336716) (lf 1810635) (lf 1810635)) (lf 16712114405)) (node (node (lf 1269899) (lf 138551552344110) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1080987063388209210) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 104465953980472) (lf 1925283) (lf 1925283)) (lf 9445872513900345131228)) (node (node (lf 12416589989) (lf 1080980471888609364) (lf 12416589989) (lf 12416589989)) (node (lf 13893197963) (lf 9298239990318203011150) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1153049059365027882) (lf 15638241481) (lf 15638241481)) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3490127) (lf 11074084997) (lf 11074084997)) (node (lf 12685041829) (lf 1135043457082949752) (lf 12685041829) (lf 12685041829)) (node (lf 9003002018649834406036) (lf 882793497022201864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138928) (lf 1153052362329145452) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9597698182) (lf 3416479) (lf 9597698182) (lf 9597698182)) (node (lf 173727132655674) (lf 9298023804341949300790) (lf 173727132655674) (lf 173727132655674)) (node (lf 6241820749) (lf 936842190511226894) (lf 6241820749) (lf 6241820749)) (lf 16577880247)) (node (node (lf 990895282853150860) (lf 112161125400634) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 5302198343) (lf 9150503900445091135552) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 140750643003460) (lf 16443580645) (lf 16443580645)) (lf 141304224555201)) (node (node (lf 1400875) (lf 100067101294638) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 140751649439752) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 1044949474571255856) (lf 15906726059) (lf 15906726059)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520901268) (lf 123151745237038) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2023623) (lf 1153024867827154952) (lf 2023623) (lf 2023623)) (lf 132507057660081)) (node (node (lf 1204243) (lf 107214598930486) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 9150593966940080570422) (lf 12886466742) (lf 12886466742)) (node (lf 193520556802136) (lf 1071971070053826574) (lf 193520556802136) (lf 193520556802136)) (lf 141303956283625)) (node (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 9298276011418640646208) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927751) (lf 1153024869706203172) (lf 7449927751) (lf 7449927751)) (lf 3252619)) (node (node (lf 130303739125901) (lf 954863188104085558) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 950352991003951142) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 1153029269094957112) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359031))) (node (node (node (lf 5033271307) (lf 3309929) (lf 5033271307) (lf 5033271307)) (node (lf 135802505322675) (lf 954875276826345518) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 738678309214519308) (lf 14564368585) (lf 14564368585)) (lf 2007157)) (node (node (lf 14295408773) (lf 136350985904248) (lf 14295408773) (lf 14295408773)) (node (lf 141300197744801) (lf 1080973869248479290) (lf 141300197744801) (lf 141300197744801)) (node (lf 876645) (lf 104464611803172) (lf 876645) (lf 876645)) (lf 16980599027)) (node (node (lf 10847144912192639614982) (lf 1117002671837872200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 9298276015816687157320) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 114361961332774) (lf 62129454227529) (lf 62129454227529)) (lf 3293453)) (node (node (lf 61026184060971) (lf 927847087897952320) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 116011228954684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1153051259596275772) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p30231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ec3b1c5bb0b7a12d23acc5b90c4919be743827b18c1061e2928025030e149401286c10a0f040c14544df8b7231aa220c7bd11721f1a000c18b0001073e2df81ce844f03841134001800231821c5c7630fb507860ab81ca833f01f415f81c31d7a1fd2000c00118de110412b8c5b18d6078462885b1189e05447598c35033e31640d1824518d2315c2ad80e104ce0aac11387d70fb21d6c3af87bd0f9205ec75681c883c300046378c4f02a23acc61a81e1033e31640ab81a3048a31a462b80e104ce072c03c8093011a30c46128055005e0e2c3de875b0eb21f5c00485070455110663881e109bd000662780010882068c63445db9d7a1dda220c1e11d6a315c630823f18b611043848c6b18e2137e17e85da8883067c62c855b0d9a14ac7598c350f22161c1a8880d0d1e22843ab819f18b21b342958eb3186a156c3c8858706a2203434788a50ec6204c2c182690cfe21f4025844118c9012e18c804b0a9e0cda220ceb3186a0d4440681e1033e3164366852b0cfe2ee45dd8313063e00dc1ac83530652113c424884b0eea1dbc42e88cf0882228c3378c6b0752137c5198c710e6e28b2337c86b0c5e156c29581510a9217fc2d585090cde1cb2451c1e1146111062218441096e133c262848109c22eca43eceb3186a0e8c43e8c65062600dc194487d98c23acc5dd83190096153c19c84cd087e120423e862f18e20bf43a8480d885e10c463287958632012c2a783388f2307840cf8c590d9a14ac75a8c571d6630d443c875b0fee2214451868f0d1210bc218850518ca0c64025854f06760e8c11f87910bc231aa3c8cc5b058a0b9c63885db8cba088a000cc4f1d6a315c7598c3503c2067c62c81a318d214ac366855b000210bc2188c650632012c2a7833b06720e8c1a8823f0b0e316c43c887d0eb61d8c44287eb18e23afc317865d0ca231ac63687090b5a176a000cc4f034631a42ad819f18b21b34295867f1d6630d45dd879518ca0c64025854f0002160c2c3862f06a20ce419b84cd087e120423e8791052e1f9c3ad88a30d1e1c146388c4106161d4a3c8c62f05ce1d44638400182a221dc43c87570eb61eec3c8838b000220323cac1a318d2156c0cf8c590d9a14ac0a88eb3186a00dc3ca862f0b0621dc43c87570eb61eec3c8838b101b001407947959d6630d401b81a318d2156c0f0819f18b21b3429581510f2a1d5c3dd817b1d7e1f9c3ad88a3101a1a3a75fcc59052e0b9c111480d83c23ad462b8705101a31ac3848e85847e316a406c5490bfa16e42df8e848f2b0c4c295880d10ee228419485830d1e0e8c2eb87050c0231aa3b3c7670f293af645b87c49d6b07840cf8c5904ce05443388eb3186a038411587d50eae21dc3f281a318d214ac366855b052e160c173862f04453ace0f0819f18b23ad463585490316068c12a824304b2313c6348c5b18ae31bc0a8855b04ce14ac3388eb30e0a31c432e85fd0b7216fc6368c51040e0aac0bd82291d771ef445c87d69d6719c40aa819f1d66316275ac19f18b20954121825918b6315c637870902aa19c42988eb38316068c6278c6904ce1b3434488a10eae1eec3ea838b07bb001411543d787ba127c1eb4e9f9ce604f20f0ce9f18ca153c0f28c6b03c2316c0f18c2503aa31440b7807d0b623acc61a8eb518ae0914637853118de1c2461a802f00fa16c45dd8ebb0bc20284444877f90b61dfa75dc31907460cdc19d8eb988fe3ade268843e9d6b00bc18c807d02a60aac07081c90f8a1d5c3bb878f014203cc1d1842f06753ace2d88153049e090c12c8c5918ae31bc15585310e1219c40e487c50f921d5c3af87f511421f641608689052208a274fc1e3184a0754628807d03ca31ac2d8815303c2316c29983ad00663acc62b82ab03923a7c3e24eb380660c4c1218245186a31bc21880a106523ac63bd88119152204274fc7571d3d3abe03e80a09d5b081c6368ead0ca231c2756cc6100fa30940f182231d570bec6204ea9910e3a9e45487b29d4b018c05f4ea38a6a00d40b34ea18b9202640e84e9f8eee0282437c75f10de142274ec5c5039d3a6e2aa85828c0b131423e84f48c03180428686049d33054c02a820502f93a5e3c080c791961e8a062c0c5002a031a74ac0530ab605f2749c5a9034614f40fb4e9185a605bc07c82629d1f19dc29f86a89d1b024c2df81d29d170bbc45788b110053a2615589c0904b22744124e87989e314c0fd8c509d0b31441038c6c9d0708545024e8189b2109c23e84649cff1364242874109ed39a626c8403072e0fe21bac4db1cd10d9e1ba836708c939f611a851b03a539ee73b86228717156c0bf43858716114c1c24e79863210e42a5833a9cef170c2e084b49ceb0e7425a85c107fd39ce08e811f004939c642f858b917e210a2c4c58b09fa1622737c38f076120fe0ab815903711dc63b8883e9cdb136c1a3839708020fe2735c4d9080e39a61a383fc9ccf0d1c26c840707f1399626c840d098e13ca315c5c503a518a631585150c51398e26b82d9027d39863d188cb0f2d397e08c86f9028a39763968e5b8f56219c4694e598d82149272bc5b10bb939562aa85b50c39394e29f85a89ca3179c2fa85249c9f11ec14986d49c9b11a4725c4b909c539266368c6b0c66314a723c47509cd391625d808f88ea137a045c08b011e12d2721c14f02c9) (ReplayFast.packedGroup 6 0xbe2282c15d0a2a146c0c48017046912de0ae8015003a062428b82348453314c0ae8c4f0452080474382031d6908a611488b70f5e000462583dd047a31ba013c5450002312c0138039006a00c46328c35184a0c6421c8ecc87bb053c29c81628453313c11482f998c20be463842f78b5a1772114c7c50f7605740008c4b029e099411481790a021584001805518da30c40e3888b18a10b060e98c50847f18bc2fd42298002312c0a7826504ea05ec62741e1806207160a78160838300c40c6c14f0a5e059a017c0491cf100060b481c50a0200bc0c68c5903c231440008c53047e07041148c6104ca19bc62b868d18b60ba425b423f805e078462881c50b6a31b42b885b118d616ac3ed88a3139d0716017819118d2063462c800118a614142aa8c6d047e316c17481c5048a0b04630423f8a0a140c27e802f032231a40c68c5903c231440a9823f04aa095c62b8c3518de038436682f7045209941ee822b0faa1d5c43b88a10c86162217bc02f031a31640c88c6904ae31bc36685050aaa155c63089d10dce0bdc4e18731188223243ba885d0dde1bac23384ef09ce2732377c6bd051e26fa373c6e708aa1bba282c50518b608fc62b875b04520994346c1e118a2054c12a8257186a31bc07086711d921a323adc50518b608fc62b802f032231a40f08c5102a6095412b8c3518de19c4295868d0eae1f1443581c7000e1422346c02f031a31640c88c690d9a14ac43b88a10b0e190e345835110191416017819118d2063462c800118a60ba40e2824518de14ac3668c6104f608a41608c6d0c6a08642c187d109bf22a443d42c1805e09ec114818d18b206446348c6f0d9a055c2b889c313a2062400b82350a3619e43ed86e70e86273a114c02f03c231440008c5302ae08a20e2c00118a600bc0c68c5905d207846288c570556071425b8c60838b05b40008c53005e063462c82e9032231a40f08c5102a607143e287570f9e1fd410c82c10c5e18d431b870518da31ac2dc85fc896f00bc0c881e118a2000462981ff18da27a41ee89f511463b6a1eec02f03c231440008c5303fe31b42b8819118d218dc26f87da845307fc0fe8c6d186215c40cfc063031100be0b4802f03c200047438ede805f07840008e87189e31440a98c59033e00bc62b826702f61ef43ad87c70fae0f7462d82ab045214140e243dd83c231440a98255186a038411586711d9500be630800118b2314c1ee819f03c200047438c4f18a208fc62d824518de00bc63585b10e121d7c346402f800206ec01780918ace16e43218624805f05a40cf80010376150c62c809103c23a1c6278c5118a62eec63685b5096e08fc34687570eee1e3c3e787f504323a24724816b0486091461a8c6f005e3b440558a0109aa0f3c221468d82a61eec3e2817d0006071a25bc00118a60f761748e84834f22e43bc419f82d205ac281800103c23a1c6278c5102a60f740cf8c5b047e095462b8c35034e03840018ed8833f000462785630a0207847438c5102a6067c0e281c70102397a0cfc00118a6316417483dd0376150c627856118da158c2b285030a0213f40f08e8718a2054c5dc87c50f8e1d5c3ad87e50f7a0a5c0bc847b0006113c0d3884b18ae1dbc1218245119e30d4637819f05661cba1eec157000206ec2a18c4f0ac231b42b185530a06140427e8c5903c23a1c628815318a62eec5de82671d8e315c61a823f048a316c63782e9033e0acc15883dd004608cc07485250b7239dc63584b70e121a340e387c50ebf1d5c3fa82c48d1b07846288bb9010e126c42a876d119a1cc21eec00118b206ec627856118da055c1338c5704ca08d428d8ed6833f000462982e903c231440a9819f038a30943e287570fea21dc45082c11dc216e47688e9b0d19069e0f080011d0e313c62881530a02140c2ad81c718d21f1c3e481a70eb61d7c62c87bd0fb2099c1ee81789dcb1f243df8e98812305a40484ee38a361892770c70918d53b1e121824f18ae099c62c4091800207847438edf18b2313c6288153012230c402a8ec718b6095412b823f186a31bc62b80e10ce2099c76cc22b1d7605e2763cedf18b231840008c5305d2270c744ced918811d563aa8008812307846288c6102da0084006808901223b744e18ee118b63a2462b8243048a30d4637813d09a2135476389ca9dc30bd46204edf83c23144124823918b63a2462b4edd85ce0b820f0c00118a63b740b481e09dbb02340498c31019a309276dc66d05fe310276cc2ff18e13b5e6388ed58ace1924312422982a2099c1144e9b8e0a17f4638862f0c8a19546368c690d9a3a6a769c5c709693b46217843118ca3b3e18c8ecd879e0cea765c25718dd0f2e1e583bd09693b263ab87d50455229e45b87d48f4304443b9c7730f410be617c82dc8ecf1a340798767114d3b1616e8c608e431c842508728805f309403e854918b631bc0008c5301da00bc12f82c501421c1406683a318c231c46208c311d8a19542fd4ec5984a30d4017815717762ef428e8ec5085e3b1e218833b18c93b1628e851b05fe03cc06f8235029a09f413f84cb09de3a7c761c06508c93b0618c833a9d7f204c452c89111493ad66368c311117024c315476b8ed6222a759c8b70f753ab644185de9147191463847bf8ebe1efa43ac5090ed621d243ec5b103891f6e31786248f23)) (q (ReplayFast.packedGroup 6 0x44417c86d69eef131c20183d29eeb3bbc0884f738d1a0bba7b8cea113c53dbe3ff82ec9edb1c0437f85249ed7128c7b4c4b30e4d208e45888229ea313247a84f6789b2132439d84f69193232c464872c9d431af434d8ea09ecb1be43fd4c35986a111c79c46138c26270a7b1c47318693b3635786d6886b108c21a443b88763b3419785fe9ec30cfc1b04f5f817227fa77bc4811ded3d76190835c9eb739b44ff4f598c22270a3b2c00910b61d9274ec15b1d393d5e21180ed086d3d5605b89c29ea720943ce484790ce211a3c4c80b0f1120de46588369e9f1ab47a741cf82b6073a7a8c73b1e293d3e308863f0e623d3640a88949e973c843ff4f499dde200a77bc4271ded3b362138ecc8cdf109c337489b913a226a7a3c45708c61ba22c6c6bb0b1a1b9277bc6991ded1f7e3ef88cb1e8b1ffc1774f4388120dd23e6c89d0f9922f637a86ad1e710a1614288bc9d8f084405b8ec705d93c963e788008f573c9436a47a3816e1e8c0a388cb0f56217443384e311a6122c3964edf81fe3b7a143c46108be0a1a7a0c4b107b53cfe25e86f31e111e8e3d188c91e7b050c24c872c850b22fc45642838506118c1424f3b8d5a1be479cce5d02853cde2118685086d3cd6353843e9e670af41754f3182861bbe37782ee9e5f0fc40624f2d8d1a0bb2795c6ad0df21cb2794c2950d5a1b52793c6310e193c962c588ac9d73109c75c47ef917e1fba791c423064210ca790c8cb0fbd3c7e43084e69e3b043c78c87969e37205445548499196212422748a191420bba75bc4271d6d3c6646587a311923c5e0a184990ff53c5626c8413090613ca404c80b10113c4e10882ee9e23135c16b81389e1f234441ec89d10793c3603881109e171a9c26787229e131cb4422c84509c53c1e39f84c909ed3c1623b85810dad3c0e03883608b2f16342cb8f018dfe1c8a77fc6bd0dd13bf637987fa8bc7131c20884f28b2f165c2f185248e3f01c408645e38bc61c0438f4efb8de63b8677081429df311c42704ef7899e10fa5decbbd011d1eb640587ac9deb12cc3914ef384da1f8645887e09de32184777c8b10f353bb62eb8e409dd71aec35c85249dd3132c7684ee785d604645dc87fe9dc3396c3fd4edf81ee00923abc75702853b6e45f88bd0e213b6624684e28faf1f5c3fd468d8d1a232276bc11918693a26744814291171eac44582ec9da3109c21f4ecd865610ea765c4bd1d9321742724ec7900e1db40a24ec59a3e0ba46864eb5884e10ea755c4d71d35219643388649d430a743744e9b85ae1c8a744ce61021d3a1e26487229d0b0a3c1774e798af2392614686ec98df21e42c34c6d80e20d7a634c6910d3e149262cc6f5057a1c3a627c6110e5d30d62718bbd90ba2ee646587a30285228e067814691432194445c867100d210e24385a10dd91dde3bb88428f8b136424287c490f71bcc72687fb108b217440ac8cb1191203626985ef0e491fee35b872c8f8b052c3e247d98e5a1f5e46488cb0ffe0baa3eac85f09c51d7e26c875e8fa30d1c1c447cf917e22f23e3c11902851f16265874509ed1eee1b187b3908622fc410479f916221123c7c42308d210dc3bcce711c991dde45f88cc8eeb210c45f87988ebf12143af476f8172036a3b6c8670f551d7e264873709ed1d6e432886711691d5e17586ef8f461a3646587fe8d031bcc387460589b218120b2c03902c919be266832b0879190e14a847b02211626379872e8aeb0e7c7334573811a3a722b6c5750ae6119225bc5c50c490be645a819f90ce1e7a013c53d0bfd001e00082f9000e06cc01387af116e1f1417c800702ba0004625814f18c209ec28284b7033e074c6188c51041231b476b81bc833f06f42b6819e89ff025c25a43dd8b7e07321e8c5b903ed08262da82090102071a11ac15d0469081617982dc804f0004625814f004d058602a8205029e05840be84fd0a02058c0e882c082c3053c3dd87bd116e22e43d787c702c613fc160402782c60f740b0853518de009c63543cd80c211921dfc8910ff50cee3d888b90fcd0be66308eab05c10b060408205038d09ce35e8229890e169c375418982ba09ec11a8e7d0a2e00540c441d19d7a1eba0b3c85b102903a675987ae81bf1ecc45487f9058500761df83d10969001e11e8c6f047630d411b8c5b045205742c48007003a08d41398c60803b0004625814f0a7200d40b387b511221e4c0ae80df01d208bc0798023001e00745dd8bbd085e10c463281d1058231420e8c1d703a23a8428685c706760f3425a42c1886231940008c4b029e14e401a81670f6622a43fc88870582151c6358709058a0b9c76242c1886231942178023001e0004625853906763b441d18c6b0e1216c42f04007984a08ec61a823718b616240008c4b029e08f46378539006a059c3da88910f261ecc454877b0f6222e443c87af116e21ac114815d035a064c14d8c69189e08d42ad800f0046037c079842f08623194160850d0b560cec19c83a306a202842c380070d021422160c43118ca10bc2ad80011896053c29c803502ce1ecc454877b0f6222e443c82c101420e8c19d83350a16151c1a88c6b0b0a1c2431782f88b130a8c1188ec4858301e403e82c083a3075c0e842f98002312c0a7803502ce1ecc454888705ee189463642f78c620bda13ac31308620c9a114c22904ea) (ReplayFast.packedGroup 6 0x27fc19e8e688fef117c35e8e6913ae27fc05c8fda8adf2824260846f140a239447485a7107201ac03a80731ce61fdc3cb87990f3a20542c587851dfa275c15086bd04e615bc33f80ad0866035418f809b1fbd1fde50284c1107201ac37986c508de044480588410f3e031c40a88c11dfa1fda805ca05098220e4035846f021a03c4088828d0b4e0d441d186f30d8a15bc0568fdb13ae0a5c13987e70cfe051c40784330f4a0c943e790098ba61c327edcfd90ff515be5028e6d13fe183c05c8cdf178e39dc31186bb0ade3f6c37550078de61b14260846f10ba217c43080c7102a1f3c7778efd02221fde4eb8273052e19fc3f3870f02861fdc08c82be9073169c237842307120cf41a389ff0c1e02e41f488391076162c40e8e750d6e0a844eb4fed897223944748fed0b2d3ea62c08fa8a00b3bdc801c0ed0219400601d80ab002a01da7d4c36306c20c7c226810d0da203b47d44fff8d5a1cb21f9ce7707e60e82766c2931d993ff61a383f89ff711fc3944ff98c260f9a7fbc7510e413fd616b87269fe71bcc3864fbd867a0d1c7de4463890e118423183810dd6152c7604ff187360f527f7c29302213fb61468f8e9fd70cfc1f24f878b06213c43c4e75890e39d41c4831f08be3e1c2194fbd9f7a27fa7f4c42f13fa27ec03883211fba38847f3c04106693f96056805901aa01dc04d8fe380823f7a7f0c21513853f7e1ea83d7073217f42ce85450dd522de21784d5063e22dc0208433025604c419c867f0a9e098a7eec9c3044621ac6294fdb8cfe0e0418f8432910b040c4424fd991a63f5e3b681469fab12143a084f29fa7121439b84f29fa312e43428e719c9a39c42194fcf889a0d7a3eac4350b161f527e6c6ad1f971bcc3964fc98bae18f27e3c9fd1412281430085d718853f1608981429f8708bc0754fc18a960cda7dfc39707ed0d56357846f08461a142608e4f115622b4424858b06aa10ca7dec38f07c93eee25c868509c239c421b4fb98f660d7a7dbc4430096098a7dac3af0b9a1c827d9c2af0ff93ec675381c49f5f1d944284f598eda234c7ac87309f5b150419b4fab8eea0432283c1810a0d3e962c0836286bb212c1ae8fa5063e3ea633f84429f4f1a147274f1f82223bbc78f4fa58b021b627d1c0c710ba139a1aec823109616041ae844d0dad3e861c783e29ec7026c1d84ed78c221cc2751c38d0b9a0f62741c10d0eea10d273ec7550fc939d62d3838491971bcc62748bf82da05ac76048b7863e27ec45b835f07b20cfc1cb89fe917b1af437548b9868e0e0245bc9fb063e01042a3835f066e0cf419f83bd07f227fa458c67f0e1922be19e844d067e1cac4ff860707f922a601e804108792276081889380be1192448c4c509e5223633f85cd0e19221608080248877109c21d45978e6a165a440c119117921f608c8f6290e711d476b478f89721e3a438c4db1ce921b60ae8e7c82cb14ec0b242f78a520bda1eec15b07b90b060a882c090d70844741422782aa089a433c15310f9202e0a78ea282f305440bc422b82aa08aa116c155045905f60a8817c82f705440bd41c782a6071a0e1c153038507260a981c8864b0c4c192432786260c9a194c3130651058e0a78162886f108c21b4433884610ca071c80b01c5206e433881a8f0f219c3c3475d91521d723f4c8a90fd1213e45c884e901f22e440747f791721fda3d8c8b90f61216e45c8884906722744194785913a1e1240ec8b11039212e45888ae905722fc4154769917e1da2417c8bf105d1ff6465884a8f171ff43c548598ffa224a42bc7fd1101205e3fe8816872b216c1ca434590b60d123f5c8910fd51e4e448879290a722dc4294755916e1d5242ac8b711191426438850890a721ac284485190e61422427c86d0a11126e42c849a909b215c24d484b90a6126a415c8550935113e426844e90532144227481d9096113a40dc84f089d0e564158394903320a41ca434590360d123c6c81906891e2e40e834481c71e3407147698f16038a004c76900111d863b080088ebb1d740044f9f8d5a3c1e37c81191e713a362ad817f82a205fa727c6af1c9d315e26c8f068413054c1044273854209ca2b9c15b0ae5312e0ad8e8c8c57056c315433386320cca19cc319067119f6215867c81d710b407541cb82b6072a27cc4d909f113de26c84f689eb136427a44f389b213ca221c427088510f6213843c87430c741d0433586320cd219bc319066d0fe626d83f889f7136427d41d382b6074a0e6c15b03990fee26d83fa87ef136c1fb43fd89b60ff21ffc4db07fd00060008c4a800f001c62b4f8389063e0a732c4831cc93e7600680c09f37121c2d086ea9f3312f4271459789ae1a6c16b85970dcd3e5e500843f8902134421380fd087d3e56190835e9f27175c7194f918282125c1f2443f8d4210fa7c7c4750f3604423d0c4750f4239327c6c39707b11e6e3cd88b110c2023a3d0c7a110d1163639a84d70d360b5c2c687230bd63db27c5cf1b0da93cd63428a01084e3cd27bec2bb1efa1c3a79ac4d10cfe03f421f472989a2109c07e8f348bd717ac35287289f13136c1a384649f0f19fc3754f8580d60c7c1c14f8389b2131c20684f49f031364303860f13fe0d1c20383f7093e13d27bfc4d9090e1d0420984fa9efb1bd44f4483590ce20d27bdc8471189178e26c85e29ef3))) (q (q (ReplayFast.packedGroup 6 0xfcc5028219021a03b407780f1200e27ec0418f550946135409a90011f8d020e06384c10846239c47182bb1efa1a0c343843113d20d8c1af86f5023215f41a087fd0e22050404185af1f5d3d5610c8fc5027139f614b80af016639f23b0cf5501a90fce1f98a030996282410c807113f63e0c30087609eeb094c12681388ec3086424184f5080e27fc5028f8313fa175c30786138c5235221f9ca090982086426e84e110c2212c1f98a070ea63eec7d3810713ae0a6c69143f38982138442f87cf105e21740638a05054e01c44fd85a7090e01bc03683f300d602e472e80cb13fe27f41a385d7070e0c7c1db43f391ce238c80581410dd6126408c8115022e19fc38782bf06eb0efc3b0421984320dd41f98a010fa6184c50147739eea118a1f9c77313f611e403883f306ea1f4c5018411081627f44ff83210f3f0cfc05c835f1046118a10cca090ee627ec23c807107e60dd410c8a0109a21f4c50184ed081627fc19f80b908c6208c777835f021a0c7c2b7c0ed087908662608219140e1a142b7877313f611e41f983750822102c4fe89ff06420cfc05c84330f3e118a10cc2190adf1f4c501421987e6168c211877313f611e410c837509da102c2f589ff0d560cfc05c856e8fa713740a646c1895e0f6a2bbc1830d8215da3b9c3f306ea104c0a644e98d7a1bb210cc37509e2053205ac04100ed02c606a80dd016a02c405d82190eca1f4a1f9c4e914020fcc1ba814d0c2713b439444e98c2627f42748a0708f60dd40a68a050ee627fc20389fb00e20c842c08363103e209e06387c713d11dce4fe84bf08460e3c05c89e9023205043d286f9105513a630983f306ea053427684f109d21dcc5008ef70d3204b475a8fe90e451dce30989fd029a12fc7cb89fb06421dcc3558f0713d11dce038846f06ea13b427885eb0af20d8c3d988270cfe1dcc374828d02213e5e30989fd06ea0534502840713fe0e3c05c860f201d184e1ba814d140a103420189fb13fe01c423c833f0c26281c2c08f968c270dd40a6840d13f6100c4ff833f08f201c41f984f10172118c4118eef06c204442bc828d0d361b9a1f9c375029a13b427884e9140a28241f989fb00e2184c5038581202627fc20189fd0c02175c71c8c73035e400460e8dc9194e280406688a919ce405602c8076a0270fcc4fd807108f2184c5038a05202316047fcc33f1f2f0d8440f80c7106e3cd27c8c6f31d071ab47414f3581723e4260fc81d119d184e1f98a0906ea05342788a050c2627fc20189fd0c02175c4fe89fb00e231cc7cb8c1d885e0c847f38e288c270fcc4fd847900e228241ba814d09da13c419f80b908c6402c4118eef06c239e408843f394120dd40a6840d0c0240445038a0506ea053420689fd0bae13c460e840713fe0e3c26184ed09d2136405c8f350c260fcc378870d117620dc7fc4613822605044f487a50dea20aa1f9c9ff0172339c60f84b5012a0fcc3098e3ea023169c1ba814d080e27fc50484ed09e202e480585eaa01f051c1f3900d907a1ea2805c6bd13ae3fc63798fda9fd31c0439085470bfd3d5e33f8f569fc3173404d83b69f873f8431f4e838c1e1caa406c45f0dd917ae15386ec86eb05341ba8fc30e762244500880d13fa12fc7a889fb064201c42648fd3140e11ec74189fb140227f419080710e0a239c47180ef01e20b5c2f5833318ca37b480082c5193a1fe404e8ea70eba07140278d6502d601da406c14d06ea3f0c39d889109923d442f782d7101a17ac25783d91fcb0f4c02383389fc70e6429246bf8d7e08c433e4fdf892a1caa7e1ca05029a3f0c1ba4fdd811602aa7e1c4c91fa6281c3568f551ca53d6e23e87289eb31ab4038847b0b02108c72980ad017227fc734833d089e20941b04e5d815a02e47ad4e539eb2051a448c47d112133862d685290b0a177c45bc85b10f10dd60a68375116e282260cc6f311831ab439548b789963f5450386f30d5a270c457c0b71cba051a44ec7fb1e36393a41dc03d00ed0dd60a68375140211f4448874b06ea3e5a3fbc77311a90dd6504814d140a0dd43fb89fd0c02175c3a58e328fef28245038685098211bc21784cb140a1fdc4fd80710b023f743d9831f0ee220ec02c80c100ee0e5c44bc03b07a920ee5028a0713f616047aa8ce119b614fc72988398a2e1aa23d9c3630f6610ca3fbc74b1cc91f960808fc28ee302947f8457581263a722b7c81d08c71e9c41d8f9085f33fbc17c8e4e86eb2824260842f029a281426c84850de615bc4fe86010bae3fa460c85a7107201d41ba80ad1fb6275c15086bd04e6118c33f84650e1a3ef43b888c486eb27f466e80b913fe0d1c73383750aea0e041c6860701560c7c65083af019a20bc44b863c8adf05342658485141213642b789fb00e23f743f287970f3a20543c28efd13ae0a8435e8fe5029a132c2428a0909b215bc3f28797102a3bf44eb86bd05421e743c288250f321f3c2c589fb00e23f7437984c108de281445788b706c23f7c2bc809b0dd6037433f86370e191f964fd80711fba282424286f308de044414687e5015a01647ed807713ae00ec02086bd1fbd1f964fd807108de043407880ef02220a347ee8a09090a1bcc362842309b2239c47187f71182275c14b87e5113a01dc01d8fe2913b013c44e8755015e2f1a460c7fb0d6e3f6c46780b9103a) (ReplayFast.packedGroup 6 0x278431786f31dfa3bec7ed88cd092e02b405c882f144a39b43008a1b0bae0ed40668db484df3fa4137855e90a303540a0809b022604f23c6c0ad017239b44ee471391fa0dd450f8dd7028d182e1c3838100e601d43c643758bae1c4c3868499092a1bd40a083b5057e01ec05983748abf393442e80c710be0d447f6426f9c9a217440a842301063fa4151867f0d0a1a0c343826f10f6279446c88dd052e169c3f386eb0de61aac424872b0abe182442743439c9a217406388371baa218c44d885f0b1620bc260806b00de041c21a831f07060d0c50f85d711d219021a1c90111fa0d441d18401064a28a40b380b91e6a0d0c0a08851092e182c1f3478d91fe240c26a84011d3e1e345144ff791fe240c76084d5060e0e240398e9f013603546ebc0ad017239b4514430789aa0f14200813d060e28a24ffc06b020e27fa6eac33d068e3cd4514478d813602e406a430782263dea137c6870d061a1433f8e4d10c6226c4308eef06160c1c211878d13ca043c218826f0af237543848641042a27426eacdd506e2375a137c8611dde043c076826302da05ac088806b10ba20dc063826f089a3cd45148347070e0e242008ec08f1b2184777885d102a0c2c18383510b4e1bac355826f11b22374379872b0c1e1824306884f02222124036878c84df2184777885d1e42043c08880ed00d6097c0dd822502e609ba143c1bd070e09141434fed8de61f1c387c7cf0b16130421984370e1e1c3401b82bf0bae174c3fc881106493fa62378475145923a606880cf11d20ed27e3ce43102f205c3dc4fc38b461b9a7dec547066d3eee05c8fea9f6b0e6c1ed4fab91ce04f27d4c34707ed3e5e462886509c93e0602383349eff12c41ec4f7d8a960ce27bdc0b902893d7e19f8fa09eb312e423483210fa93d5619c854707b13cee26b8ead9e220b5c7b44e8f9ce604e273ac33f1e69394e36087269413214c7564a0782320512501c59d0a49280612d8e8f04c527fe21a831f070d27f62708f1910b927ee34d86ea93d3183c4e1c3e711d3125c0a048e58b4e0e22309c60f0e5611341f4457d8b7217fa10cc05d0369020e10c808309ae270c30988e51ea21cec4fd84f709f201c423e8411081628044fe89ff097e0c8419f838f0afa0d7c33f8821105e0b5c7da48e591d2281c47281131e7627a2472c8e501fa020c10c8f1091d310fc472ca031402239450384b910fa27a2472c8e50106270c309848713f601c47f648e5897227a4472887d140d239604189c30c262394474858c940b12bc39349c3843211d423d8a030ebe281a309c613138611f439480829387280450282190106184c3af8a07141227ec2c080711386044c72989fd06420d8c5dc881e9ca728147298612938728143098a0913f601c410c80830ebe281c2c089c30f76394c4fe47bb864212fc3dd84349ca70864041875f140e28247ac89fa94130864041875f140e135c24184f5080e28244ff4d418172397a504c6ad0172394a309ca050106135c5018613087e281c27388611096208c7778a0913f601c47d44a098c263fec04146138c2628024ebc6070e55184e50184b909c22184777885d018e184c4fd8071021a3f144e1c083043203b47884613940612e4270885d018e3f145028a030972138442e881510be162c4e189d70c26106c1a38083140e0b5c431889b10c23bbc26b82191e2204ec0768043086e02ac1cf808907fe043c30386cd1f85184e4eb808314060b5c25c84e110be162c42e80c709ae08643098f11027603b41e484370cfe3fda4ebc2190ea23502309c1130c25270e041869b04e6275c7b289e891cf011c19b48e388660f8e7bd870c8107282410c8083088a111c237847908ea28044fd8a031f06181472e89fd080e28144ff838f0c1e1bcc1f18f0f0e5521ae05c810d026f3bbc23140838106280421f8136904f208c1b140b1899604ea041ca090162020a2bec411081627f44ff8321067e3ee421940b18162280c10c84cb1cfe04de4138a06816313044e1857d0ec203c407780ed09c2217442f8869018e162c3e7878908663df405889fb064227f426a8fc5026d02c67e2862f0432239c4718139026a127c04d80b101aa27fc05687ed88123ff22bec62f098219fc342868710d6281c4fd85a3054e1b9c3a08a0309c23e3c43d8861052e208c77787ed0afa215c79f86b50b05270e10c807113f639744e18a029cbb104c265848309e9270e260807113f621ac4e18a070b4a01ac2708fd11f762174430831f020e031c41b884b070a1b54204844d1e6a27fa4e1c07113f6169403582191efe121c1538a0309c2217442f88370b1610cc73a831f0812103c1c389ff13fa02e47de486b843219fc3428a071efe09cc501887b13ad020e10c80830e96270c111886b1a2d209e7cf89e88ec33eac21b4137843204e409b8f7d013623143c387608c2739740a043f390460d82041ca090106086426584850de613d41f98a050982184c4fd8f5f01da3d5441381390226050c79c87a50f4e1db422687cf1046234c1b0870d0c621cba413cf7d104e22ea7afc10d0f2e1e64063858b086a0c844fe814708063d7a7aac43113d2046479c8143089a1e9c411835e8c27282450282191f06101c7c089fd0c02175c30940838106280a2bec36308620432041ca090982138442f88611dde208c3e7885d018e)) (q (ReplayFast.packedGroup 6 0x3fa620584f8839f077c0e74fd1843607e27d3c30309ed3dc620884f89de7120c27b4c778d6e3bcc4674c2998ee30a40688cac9e6b15ec1c04f278ed6177a78bcebd038d392e14f86bd1bad38a626985ef07a5377e3e389ec94671a1436a49e7890e16841c049df8f9e1e9247ec00d00ed23c614f8efe91df0854308863e91d301cc01247eb8a7a1c82036c21501b5002643a806d00111f9e2eb83b48eb70fc420e422f8b4e107a0d3c0830296069a0ddd00d07d1069e1178083034e3fa40dd875b11b906ee0dd88e88e273bbc08641bb83761c4c47888ef0fd628ba389c7e709721ce413289f50f8e031c42e8ef91426121c7b841bb9fd21c4c51a89e10d6e23a451b829313e61f1c3d38eef0fc23fbc138806b00e205cc11082a3142216940dd48e991e628d447a87eb854a165a389c71313be1adc78389f08e271c4c72647e78e721a6c1528fc28af7010476041a79fd208bc0d3857b147228dc35686f311d115ee2bd87eb146115ee2bd8a3f0d5a1e8c4e9457b8972108c726885d10be218406387cf1096167c3428fd11f3e1ab434088490da20afc296855906a6161426f87f8860f02e41f441a7834e28cc51684bd10e627c20d3c22f1fd20c1c2bd842311fa28d451c8a1109821bcc03889f30f8e04643d287a70f5220ac2c58eef0f0a043408880f101061d0c14f82650d8a273405b80d500fe0a5c2d187e70dce069c33f8f23014123f625c89e711fa3be24f3c87313d521ee434878901b515ee43d8083084615ec51a8a3913c228443a184c10de61adc15289f30f8e04643d287a70eda20ac2c5881d11a60e3419e833f0e66289430383f70b4610143738a1b0cfe3c8a2bdc4b90af63be442e8f1910e62752183c083045e0c1c14f86bd1bae28bc4f38a349baf1d0c42149e78d7a0a7c243878d0e86393442e88e1818e23644e743079fd20c1c43dca33145a277c3f1c6b71e7d0c1e24380831fd208bc2118307146a28e44f087430b42130437986b7054a27cc42186e70f8e046422f867f0f4a1e9c3b6858b1056207446984330e660c7c1f0838108122892183c22f060e168404187430972121c1548e4b10861b9c42e885f10d2117c33f858b0f9e1e24219831f070e0e040358409081e3c644f389dd13b61bcc05c870d075a0352183ca3d10f6278a117c083029608ba137ce5b0e6108be7f4826f060e08bc50887e311ba020c4f0807105a21c14362829f13e61f1c08c86f90f4a1e9c3f78eef021a0444076869b04be089415a88e1058937562c98f6c845f3fa44ff822f09cd27fe72688fd90ba031c47e49018b3a1b9a183c3071fd228b451c826f142201c44f986f309821f1c08c87a50f4e1db479c87cf10463bbc469844d021a1cbc1af836108623c9a474c8af13990dd610a80b701b50c1e1ba8e4d10ba031c474830691fb050c0a38119016e2702474c0c7102a1f1c46589c08af7276443d8a16845f2174063857a814b097c131822f02d60294012471390ba031c38948e18ff21fa414b48d9816e051a137c26f1fd2236424388dd946e1c3e356870e91b3121c3adc8d90fd61d6c72648d99c8e235e42e80c70b3d204e44089f084df09bc4f987c70df21db44698c4f13991f8e35b870e8f171f8c3f0876d0abf233c78b426f810609bc1518fe901061e2c723885d018e157c2bdc7c713e1157e723885f0b16108c25c8437086603c407783130abe391c42e80c705a2135c34d859f1c8e218442588690f1221741a880ed018e1f1c35688e10af51fae35687a313951e2e041867f0abf391c2af885d018e167c723875b90ba031c35687c70f4627022cfc7c713ed16562ca859f0a4915ee42486d10daa15ec0838851015e02e4059878b00111c4e78c87c713a9157e39c855e8e1f3c1c4f946838a8a16e429245d38eb6393a137c26f145a0dd6723885d102a28cc46589ca84df09bc51c8e4d10ba0d0e06383078f8e27e2137c26f13e627344658e5b0f8d0a1e00680a589aa029474f426f81063fa413782870982393442f858b086e03bc219803706261f3c417885d018e0d441ba42878d0e1a0c342867f1c9a21a43c488611dde217441b80c71fd20a8c31782c911ba0c1a137c26f01063fa4151862f0e92020c17f830b1c9a217c3e7858b04ca13041a886c5068610cc21b86f3063e00dc38685d70ba60c9440987eb052e09cc2d3828700d61e821bac70f028202b405c80b706ea1c4c46c437591ae0dd246cc0b7138d1c4e73689c8868719fc139426f81063fa4151826f0686278438987f78eda234c77e478d8b4e1bb2389c71306a23bf47f688cc8e2719fc342855f146d182e3fb81108687393442f87cf0b1620bc42e80c704de13040418fe905460d444748343086610dc189803701de182c46c837513b61e340a0870f89320464387460b8982393442f858b086e03bc21980370626218442587cf105e21740638fa70e250d0e1648e4d10d21e244308eef10ba20dc063862f0cfe1a143418687060f375447e8343021a03b4218826302d605b41838601143e22fc2eb8e28860f182c0d48c71060e319a305cff70c150d0e726885d018e20dc6ea885f0b1613044ff8579068523f633f8e4d10c23bbc0878de31bb203b4218870904c6377c6f2816b02da0f0c76048e99c9a217c42e80c706a23fb446ec67f0abf169c373426f8982020c18582ff04de) (ReplayFast.packedGroup 6 0x4743f2514985ae45228adc04502d202aa8acc5472015444e1a39112a2af0c8471151518f9e162c261846d0d0a10cc8a885089ce30c84738515587f60ffc1a3841ea2a720547e64fb79f6e3b428a8c3a50e19453e149810e9f6f11fc7db514d82ae096a8a2d145228f391442e88150d5a451a428c0ed020e214221dc47f0875452e05b8144a293135c07e86a71f6d451e862872ca28b3e7c58f4e8fa23e0b4c747511d9f02447419a4ec782320af47635143857a3b9a8a0cf731f991a3610986ad0c221a32792cf2505d944fe005800d017d44f633f8685220629723e8c483080e1f426edcd2509e2379a377c0b70dde051a447cd1f09e2376a427c84f111d44ee1c780b92273050489bd00d07c944d68988dc89e970bbc7a5826ca25b031c40a912c91470a544648fcd119e234c777876d1146190a3abc75709321f62899c1191e6144c668984f11b8137966f28d209b4f369c69548c98d5a0bbc79887ff09322322897c483080e0d1c1c08389008223a2896cfff225712640a151298baa173c4274da79bfe13c46f94da59b4a13c46d351278f8e39843214de59bca13c46f05125818e20540a284991ffd43e6265847d21f1448e23d82950dad44861d68dba9ef311ec7bc4285850a1c3288fc0a705a6447607c8134a237047c051813aa2330a6c0b481b2a22f0c6c2148464a22b05740ac82888e33135c25987190275444e1c483832223150476046d9823a057411a85211ce5142621184bf10550e2e1c585088da71b4c22386d8a21f16043dd510d8d5a183c787c7311e1e408a094c129015605a4885c26304b619dc11a4fe185ae3cec7f08134a21303f409c51078906101c27a47ab89860c843d551038996440a882c45309e9440e23e80fd1da1440640a884909223ffa7f7c4bf1fdd3c6e3568f1a85f311ec17c47bb88d61eea86ac2a321a93b3635b8ed6974b14bc0b1476988f62e92212c47b1d99038e21280e2872b10943b44317862e0e5240cc317103143de16590f6a197152c8655051898e41420e5c09303951dc626a877082cb053c0b247d588d212e43ea50cd88fa43327e9c4c91fa51fce15a87f30eda1f1a81ac3fd07f60d3c81a4ef99df2218c44d8640a1ff098c12d86770d5101b6038806ca1fb0c6487dc4d121f303f421e4feb871e3faa80ec2bd203943de39c90f58d361c82879c47508de2672878c743062143be26b813aa1db026c09a4f7786320c747bb50eb88fa131475a50e98e0612d2756c4d701fa1a9c75650e78c4a0ffa872c723096604e2871c4b30e494386307861b1235415e82b89a8a1bf088418850dd839a07c2714c319063a38a286dc5f105aa1c824f3c3190636279a86cc48121af134421e50d582d2086c0de50d392b60c844af50d1852a40e2867c16904b90f8e26083e3086d22e620488b8a19b131421e50cb88720ce2501c5931405432605c80b71391431e7d18146a18b122c24c8bbca1871eb446a872e9d9f011c2a38ece839f02340e74e9582a23a523b3c6710ecd1a36177868d0e614306338822ca17f14542ff50bd8b62071a85dc60f151942e630d8b9e9e2f16d41038f16a16f02e454450b5817229aa859c5ad0bbd42c635b8f06882b0d4420a4fb381d24262156c2ad1f6542be25e8872a15b12e443950ab80a6425a854c50d03a5429e029817ea14b024c06450a3811a18aa5eac2e109b205345ea50a18256096a84fc5b5038d40be29786350aaa40bc0b1509d8c6a426e2aa8584a133015410590978ac205f2839c62f20e542562f48524a127156c0be509185460532847c64f0c514236049862aa117215c3e1508989b6421e3178628a10b07440e3508380c60322840c02b1c8541fe29a907b1d52177a83ec5550a5e40bc83dc0311c8541e61b9804a89fb13f428085dea0ef01f40fd81c6a0eb186c39750738b7217ea838c481099e1a6475a46218c420d341fb506f86f215040208338a0db11c47cc506b88e2139a834c6f9189d419e26a80a9027907360e681d3011a07e22cec59d0dd54196020854106f20cda831c5bf0a9207742ff50619136218a82fc3510b5141762a3854b0e41416e131905981ca08d282bc9ab0b0225da82ac2ab1b29414e3c48868a0a3100c279504f82ae056c6aa504d898a11f427b504b870206c41c1504988e6138a823c3e7208b1224270504389761382820c0cf19710d1618a8559068a21fc2c2503f8cda0fc4333503d82b2055c0db46278a1a189a81dc4d11d69123e3d4883d091e1e9a7a9c47b0b0201c40888f5306c5123e05c833f103a123c1f2503988f6043a7d3c6f3115d0c061808fa6a06f39443924f1b8de61b5478d872aa06b0e7c012466f88fe19ba819c5bd074104fe0218047087904d609a84a3027d40c66e280d1194540be2c288570f7140b635b826ca05705cc138502989a6409e2fc8724a04b0fc420d5023871e0f9a810c5f10e491eae34287aa9ee3131c7b8501f8b02351a80ec5d70dea1c4227dc483082613ea80dc3211a7d1eae3d58432837706ec0a4486b867e21aa80ccea70ef5405e0f78c4b03f1404e2f881f89e9f16047a7500f8be207c2805c0491d8121ae038886aa00f122c271437b897e10da1b5c37b06d611922b5c56b0ad211925d2c47517491fae29f87ea9ffb10041ea4ff782a605927f7c32108693e2e3798f8b0e593fb623d8eef021d)))) (q (q (q (ReplayFast.packedGroup 6 0x439a387c3ff0c9e0fe2182c08903110bf61908afc8313016405f4129831204a417e870e86030a8c10d831085fb0c0417e82a30296315c241873f19860b4410783a31f6e086c7cf8305203627aa182cafb1e9e297217ec3010996052c68782fd1de60e8c10d820f0592435217ecd0f06020bf418284cb0296086c8869107018a274c05b8cb0a21b0e8c10790d5a23a435450b910d064201c40d78c3ea1ab2dcc7a78a949a1f0c04265814b1a1e441c7cf88a91629343e15183a30e26343c7cf8b029a1f43541908d0f1f3e085453250d58d5a4352886c581064234f2389c3350666012c020854103790c06180814b0e26315c39f848307460b447db82210436284c69f8321145d1c4e18082210e250c061518300a1ab3c1c58e505b80e23122426c81d10993ede82e83328603330c0a587130e8e0c02661c14b05a21cfc188470f9986086c3874f3d8daa22ac06388151e79330e7db91450c5e0e8c3568f0719860bfc52f80b7042a18446638dc5204a372a661d145074618bc52f80b7042a18446618db1204a36da7eec21514bd3de603585791ef13ede8a2862f07463e7c52f80b7042a18446568d15204a34427d6c2590e4d3eae0b482629f4f416c12e4e8f811202fa72cc50d0a1e1c0a690c4d108863ae48be8faa90db13442218eb9026a45f44734457843201cc0de430185920c42094c18908ae03f4268847d02520c040a583a30c0a13642138ee9219a04d409c854b027e12cc43688e921aa3f7213fc47d1dd23f048664129874604a407e814b209a0bf4182874708fa315c87e84d909a2109c77490cd026a04e42a5827f027e239c25884b3023a047c8838fdd0d2e3a3a3f8c0fd026904a607e87f1074611f40a58c5709a21d24166911b026a04a409c48a981724432094c11d08fa134409f812890db0dcc45483368fe303f40a5904d0e8e11f462b90fd0c0a1364268842707463ba4866854b04fe0b241868135027204fc47384b10966047c7ee910706ca39623a4cf9f13f11c4e7cf8b2688af03f422b46cf8132074a1dbc15702b607ba1d9c3b309120eda22bc2a309a206241d1914708ae1152364c5811c61115e3538fb688ab3e7c591427b88aa115c14441898e9245e48b081891f5906ce72d8fcc8313052c33f886d0bae03b4151827b059203d48c0821b02d20c3412e81f1044a06fc0c481b300d6348436786c90e263e9c08c86f505711c4e38987f09f4f3e9c89e51818d0a204a13dc2a30996052c33f886d0c5e1c141d186c50c0245ec166821b223609ec1864fada2f21a148b08f9f162d23a61b88fac84f703d407c816904ba057482c827b036606d429e85fb0a2a147447485a89e6f11b479b4fd182d23f428bcc749230221b28b5c5470b7a17ea8b0c0fd0e91454601c853b1f8e0c9a820c5bf0bf53fce28a85fa90db0a8c4364cc98b7e074a44ecc492082345a436c0fd228a052c44e82cd22b6462444e8cc901ea03e4261914502960b348ad8ff30b9a132c88d86c5043605a4186915103e2097428685150a3e1474436827b004a06cc0da80730b51456e3a38d43843e0c4244ec0fd1a8633248a284cb02961d1c7f484f905920c4432f8663113a456c3668df90e1238e28adc0c5219233aa664c6c50e0a03f412c82c90a364514265814b074633248b88d432236086c8a8c1d303e1350e37989f502324582677c45708aa0a2488a916a9993094c164914502961d1c86f489d818a432466447498e92454444e82a302960b2409a826307461c148bc915b04c6175c8c18d210d9a33bc0d48d42a307175c6a5489d8e92052c265918323160a34164813902260a648bc91891139462e8a887492306132c0a582c90272044c8bc86f304c605a48b0d161145d462634288811631456e0f68600a2a30a8c8ad451b8a1a146c354489d88f61bcc35686d5115a454444e8ad8a2b71d24265814b0d8a460c38282c90272047c1d1813522f245c48ad83a3043602ac01d91890bae3484677ccef020e310a8c4c88113e9456e0a586c50e0a0b2418684cb0272047c08e83a3026a456c87f8a0104b606d4287827b04691d2615191890e92460c8c5518d83ca18028c5c2c905ce098c0b481a6a313451433f91808e930a8c3a4518783ae45ca8c2c54b008e3b028b8d17b22e1460e8c1847d1dd243342a5814b0c0a13441d182c9026a04e409f88e7023e0dcc1b890d501553a3e18681e303ae18a412d85cb02ba061c11a4e5988fa3ba434b90cd0a961364213862904fa096c0ab81db110a172c72c8e8084ff152c300917b0bf60b3428f813502723a3c8bf81ed11ce0474186825b069608d413ec27f04fa11928c1c2a3059245142eb84d109860e8c7db867f1fe546062eb84c31fe7454c45d8ff28e930e8c1648749228a175c8bc8705062204d46a6917f83d618023a4d1790e0a1b143a4517d8a8a151c221517b8a1e146c2fd51798c5e45140a5874705920a8c86f517786960e228bac67f06f545ce04680aaa2e31514354455f8f4e157a8b7c2930d5e212c3f08e4f04da19fc112825ea2db134425a5147859a0b4451c5145a28e45148b48f9f05922c8c39e84d70d5a297c45786f1204227ca8b5c181004945a644086ad0de622bc52f5167915e29328b2c82f0761458e2688442843308640de5161a2a223347e6515f8bca14928aed0d502d2086610c80768fcb) (ReplayFast.packedGroup 6 0x481623a8f98854b1d0c152830e915711cc455520381f204f289ac0b722693e961908fa4a403032c631512588e644921aec29506b947fe2fc81f6a3fb02dc52e51fb852a44ca822c2d9208947e62c08638a3ef17bc20783d2a3eb217440a8f2aa29b05748a651f3872e0fea502c3d707b210e450251f185a61a9c7b451ef897210ca8f6c21713c547ae35684731e7d45962d28380a24b02dc892885d22ca138a3d1c7a3149d19be1cb84010cdd3c7e0388f1e9fdb02e44f4420d842a02dc308820c86bb11cc27388611fda0d728f3c4d523cd3da626a85f91ed2419a8f4c6070c79479e258812307b5203e4078878938702e44e147e581ea1f927e8c2cd1fa12146428810ca3cb02dc036454f89aa02a42fb81f90a9e0f6a8f1c1192295475e1cb84011f5141161cb84d70bf202a4392872107b210048eb40db80e2036a1f2c7a9018e20f442e904507c9475e25984af23ae04f2337c4d5065619bc09583d4a08f1ea4063883d10ba411a21bc4d5086610dc18f80ed0f831f041ea4d2185ae1a9c07e8f0b0e4212cc69051e18b023be28bac25b04ba03b48ba51df8a8e3b028eecf9f15e5476e45a8d22a3b314d40b151d787b6432e02490caa3ab060403450078d5a1b5e89686d6916b345c1748d2e915722ac80388b49da33a24087848d0f3510f621e8fc11da13e8619f906b10ba20dc7d05007902a219480351d3a0c218fa8e8ca5704262bfa8e7c6a71dd147367628d24a397417476051c985b2446a436c0fd0d4e0b5c4368eaca38f0cfc1af4eb58a8e151475a4f378a8e17f23bbcfcd0eee3cda8e2c4b102750f3603283cc977b12f45de51b79f3e2baa76ec059004928ce2368a328f5711dc3d549ed857a27b268fcd1f052a3b747cf91b69a3f0a5468f4edd85ce1b1476e4d1f85ce0a6c1708d1ea00f401c7ff4f559eaa0f528c0c2112301470e5d280e91d1947061e28f80a36f228c1738ab3033e132c58786ef114646dc3d3880302860bac08982bb027602a44fc51bf81722a328c1d183028946f62398fa30f8d3b763a68edd1a7546ee260868518b146e610880daa36f1abc11646438f2e190a8dac0a905a604d27f6c0ed1fd92b2656490b1160d277e4ef8c58a367085c17651b182323dea8d7c53b1c853b6e04583a090033b6c400488b9116050a76cc4730d5a44b4862885d1db23ce279bc4c11e6d46b62608c58a3570a547735105898e100c8828fbea353100c27a51a789aa02a409d51a58be602a41ec51a390b21ee28d0c32108da12fc2194fab85ae3eaa8cfcc9118aa032c663513781720e3c89b519d83b645ca892c0b72249466e2a38332a3330b5c09a4ebb89863162094c129033e3aea8cbc6a50d2a14928cac40b05c2383a6a0c6ad1a81464e39d840b1121464616b8724904303b433f8820a313120c20384f2a2cb123424581451cb63ffa89bd137028d3a2e74586d4a28317241d042f1842e0bc289ac21101b1443e26181190dea45e286dc21122813eee076813c9f0b0e3c7dd427784ee1192774c47d1dd13de62268fa09ea712343c1d1650f053cd639d90209e0b08b42af4e6f8f02036a733cce91183337c2788cb6916705a404148ad8536141a454c47d027e09fa2cac2232269067e737819f1f3e16543f0c2950ee7085c46446d791563c122cac2950b2a3d448c445959e7a44b433f87970c8601c457f89eb0e76436a0cfce6f08f63e7c0cf828d05ae3d6c57786d715e61dcc574859511522bb22cac4831eb62bbc16b8293154624cc49a84cb07460d1c20386ad115a1f8439386bf1f0a1e7c2ca85bd0b723ea2456cf5b05ae11ec26583a30cfe1a9434a879f0af21654368839d115622b44598e67018e162c3c280ad10a20dea3cfc407068e120c79a87d08ee712fc23d910e8daf2bbc1d18f510e762ba47db80710642388c205879f15d9067e7cf8e6f08f6132c16b8f5b15de1dcc57986ad033e2bb430780b91e1d067e3568f5315d2120c25f8347080e1b5c3d388cf106223040cf867f0e4e17348c88497075e0c7c1c08f79070546460a080b714a93e162a3853d0701067e23d86d5115a22d42c5819f08663e1408848c18de212bc46086071f511b5e23d884b1dde1b5c088857900d61f423b9caef07463d4439d8ae91f6e0c843b9840b1c451f8637887e0a21f0c842c08071221e1ecc04180ed0cfe3eaa7f0c0b70f0a01b27a9c3211ea52086410882f1fc1460610b8a9ea073085c5be4e6fa322460414a847b1f3e1ab4464912d1e7a22ac3cb882d0cfe1b5c3219039220615e40358b1d097e10c406880711cde2c0c3e88b14a323228c8c0518f90060bba8c5c78501b53cf614a847b0d5a3cf28c4c6ef14c146068c08f9f15ed460e74b80d8a3031bcc3568f9f0fc145e61c780b9227605042248e4f90561e923f0c8af14a91dce5748aed00e202e419f877284db0e3c284422d852a212c77787e1084a393c868864304da09c433880e10459458680c81c49d77458414a8f9f22f108b61168ebb1d294436250910ca2fb0a5437750ff84c6151487f51798dde297a811d00d204545860948f9f15e11f06258813c8ecb1d943e046ef84221bba8a3c6a30bea1c9a8a2c62b0d9e44f608f84b4a21b12cc09e50e9852a450a873c4a907fd3fce2858ff2a1ab148428e831d21d1406e28885190b513d3e2b585a89a1f146418d851d063a)) (q (ReplayFast.packedGroup 6 0x274c37486ed08de130433f85790b4e27140388ff90f66271c20189c889f708b40a584fb0106132c78a89c500e2449c4e044fb89f6067c4e347bb939648cc4e944fb8106273c14a822d1cca27142c0822300e2085c6d28dc703623152116c4fb1f06131c4e284790f76273c11684f709f21214201807113a240444e44fa58446085c68b422d8f76273c27d84c7045a2744242874509ea47f4041422d8f76273c116923e8f7713ec2638f7124da39fc39d80831a3e274227dc7bb09f62744410c4cb1cfd13ee27d87bb938e273c90389d108f648e44e984c9045a413477989cb138a12fc2c0832100e21eec3d988211f4908b639f822ca473481c91c89d0a40f273c4e3875f13a618042eb920701061d146a652078ebe481c4e9527b9f8e0c923d9c3210f6506ee05c81baa4f300ac853927781d2390a93ad2751ad214cc6b252758a7614d4710527384061872938c60f0de63f2444a8f79906e20547bc526f88ea3cfa8d4c4c7235149b63a38f708fe71be408c87f287d317c439a83e8a4d70a9c0b48a030369165e14e8596a4d31214933c7371d4115a639186e70dd215a47b647d7851e1f5a3ecc6ad052a1f62932c5f907d11636242858ca4c744ac7b752618d3e14f43734ee59dca0b02347c5370d1d3afe2a083388d1f10c413a8ebf0d1d1a2e21882751d7e1a2a683c2ab1a0d07262d881c89f673ecc721525f9a2e32e40668c86a4bb14d472187af1d7a16c4160525b8c6642ca92cc6730cf20982338c6710455495e29c80351c8549563e187cb24a705f400181c6a4a3383469c84f11c35493e147810ea23b120c2794f0d88f23c3261fc3a3085e0c8488e8c3e9fd31cec7f4524d81f2029c09e524b98be0d6c6f8439d873a0ffa924c6350c6e38fa923c3ad20fd49160f887270e02074a921ce4520a7414c06c52419b8a18d471851a589aa0e5c20291a4a47b1ec472151ef8126074a803c217149d08b611689cb247a3b644e6422d845a020c14a91ef200e27128f7c08323de132468f51ef810618bc88391ee845b020c14a862f0d8a27343a88d231c9a08b414d89bea47b48f491fd23913a548f6302904d0c5e1cfc041923d138a101c8f7c22323dd48f6826873f010648ee14a9006a47322044e052378de61cbc72d8142a4671a1479e4f799ef21caa90ac485099613ca8e3c3f707f60d3c05f50f580aa08040be4fdf8d6e09c2224d10d0e490fa616a90f487c311241f0882a87cf0fa41f3844d1fbd08b642e88151e5621a44048f2110c20a5435682710e620bbc101822ca1bf132c0a584f6805300a429483ad1f730d6c1924f678552437a27dc47b138e132c27d8f671ea21cec23e89c51fd2272c19080711392471c40f88371f0913ee27d89cb209a1d1c68f808289f7274c23d86851a3e020c3a384fb1fd227144e48321234201c419f8fb89a93183c6a4520785ce1c144e389cf0c02088c2eb82171a2547f6111840323df085c4e4862922d7183c68a504589aa17e416c8726a03b2ee442e4fef818e051a7f0c60f15e51226903885d09113cde7f087a89cfb11a48f743bd877a45aa367c46b1fdd17262e486ce814b45340524c1d86a230723d9c46b0f651d8623787609ceb130c80e49d79e6e0f52482c5910dc90f9623880b907c923c68868eaa8cdf214433748e5890223c2428cbb9246919be90a9233120a11d433784dd029a0b9c27389d710a20b340d348519cda02b4200834708ea121c26a885100d62392337c66f13af11d4273885d018e20dc9118a611fda296a482d2151c8e217491e80c7246613740a682e711b239d452d89050e7241140d3490589ba053490a8e47247a217406388d91cea296c91b8a6509aa11d4164807110a202b476c885d1e320e5c06388d910c2208c40a82e70de6275c1af831309aa11d442891fd120a39f24ebc33d089a275c1ff5237a472217273ec47510c23bbc26a87a1021a214407780f11cf923c639c869911e139d641b80c71fda39d457f5215a42a217491b84e7088e3c1a91bd21510ba393491984dd029a48dc91d8e4b13fa2aaa91bd06b248248dc23a8f99160548565dc923d246648fc723840f09ba053478c847510be162c15484870b421d0c6eb86e708be1af433f8381242a2aaa91fd23d247e4906726906b15f548fe26e814d246648fc202839709aa0b2423a8743247201c478f8851051a02b41fc85a3101b114c406523f818e23649038a5aa47b10fc919523b89021d0c20785a106560e0422f82a90dd948e606388d914ad48de3a182d10bde1a643904bb982322ee2919d233246b217472352339db2031c3e392309d933b244399231a446298a916c60f225544e605c80b71515122605c922d09ce1234244844522710f9619f83e4a45f17cc1ed522d89ca481c42e504788ea186c05e9046a457168c37652299c9a2174895c0c7102a44ac3974ecb902a3b2a913c28d0dd5489615086eaa447031c46c4ef19de20432910c31d06320f6a90fc6f30e21487663d80d11989486e4fe8ae6a4331bcc7ebd07511a602f47eb520f8f2e3bbc0638861241d485e1a683f8a42b0c7c8f75047a08e051a909c611218a1cbc469921190ca1db4907c08f091a050a4fec4750d6e27f4862848d1e71483629b802d1f5d2146434878910c23bbc42e80c710a20442905c01b00420c6c904c0bf07f1481e06380b9028d) (ReplayFast.packedGroup 6 0x11927b0c4711ec13d7e2d685350bba3aa48404f498946438a7a2c5ed22bd3cde35e87509e0b14ac1ad82749de716c483b4e5d89aa04ea6acc0cd199d31b639c8d2e984703346114ae3859a456a46fcf9911b7111c7e5458d82ae05746ac81571abe0aac82742918c1e3de2116c8d1107a3d7a07fc22d029603fc1a180830522163463680828ee71abc8588f048b1b237c46d82b51ea2276403887730b1a27923b9d12713a90a46041862f15c60a448f688c88523020c148877295c7085c63688df11b6279439b8fd31a22277420389d915c60bbc6decf491e1931b626e828f0dde13ea571c28d0b851e8e0388479051e0b7616e8110845b0d0c07f85950ebe31b457187a3147608b4691cf3711b12b8e2648fe9018a432465c47a398da1654038875f09ba2b8c04182a31a460a4c27d83750f4531b63af85950e7e1cec0418ae394420ad491d89e494433c641478a208d2b1a545714c579cb6452a51fc3211b7903fe26e84fb01fe45f41a180ff09ba13ec108926909ba13ec46c87ad11aa28fc51d906913ed28fe7a88a3f142903fe1a184dd09f6020c39f80ff05960a640d383110b2a083c51fc0b7244601c47374a3989e236c24e9c6bd0542315a3a4c6bd0b460a84376468d852a1a321a1c3431472274c3a48a3e86870d0c91a4a3da00230fa515c4dd025128863cb8f0c942f1e2c7ef49f9864231b24e9c4850996274c51e87410bc63c547ea8a21142e102c9418a2a93a7274c05b81470f5a235483489f89b4b3c641478f4498af12143a0922a94272ee47b74a0d8d423ba24f6c4811d6d27a608c905309f51d1651d8129143916564f480830e8a165450a88c909ba27a4410c083042213ea2cac7450b2a2084509459593d2020c3a282170b2a282c263862f09ba315c50a848509ee13d42018da5141916563a289ed142e175c31783a30c0227a404182170b2927b63a289e9010613743af8c5714291d163a2848313d213742658ef3220e13d44f6875f0106397462b8a289cbb020c10b862f1b4b13ec8478223251a3452688c0b907ce051a4f6c62f1f06180424184cb220e3bcc041821713da34440418217099613d4515862f211e088c8b549ed9432288404182170c1e27b49314d118bae165262bc2951b491d164f48e5d0996441c26e8a27010613ec11187450176084468849e9a51e120c62b8f832522288426587c51cba441c50f8a1d143202e47c883e711a220f44f4529189ba132c3e28e5d0252441c51d859f94520f9c2cf528f8f8a28547cf89eaa51b0f7c3a241bb867e183c0dd448f891e20742498f7a8e3f11e438f486b88f221aa941c33f226d04de05c833f026e3c320a4c0b725060522945c47900e23fe2944c15902ae06d2414c42310514a1e1bf841e87cb02e41f28146a50b1aec35c866d0d0619aa941ce9700d93ee60168fb8a503006c0118105222d49fe08c8e88a4fb10247d447b3897e1eca929d1c7018923a61e288e8a117150447347558ab616148458e9880a3054c04080510ea9404642a861c9a2332b468a90111a2148fe42b858484eb00dc13a523986e601da860c0e121813ae602383371d723b02013c659004d481e0208fbca3fb117c372518f86a201da045c6010bfe135c380808a8ecf10c401b80e10ecd376e6ed8deaa143112c79c43e78f5a23543d4883d0172183c1f35053a296396c627504d8f4a1f1a824c81702c901be2238110801301bc00450218e7a0b3c8104f8b816e3fbc3c04f0b82320af44454375a4461e041ba4dd58df21cba690c21105d9315623686850d5a3e2a572c6ad1dad2b8e37f86be95bb135c35380fd08860b5c7858d210e420f3c88645d38ba6412256cc05102192b3638483b2957b414c2724aafa2963a5c89a42b5856a1aac7838aae949f01c406e45c38d360b5c3908eab24c2375437342b5856a2b7476c85c315c5278e07690d08b870ad456e843f209a2b6215ac2b515ca170c34d8ae30cfe1e8c79e8abc8b871e8c55e8c551192170c57148c9852a23222e1c2b515ca1cdc24282a70dd10ad615a8aae8743170c1d042dd9dde463a15ac11905ba1e8c55e82bd0dea1f1c8a187a511160a343f7820f23da0adc15a82d302d206fc11290a103dd0b763d18abd057a278c16982dd1a491e8e17287a302962b743378acd149e39123d1c7a315ba1f145718f9f155d1e8e23a87a315ca293c7cc47a388ea34ec39c8ae30d5a1e8a7c4c4871f1141367268a4f90ba031c527477781da1dda527caaf23c6293a729c4d30bf2394a808c3f10c51401e26a91c507b5112626b8448850705740ac82829f7314b47dc4ca18ac216d410392528a0314046b481e3194114060f581e519110b067598ebd1d3214041604eb199b630c41ad8cd69cef365c1ad8c50841736141058ce29b6f3b6409440ff85961a9c267873f239e224487587210e4603fc2a383c30e020cdc78a85fe9b6b1a6c6d9c2a71f85369634684fa9903084454e4c558422401a4e6cd1f1205272659e812916b5271e64080cb187127166d98db70c6236d24dfceb101411eee73b83ed07411d16308861b144d13ee4e6822d0e8a27440a58083052a13ec4648f3d042e19fc4e791030e761eea3a2c4fb0e6e1d043a289d3139e020c10b89bf057a27024dfc88b0232270227dc4fb137e42c44e044fb89f6274435e9215090a10fc750829d1396))) (q (q (ReplayFast.packedGroup 6 0x4572052c29b0149266623c9004830f0a0c0c349978b8a45124bac4cf1409115e005845692ab1ab48804947874630724a0c4751da10a1e00f82869277482c011493581fa47c2087c475021d249e16c8f6891db132479a48a9898a22a2475c0390651230629d927a90d714d4721482983fa020485e468b8a6e1a2a36ac535210118b62da872e891323ac4d640c99c6238cc3188e348047008c064862d0daa20a439f84889053008c36a895524322422064c02301921b5441484898912251a414c935052a04dc49d88291a222522316c023132e18b406486d5128e24d40948941052a399409b893a8c5b0324011886b0c5a20a401186d50042006c060893b0172004c00d8077124d18b6316899890d73b644a3462d8046252406486c521be052c241893b2036407a311c6851e350f4e866825321d50c1e357884883770f4c4ba40c98192266418386d50a3a008428c801b037618b43a0896b0c46183c06080b9118118b60dd886b0daa032405c801b004203044cc8307063218b42f188ed12ae434c66c486b81920c1c4cc86d50632008400d90cd01da030405c862d11da21ac4ab462d8daa147428c896b0c46183c67441bb860e1f144cc40c9860e2664064802303761214933895483771bcc4cc83070daa02e47eb81470f5a23547e5872f089a44dc87085e3121d032601189090daa02f4173801b0a32008406486d50a3a18b417181ba9333265c0118946932f122436a49438a5a3e1a488c487070d1e361088e84854b087c1524145817a05121f2c8151df90c1e01189508377186c66940238046265c3c6899700461b540dd8911135611d426b8319063a1f1c063885d208626348fb83e512fd06ee4cb8023037626ac85789bc83771b540118997122226d4183814b12863e0c4bf84cb09b210a486a81130375250e0118997136a0c1c0a589bd0daa147428c8511131a17ec2eb86231a912446183814b0996265c01186d50e8e3c54936899b12fd23ae342899c906f267c34289b887a71a144c04307932e008c1e989ab0daa0c1c4c989a11c9a217440a86f920ea24721e9c023060e0f4c7a8878d8daa34444da43d39332008c18386d5132626844de84c107a61c465dc88ba87a7132c4de82bd0dea0c6418e87110b9a273420683d28edb04a44c4444381fa133c18c86a708850c1e3c680230daa0c1c6a089b4860f008c36a876d12fe0cfc4a1860f11a220f4183476d8daa3cac46888d3107a1db47f6478d933220dc47586d5067e008c683873b122227348d582bd0f1a263a4e6c98d221e26f2488c4cb0852136486a8319063a104448883d502462732683c4cb09b20c6418e84291a0e3f7c20883d51ee2048c86a4d0780461b544cd8295026d266e19f878d131923ae41b8999004625fc26e812912e23f7c8748980906f008c41b897f12ee11cc79588d310ca410c4b8891111d520de4cd8d070daa008c238904310ba20dc7f58d190176247268cc47123ea410a683c99b0046341c8de898c9a0f266c4888023237a240a4f3c0fd22c5266e4cd8989122223d24cdc023025226aa4ccc02312da265e6a086d4932711fc87e495d88fa43f2488c4d506320c74054922e90530c6418d8483082645923c6c119227517be24382a90f19008e428802287c311a473840238daa008c4ae896307c224444d690f70df246c44c98613131217bc4d443e192ba20a41f049919a4a341c68c43e192ba008c4b186d50026008400d80c1017246c41f087ad125e23544c886131352392c03b892712ed184e05c86f90c2520a6260843f13391cce0898bbc87c31adc08c86f90f8e1e943d688d50e660f8421f90f3105226724c8c74310e6250c4d4495d80461b544ae89910f8a0c64838895f097e046437c91789327046425f917893231f144b78119071e413437a83190a1243e44af495d8232008c36a895d017226442f187c512d625bc37a86131ef5257601186d50042006c060895d13231f144ad495d8e6e004c00d8e6500ee02e439b87c512ae249e0388c328c271eb446a87a9107a184a476c41313cd008e36a89270dea008c47681191fae2ef448c48ed8852249c38284d90daa132c86a81130dea23b41c784c3209a428441548ed8852249c38284d90daa132c86a811311da48dc30789d3087e267a011c02311f71aac78348ed898223ec47689d3131523ee47d85e3890a1d042f148fb8dea130415e8f0b17724134476820f11761fbc47d921f056e0b4c0b485cd037e07c2493c6d50f8e1eb446a892712871be4307872e924f1f1c063885d087e249c87984e7135a26a41f488f4924f1b5424284d90f8e1eb446a86f90e5e249c307928124ce274c4dc491186322442493c6ab0e5924464d690711339008e011801b020a3e4415e81191dce2ef4147892e8dab1b544cc8f9f12851b564a186d51222266c39b848521623a8449349119ede25744c886ef122126467b7895d0daa0a544cc828f124e274c4cb89111307232c469876d11b123b615e8bb91e16046445d9237115718cc90f46d592221b544cd899308ea3e6443ed22310b91b564a1899313223dbc4ae89430df2264c23a831920e2266414a86ad0fb221f445586d5057612ec33f88ed130603f47b44fe98e120eba7efc4111c513dbe4a18f6f1f3e26627c8c4d9090a445a7b7c9430f8a264c21f8991a15a2642252c4ab094a) (ReplayFast.packedGroup 6 0x3845f1823703dd08ae102800503622f92102c20517c2089e113800517ca2f34184814c840b2fb45db8205019e2f12102cbb7041e08ac1028bef05b6192c1a882270eb50b6e5db820f0456081416d422b976e08ac0688bc084572edc0678bc5044e08ac5f7830305b60c1e325902485b72fbc5db802b038a1ebc759800517ca2fcc17a82da845700ac0e280cf178a1ee442b87af1d6614bc84e8bf31a922f7c2ad8e95042a1612102c05302be081411581f286070e8c1e288c117d50be62788bf685eb080c85542db83362f7a113cbed044e2fda115c42706a20d6c5f583c32335089e2788bcc840b109c102405397ee014c16d80530446014c0028be506122f32084c4ad093a04f2029c00517ca2f840298109049a2fd2084cbe100a614e40028be502c61ebc4538109046e2f8a084cbe504962f2c5fb830301060aec77390c080a700145f282a717ce00145f282a317ee12ac24e810917e6014c5fa82270e0a1c9c07f86450ea1089e5fb83430e961c243228bf080a72f9c5fb8427000a2f940298bef0546020c084852f02c61ed43c987af114e2f34215845908a219fc11583430d521d3415e854b04a608f42788beb20962f2c5f1803913d6089c4fb422b97e62f941518bf70e0a03fc3a8864f17d904260298bef0a5e2f9c0028be50546020c0b187b910ae1dac3da87930f5e229c5fb86350aaa40bc2c1829b045619fc129823d17962f8c01a8109044f03841a182bd01e6089c1aa82f884572fdc5f3842717ea0bd41a187090d0a2fc41158a2e85eb11dc5fb84ab0842109c24e87050e4e03fc1158a2f056a28d472687a110ba0d5c183422b8cb62fb2084c7050e3a0bdc5f8405397ee00145f286e300a62f7c0d882a3176e00ac0848bf3040642ac3de87b103890426324874b0ea21c1407f4053800a066c5f24005800a2f7c1158053179a2f840ce8bb701a2041c17a8bc080a708ac5f0810917ce0ba40af805303e2020c100cbf7179a0bfc5f44053979a113c5db822b17c22fbc29781630f72215c3b58201089e2edc1158be102122f9c5f782e902be109c5f5805303de069a029c00517be056476e812b179610a41a88bed0792014c5fb442984562f8429781630f6e059c0028bdf02b210ac214902f04ea2fcc5fa85710d05113e115828d02be01ac0de42f582562f2a16dc66517d908ae16d8bf704560a3422d8451179a2fb433284f10ea227ec3a742f38cc61bb216dcf1b179909065e6891f17d108ae002819717bd08161a8835b17d647045f6420182fe01042138f7d1fce0ce45fa83a30a8e1b345f8863709fa160a0f3cbe1178203445db417f86e62fb2084c2c905c22fa2029c4a908b213c420b870f083d00165f48427000a14ec29a852f17d62fc45f78ecf20de3da45e04005800a099c5f1842b04ca3c7a002c10917823cd43d788a71d662fa4146815f02fe2f9c1028005176e014c85381790ac22fcc1158bc504022f8417981e70c9908ae7978bec800b06bc5f0824102f605e4281800500aa08ac5e28be302ba3b72120c201060a2f12102c17308b611745f7855b1d1a429c02a8bb7178a3b7488a8205036905fe5e682bb02122f0479a87af1d6604ac5e58ed1020e2edc76e8bc500aa3a340bc8bef040206bc5f0410982be2fa479a87af1d661edc7a88beb00723d9c3da87930212026c15d84ad084e127409d891f03de2f8417481a682132f9c5e6806b02ce10ac210842d05ea04b45e582db048208d45fa8265086203cc084800502fe3a342b28563089e20941b0827485b705cc146845b08ba0a2416d4f679ed22fa27a8cf5117823dbc3dc8857084e2fb47b38bb720de0dcc7f38bef1efa0ce41e1855b17ea142c2868bf10d9a160c31786310c4a2fca7b3cf6717d13dbe5f480411ed32edc7b3c0d1179a247c5f04f518f72215c5f68047084e23a41e28bef230a0cd42ad8bf506a21b342c34f359e6a109c29d853517d62fc476781e117813cd6721803500622f2c5e08f2382562f3278fc42d0469193632682229e370c2c5fb4edd807610a421680891db93b46146914c9d43142c28686249d0b02247524e71884e45b2737c46b1e4506261cf81889c5313547aa4c199c4638cc1d68ca2939b13541ec491f85f60b821e8c625096e0f4248ec56124f124661a88fbc922716b483f44418b6a081c220490f8d7a0b8a220d0ab0882071a484c0b7237d1b461089223016e39ba202c6d11232008c502893b080a243c25d88731211211625e8473108a3062368ca050da22436011890b8816132c7ea46d18046281420583190da238a48c9873b1ea2243c489915712191b460118a05123a1ab418d831d08160fdc3038511123e1bcc60c88cd119e162c3e7884b1216244c34284c10e1a17344e6846d0da2243c2bc8e710f3e2432485c023140a247418d831d08160fdc303891f1832233c7778319112243343a380ed21a2242a738c6852341281650280218042006c05f491b923625ac10a890a9237085c108891a9a9302241f89082916f14a42aa82f7116e16126a0c65320491a3e01b868e9a3f11e478f48c18072230268cc47b229d343e049818895c7052c57147678a6e1d9a683c7431ecd334e7fd914887c312ec1f0428780420a1a475c53b11d509d629b827492770c7449d4c1d8e0a347a502cd0f0045026604c9140939b3ddc011499b8436)) (q (ReplayFast.packedGroup 6 0x2fbe5d7821515312fb6308860f14d52fae7f08aec97d31d0c3a44be791a2226c47740bb8c3602ec7874be5843e43c25f1c62b03e9273e0b4821d036d09c610889ce82eb05d4138436b86d616a25f0ce151c1213c469a48b78c6222da345c56124e500de01b868a8f7712a43dd4bdf8ece40d20e8c69f03a12f76169924c85f314a417c456385b2158a5e6c02b03190b6e1d682da850f005414348e9808e23a2045c0a301152f2e1a88c3e93370a8c4cd45c3854e170a3ddc49f0f75099e2aa8266938f30a44e380cf18452f160668c3297831a345324bbd9b72033466a4bb79112177a5d6c21714250b1e18d831d058d0a26081818105112e8e16f8dea9523085c1088a90971342e454f47358e6a36d2116c61b045a41d25c3c6bd24492e162138eb50f212ce61fc802293a3274412e4b07856e07fc3974ac984222a6253fc6bb0d723d1245cc5a1063e22e2504c5a1090e22e2214c211085127ee33f922685ab0b5486749e591be0f5c1ec832d1fc5275e67f84f11ac1079e26381e693a33d5c12d498788063efa4c2c183036923ae8c5880491bf17dc84a48c9842e32023eec21113a119b6263859988063e32210c21d0bda16643364177842211ec14a86af0f460bbc2108e8b0ffe200c790884b1dde09c4891924f02ee14ac860923f0fb922ce45d921e87e711341f948a79a9a07ac643487f859e350a43dcf85201a46c2281c2150a05153662b8ed6861744fc80a42ff85fe36bc17d8dea85ff0bfc1854543894212bc1ea430b861636a2165c5430a9a1baa163c3ff00450a9694286e685330b1c152428b85960a6439c869b1e8e0a2a432c0ed0e3d203e1e281f8900f201c407428b85321ce435e869b0dce0c3c0cb828a900f2c1c08c8807170a3b645de8b8717121ce44c389850546170a403c807167221943e28b8690cb3e7c583480f901e2ce241cc6110426498a407cb07100e21445c248079592203c4038b88901f203c1088a7e901f49a44648b86900f29fc108880705da488c3ff4807857a2c1a3d0c7fb051e3dca22ec45d243d1e5630890ba8f2741244754769829649b2339c6730d85041607381048ecf0c6c18e83f700451d6e22991fc8dc712fc73746d9899e1bfc34987228c4312bc3108f6c8d9b40c4638468f841e033c90e46838a1620e233ec87b1c8d193625e91e08b3b096c8858139002e1b6227cc61109f1158e29891a689fb046427e45318966128c81345178a2e3b8a281d2230c22225431e44fd8df2414a27ccf4d1f9111de27a84f9090a1d2a22ec5311411113e25e8f971ce9110642e8e4488530bb43ff8807102a219446f442184223d2a1b3ceef22de03b468c435784223cb47e64355852a0a3c4f24309a32e3db475542a98552280c373430380b20fc485242f98c6242ca16dc53300660c92133c63119c1095e3bd8ea70319095628590be849b01f4220424b96ea0c845d1424989a60f62122c54106ce11942d4824189020ce2119c2330cf908e623787688457156c772422788e611a45d6420583de0d0a100c9d70c01079e20183971fca3e320e8c2a70b390716131871d21fd014e101805282ff0dcc7f3417b83a242f2029c56102f500d60ff909e800b00145ee8053035200d45e6812d179605fc5f58bef000a2f74213845b08a2095c1248bf517ca1bac21886cd02d228c20bfc00517ba014c213817e80a700d40028bdd00a609245f2419982ce222443f84fd0b0903ce407858480a700145ee8bb7006a09540838bca806b00d47918052806b014c5f3824117c200145ee8427179600d407982e9057a2f941288bf50e122fc40f68ecf13e210c45f540f3840200144598bdc806b08045f3824117c200145ee8035179606640028bdd04722f8c255825117ea1274393834300a600140798bdc83332f2c029800517ba109c7678beb033208e41288be30ece2fd20ccc00517ba08045f3824117c2116c22e8be505d206641228be303ce063c5ef828904ce071455f41e797962f940838bb6838b1c745fb419997962f940028bdd084e041c5db819917d605fe0bf879483332fd40028bdd095612740cc872702d20d0a0ccc00517ba014c0838bb717da07b41e481a920022fbc1a886cd0d1d03ce213876717d602a445f405381e6014c0028bdd095a12740b482a3031e06a409e8bef17be2f940028bdd08b61174228825904862fd43758be305121b3413389e481e709040f3405384822f845f3800517ba0424127803597ca0ba44594005800a2f9410281ab006a2f2c0028be50496014c0af8f2303dd00d6102800517ca06ac0028be5040a03cc5e2803504562fbc5f081c50f5e3acc0cc81f38ab643d2079c0f317ea00d41158bef0a5e0814029800517ca057c22c845103e62f341138be1038a1ee442b824d00763b7480a815906a2412c5ef909d060608dc5f9862f05f240920f9c00517ca081401a81ab040a00145f281c503e606660cc8bde849b09340f742758082477a079c03504562fbc2978e43040a00145f280f317d609d45ef81ab03e708ac5f7855b040a01043d78eb300a6057c2138be121ea2f140f9817f067107ce28985471dba07ca13ac205000a06645f242378a5e156c2c240f380a600d41158bef0a5e390c3db81670f6a1e4c3d78eb3040a00145f2815f086209d41a881ab03322f845ef855b21ea2f1480a803b01e6) (q (ReplayFast.packedGroup 6 0x317c4748df10a660c4c0228089060e02ac70081db1b2206940a985ad0c660bd42b087bd0f8621d442d86b124de17720d2c1911af9036662f8dff005208bc6af853501b236bc36a87b910ae06941a880cf199e0b6c6fc8637213a08dc7008d7d1a9237d216dcdf5019e333c04484dd060e380436a80cf199e1ebc75982f51d4a35f20d2cc5f045e00a406c84dd1bea06946d78221883e105c81f8b60834b08bc0148d5f1b5e37fc36a8df50f5e3acc26e908b1be201c48a8842f083e18bc3258e0105ea3d7c6be87050b46066c697812b140103666ff8d5f0a6a317c26e8c071bea1b5406c87af0f7223a4023876b10ae37e48c38d91034a0d441b2836d1c02194c6a0841b199e0b046be85711a5e04cc09188710c4906966fa84dd1f82107c701862f0ca6395c70084bd0e0e15541b6858308e21b1c78440d99be20c4c6fa853518be00ac26e81650f5e1ee442b81a5083e0d448a880d9001a029c0218cf305b637e41b68e011a823a7466782211b210db6318909a85b706b40838dd881b337c46fa84dd18be14d40b287b910ae069420f835122a21ebc189802b230e364472688690f12083c04d80d9044301440778b16834b18bc33186531bf238041ad909a805300a40d28df105b60882184c18f1af90b6e1b98df4834b00a4110835117de308c64b8daf05b637fc6fa837f1bf214b411784dd034a364403e80cd199e315c70080350f92137c84e41a586fe0db42a4803f02ae16fc83181dd0c06102432384d71ff61cd40118073034a0c247398dd90aee04ec1aa81a685b70d445f4853305b6059c03480cd111237d403e8ccf137e3642611cbef034208825f7c221192e00a41a8822f09ba357c29d8bef1bfe308c6d78df506fe37e40e087b910ae0334640d09d199e380462bc6472049308e64b802904422fbc6ff8d5f045e13746fa83dd1b222fdc70081650f5e3acc75e8ca1032a35f25fbcd41032a333c6be8bf385821ebc0b243dd83b20f72034c03300d12fbe6af853b00660d447e382da937f0dfc1818df905f23802110cc9718be03cc0688dae81e734bc48f8dea8053325c0148daf01e608846f88041137d088607980291b5e325c110803f137f033480a8cce84432fbc1108c9701e600a46d789130f5e1edc75e877f1bea191c70080cd199e2fcc04e8035137d2fce0198a87819a333c050807d137f343c6c849139abe14ec0198e428443325c07980291bea2fbc1108daf045e137420b8d59107306a481f422197de325c014822f1abe37fc1d68daf0c5e37d426e8417019a333c1f889131c0103ce0148daf17e6325a014cbef107200a2034c9bf064900a65f7862f005208bc26e8dff1bea194c20b8e010b5a06846af80f31be201047e09015016a087411081ab00d2020c6ec8fc306a903ce9238c968053325c5f78a870c5e37d433186531c0237e42aa852918be08bc0148df10096357c36a8f5f20fa1ee4836885710ba454c2c140298aaa14a41ad80f300512fbe11784dd083e37d2473c54711cd2fa61d68df506e637c25d1ce010606333a5b0c0cf199d2c5e679812b1a5d2c260688c96960f02246674a879bfe20e632f8df480d30994027810303020d3c6be8069035e06846fc91c31abd1eee1a884168eaf159402b817c8e2707cc6be462d807604f22f7ca8102522a62185c611150d08be1178bf685ff02dc85a42fd851e36f4175429f959604a456f422f845e0bfc3e286c50c5e37ac1728e4b053e34bc17d8be90b4612046fc87131be20c2c2f782fc86172a045b080b724960c2c66745ef823214b418987f30df205543e38f070f4a1eb435886b50fde23547c3862d056d0bfe3dd88e5023234bc17f8c570f8e2a643d287ad0df21fbc46a8b06845f08bc2f78c230eae49a45d14757845e17bc611870516121d5c41c8b91164a3c1c773904d0fe6111c146858b044a2b7407f8ba902d245d241cc217142620e453147578d5a0a543ab4b09899227245848b3f15ea2ee4783881f0f2e3444223844d1692462459980710e3e0d7c0768321239e2d42584c129236d23965848129164117be3dd822f1a5e2fbc6f582ff05ca2c5c47286bd190217bc7db824b1be132067ee87c70f4e1eb441188d50df23c1c834872f088e113454786351eba17bc53b4bef97de34ba62bcdb71f3e2c225f7c2ff162e04a45f74b179716085454044ff8b7e172427f81d285fb0bf458b47118e2239d261fc52f24ed08be1178bf69853130c90f4bf381a2317a50dc3a5105522ce1c78bf2845f08bc3ddc14b1a5d08be5fb822f0b9a34bc61f8daf1166286c3dd8c96943703340688df5199e317c20f902506fe380431a8df88f7718046038c09014604cc09187911cb214f425a8df90c6a38043dd8df491672e2c58f8bb109862ee4459422f97ee30146ff8a1b19c234bc61f8daf18523204099812318ae350c45f8df11b6a18dc6fa822f1bf136d65c58b1f0de61f1c26183a51b5304647274d43980e30240f890dd1a3317247694ce19a5e37fc61f8daf190210fc62bcc57161222045c64c8197622c8c31b8f9f1bea37e41178bb298af175c0948bae987f083c17f4c29992e07d46d780cd01a2333c6878c5e9437286c1a14c23829a34ba2edc5db0069286e51a85d714352fde1708dea97eb3bbc38f4bf390561e947bd4bf180760862543c60f150d09be0a2861b04dd) (ReplayFast.packedGroup 6 0x7ce0998edb0115054e0a98cae83bf2fc40de41cb86e20ce20d2c2a109d106864c3819988a641420bcc0c102f23b0a0c5c0cf01a231e20bec0d1192905e603080c082a7033c61d40f386a2106206cc203212d02ae1a88336811704cc09184b4810f009c80c8164805300e4014408580623eca029c027203241ea01ac257014100a675391ae804f00c4757400381e637d400180350052009c1e48c97078637c40198daf0746014c70081a91bf202146c8807d01421dec3df818f1afa07cc7978cce810b00a40298e010006009c1e48c97010e36ba029c003006a009c1e48c97078637c40198daf074601146c881dd03963562022c07d0bb6028201ac003004e0f2464b83c31be200cc0148daf0746244c3db877f150d000e6fa8dff008a37e42948daf0c6e000c01480270746014c64b80851c02063c6be855b006a3644043c3031ab102166ff80270052000c0228daf1bf218dc1d185ad0aaa0be44418eb31d7a21540c78d7d040607cc650868b02fa333c6c883df009e4292029cdff1bf20e8c1e280530a5236bc31b83a3031e35f42ad80351b22076c2b940539be237fc6fc8daf180a38040c78d7d02a215542d683130a5218dc13382f906b20d4c44188871d66214c26f80530d661bdc2c18c1f1ffd011600181a90051000e0018df4806b16c40fd8f2724a9000e6ff8daf1abe009c1d18003192e07e401880351afa01146fc8637038241fc3db85ad0b621dfc7008d91014201e474e4035806236bc29a8029004e0e8c43587af0f723af43b58ef3006901160ce8028806b033492d8ba31b21000e6ff8daf1abe14d40148027074600ec1e28df10072000c6fc863710d623043d787b906a23acc3b582f90bbe38042d88d910606333c0f98d7d00ba01da001cd5f007237fc6d78535180a06746be886b11821e4c3d787b908d63acc75e876b24b638048518d9103f642f43ab81b1000601146ec40298052317c6d78df5004e0f24584402998be36bc5848df51bfe00a462f8daf004e0e8c1e28df10a6600d46fc8637249606647dc40359b5e37fc01a8e010c96159c1e283c7180e30240678d2f199e0fc48f38e7a808b16c429987af0f6e1ee47598ebd02ce1dac0bc90bd10ce0ca42f08269010a021c26086f5109900d61e28df10a660e8c92d8883110e3acc40882f51f7235f40c88df88053317c6d7802700522c241e48df48053317c6d78b091bea009c1d18daf1bfe357c29a8c5f005621ac3dc876b24b638043db81670f5e3af41e28df1064a3ee41a88df9005200d40228ccf105215cc6c840459b5e15d41f88d491b2210746be84dd03f613ea01ac0a9004d00a6317864b0bbe16b47004027845e00a406c8027006a01140d08d5e808b37d401a81eb004e00ec0558089199e461c6c884dd180e302432f818b02a645fc6fc905d1be2065401c8d7d0ab630fc74c4035804e00d40f681a91bf2063c6be85491b5e00ec26e8c07181246740558d910112022c0fd8ccf0c5e07cc3e188591bea06a46fc854920f206946f88e010a5a39543aa83df0f7500d60138df51abe36bc01d85cd013613740ef91730156364403c8089006a333c70081fd0c8e15f420f860120ba0d4402241df89ba173404d81df1b2200d47008647204a107c667835106e607f404080459be23fdc8a888c10f5e12e47268ebd10be071c41785b7076900d601a8df90a5e01141a88373213a37c443c87b11fed01160ff80351bf218d420b920707be37c472a91a31fed00d632b9286804f301c6048035004e01142a48df502a707ac32f808b0155009e6fa8d5f006a07ac26e865f083609543ac802680874184821402798be45fc26b80271bf207ac0a9854520ba380c3918df1095e455404480ab008633cc92b88171e09054e8bf84d703d6301c60481530bfd009e0f58c071812009c0a9c763024634ba01ac15300690696323857c82a701140f68daf18be02ac0448b60806b37d462f8daf1abe137401a8df902a60d445e6852f0f72215c0678c8082a7357c2978daf083e191c70088e71be2492c84e88790f62059201acd5f1b5e23a46f8853b09ba195c20f83510b9a026c840915111821ebc25c8e4d1d7a217c067882f199e0ed462b83931c0200d40e78d9081b300a411780d902a606846af8dff09ba37d401d91871b2214d42d8818b1bf206941a883731be22fdc0b28e010f72215c1b641a5831637e420f86531c02155401d91871b22065410e8d7d01563b94583418b8cc64a1a0a9c02901b208bc0a984dd1bea36bc01d8dff20f237c4299919d1b22062c1a8837f044237e466786370eaa0c220c5c03b233a36446d78dff083e105c41c8ccf035220a46fc87c90f7e063c38941539bfe36bc6af80d9005208bc0a98df506a214d4602837306fe37c46fc816522a218dc3dc84691c9a215c42e85850aae156442441539bea400426e841f082e37fc6d78d5f07be054c333861f21b9054e31790650c9637c470081650b5a1ebc42a868b033a35f206cc02901b2054c6ff81a31bf2078c02291870156364404485b1199e062c1158d7c82a700a406c822f09ba054c6fa8daf18be06941a88b61044337fc6fc85291b5e18dc02280890156076c6c885b1044235f46a48e010cce42742aa81ff083621dc1ef9010844307ec2ad858510ae49520d2cdaf0442317a0a9cdff1bea36bc62f8b6109ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4364525472388ea1c4e43e84e28e2301c4383c36112860d7a36bc4bd0dae21cc52046e981e203bc3ae46d78de63b2c627429993fa1b5c1b38a9b11b21eb446a82e505323b345d8442988521b8a2b9c11d0ae51b5e4fe87f70ce113e610a84f88dab1b8c2bb8f588c03467c164c2c9019e034463e436786ce1b541b3921b08ea3e6442e86010d9711d43f143679db21ab436582a306cd1b5656f8bb30de61adc4578a988d972b8437991668ce31f1c33881468d8f2ca48588ae686cf0d9c2af46c19a32074a35fcda90f8d1ace03991768d170c6c18e802300421c3a072c26301ca0972343c7750e3d1a0675083fe8ce302dc52f430d81c20b941864663897612e440346578bce39447758904887317e40549007234e398c21c8f6a8c9704a45c74647a0aa3742311c349069a1062236c46d0c45187e37986ad115d18661e1880e8c2b2e3c0948bb28c27329c3848ca8821f1e6c0874441a4461102142c6ad0de61a141428a328c0731dc77e4601a44629422ffcc3b188e1c2462145eb88ea3bc404745e197ea21822efc4e310ba2ee478c8ab08bb7488c54e45c1a3a6138a152c4090e86375c2d082a48b6f1a1c80445b18d3e098a2ccc15d02ae09722c2c73d10fd08a615381690d360b542ba86790451160e15382628afb128c77a45778cfe03b4131445b808248e21e4c45b079115d60cc8fa68ae70664885457181c2369a1b6c52906d9155e08191d489d3066492c448f81c223b2130c19904c1097e0cc825e84c70664131425d8332097212dc19904b50d9e0cc8366814b0664052446b833227421e4c4510bd507160cc81c486b303846ed42d78bf23f42169c22914ad09c63ca8b8883330b5c1ac83c905760b4c0cc8270885319fc1a943c984e242bc15d82d3085227021a9c7431b650ca62518f40864b0a9c34f890086131a4435f42f18846130441542ed83561bb2096d10f1739038609687c505ae0382083c5790cfe1eca070c0e1020d0b265e28c268447319c61383ad18e5066618484fa81c30384096921505a60664041812d057603fc26186f304461f5c4ea91ed1425088e24280e109ba0aec35e829d0dd219fc34088c71012348427d4199810604b415d840b13a60d0c37987d713aa443c4ee41078332041c15d832904460b4c1644223825a121408380e105760b4c90a840b04462bac59b8b2b1e0e1aac20842238de61f5c5058a190446276a0ccc0e103320b4c08382bb0593020c2ab8a1c8333132c78a41319f3e2c3a096c2c9064a0b4c1a9810701c2137415d812d143e03fc4fb857308d62ee47838131103e11342058891091e28c423c89f8825b132c08380e1231215cc194410785920c94083812d05ae038490a84030331088e35e841083330aec10b8a130c5e0b4c1e48574820f088c09682bb05e201c4070821705da041c3ff80ad09d2066473442f180e211e414a82f08447038473282bb05ae0b4c1114411826e39e494542b7819a338a111c223142a43a44f5422396fe46ac581412d81c2088c90a84030bc60e8c15d82d3087e04b407f422388220aec1698223056d10461708410891f15c450a441181c210447074463867e11ec05c81372516118c365848e87e701c463842f185e21b5c2c083f310050f1e05a889680bf017c734438b9eca0ad21abc4c106ad0ade8ee8b5a81c30384138c2c9064908068d88e970edd04c6169874481c30b5c07041258df20ada083c8eb05d9038616483c70e9610fc1698329020e01ac15d81250de61f5c08c8f070fe62ee48268bad246e111c35886b502aa1e5c45d87ef11f228bc08691ad056e038434386710b6a0e2a092c2c9078e1d2c1698329090a132c15d812509ea0f242018270824b0f1c169832909960aec2788131024a0f24100827193ea09c42eb855687930f244fa45759a222c522b9c9f7143e443c51445718de61f622b0c05b00be3a022accaeb17d63de4576445d8af21172083c2c9020e0c9226fc6130f8d11ae3888a1e88bb19fc5c34223947646ac4fa410786521c14173845d0e960b4c26583290e0a117408382230ab213c4098812508d6080626c83970b3208042dc84df0ec5156624291a908d70b4c1e4c2171e1634444f742718de6085c44591b3091a2002111c1070652117411184f1044610fc16984cb13ea28bc21184c108d5088e1d1843f090a0b4c15d91a9025b23e447b89f5145e289c7838119246e2ee426086150c321ac445d83c8820f0b4c194845d057609c411184f1025a1c1430085570bae31ac67c8107054e37922abd1b30ffe031c6ef422385a61654173821700e2088a138c2d308ba0aec2ab827105d9155e47087fe8a93175c61444e9a45a284c5894223844630e226fc4591f7d11c60948b9288d7046437982bb0262050c5dc87a5117620ac751921e88bb0b4c1e387470105105e35b8c1f1df90f1e1a9874105760b4c1e343c988ba1a021e3c9f70fba284a1acc2d306850d5e261880686a70b4c19484dd05760d5c27d432985a603fa192c2d301050c2691187ff1a410c1e1fe83fb08a6127c27a42f9a40638a216dc4d50f8109a618d831d1671099e00a88fc84af053409a422b845630ea04bc0970c55054e0a98d0a84ab0d4420f42379bd2247c695422f85821ebc36a422b9906032c657422180b6224a101c72503ff128436041fd89463dfa0fdc5c10c49) (ReplayFast.packedGroup 6 0x1802187c4cb01c201ac8008fbb02150c3614a81a701fe3154166421f833204d20d3c1a7043e020a0d3c1a711b9087e4f982e71f3e28dc0a6821e80af1bcc2378423051e285c20b8f1d1df63f6c02b856501de03c408b876521e9087e08c86f91dc227840d3808317721e5c3c0819911e623d410f83430d36165c1398a3514221c7c10b807101da43b406e42d1a25a1e5c868421f834e020c10f830b1421087e0d38705087e06cc168829d0d7a3e6c33f84fb090e1bcc7eb88d9144a22e410f430b80e21b4427d42d1810628d43a78fa485773f5c27d41a7887e0b9c0d382bb05a20d0c37981991a0e27cc4f48a3485a30b4463642bb887e0b9c0d382bb13e6341c51a84fd09f50c06675870919cd0bee05b84fa859b0b340d942d79f9a3cf4467867f1dde278c77442cd859a0b3e041814b0b2a0d4430280e101fa43e409a83c511510b3645180fe83670b3451680ff0366204c51841b3859a28b426582cf145e06cc7ea840b14450b3e1668a2d01fe260c4e541b3859a28b40d98a0f08c628c42f19283100d06ce1668a2d099603fc78a8741017228c40d98146859b21444f842bf815247fa154c4cf228d0a8e9208e3485333b6459f427b830609ea145c39907b10a261238288845b127c8e2421f89821e943d6858b11aa236c219421b96522c345318b0116261bcc11641498e4207b447840d58e4215f40f590ee80ff01fc0a4873901aa0b3c15184d7043e0bec34d828b21ee079410d421f829201fc39c82cf05460c3c172869b07d243dc34a8599140a179c154414981aa052c0a4420d9eda40da0a4c20d057e2a6410682bf00fe135c91188d9103e1eb446a829916422ebc78386f9043e1cf42f89021088e11347eb872f095e2e64303866724fa05245bb42bf841a01fc06a82a30cde3b246698662841b01fc76c820d1f3e239210dcf010ae9083605482d6829315e478140d580fe0b3c06a873906010356151807f0b0a0b3c106821b02920afc06a8bae857f01fc16782a3041a086c06a829989fa2c8210dc8512462298c42e84411c9a2c3421c8b1a841b01fc15185850d5a083410d8f0714c1086e106807f1db21ab414c420d80fe3b64356820d04363c1c52f420d80fe3b643568ed7043623443e6820d037e0afc78388e4857f135c16780a90bf2158c73187191f5a07da0a4c2cf02922a6214cc2a30b0a0b3c05b8e5f02922c7a10dc2cf02931cfc18040d58436330a03fc0d5054601fc0a58ae309961f1426e814905322a845da92231a221e045d091e5220e2dfa14cc47102521ab4542827f915e12642a641498436052206ac21b00fe052c88f82990fca0a8c57182cd140a132c88d87c502920c2c37980d513622c9454e8b910bb600944428f071fae207c3558447089a2e74883834f16f63a040388f95175103563798d11057e441c06a81191e0e2ee48298447089a207c3cb8a8314f21c7c03880ed06be09fc1908a92857f2c4c5c082bf15150c2e26e81290de61ab444088af14b1052603f814b05460b341888299223e2b8c50284cb22361f1426c80a91f06469c8da83b7095a12c407e88850a9e38a42758f4f133503565928b012462298c3c091e4811f23643e38a6480ff023c03f830d17660a6454d80b7087e2e9c5918119028e1e943d3858b1dde0c2c5bc81490e3e2ec407680d508522e3a185ce4b17621eb446a906916450b4e26880a7025610f203fc2d3011e10fc03f821f0ce21e943d687cf11aa1bcc397860706ce0d5c3a185a306a6223433340d5843e0b3405485f306ce0a1c5f1407f85a610fc047830d05461bcc33887a50f5a1fbc2c587cf11aa3f2c397844708961ad4358807f06ae03545408a5f122e245454b8a8f02321afc30485b7072621d43e581c705720894125c16908d50356169843f061a023c03f83570de619c43d688d50e5e181c7e5844b1fae232c5cb8b1f17161afc1c69155227e03545ba841f0496405419a807118c9035616682a3043605a42d384571d1e405a03fc6f30ce21eb446a872f0c0e3f2c35886b50896113422387a90f0a1e9c41187a50f9e0e8c22a8a5f122e245454b8a8f0232137c1858609098216dc41591d710de29dc40c8071015e01fc06a44558c0e1bcc7eb88cb0c2e2e5c4d289a723ae1c445ba43678e86087c2f985a30ccd0b4e047830d153202dc59086f502321f1c3d387a90f5a208c3c288d5115e3f5c829872f088e11342258b99175e181c8d28b8d0986126c1c6927d16ee01c41af83a701a90afe27c9068811f023c1698851057d0b4e1668455022611d47d18142857f2c3c2208a64811f12f404788611046217440a86d708ea0d9c21f82990d7a0c3413282a305ce21cc9118a5914ba0afc5308e4b14ae01c41908fcf1f950afe25e808f10ba488c43986f310be1f3c2eb85490e1a0afc33f87f90fd20a5c68f82d28daf0b3439984558cde469a1b3c4bd1d920c361868ed908a90c3676c9168854b398438f42998532052c151821b06190a6614c82a515c2214455942a585320d9c36b86f3149a02dc0a387ad11aa232c15a821f016e051c3d688d50f4e208c494892d125e24ac36282a320ea22bc3978ad3088e113435a86b10c2e0a943888ac48daf12f414c8367059a0a8c23a84e310c2208c77786d7056a1d0c5f28f3f0d5611344218723148a19bc038871f148e0d7c076831f0642)) (q (ReplayFast.packedGroup 6 0x4c4f244718026195a234c01314fd112e00988de8887004c310443980263baa214c0131e89101600985c2876f004c9354367802633ba1aec013225d0d56009888486a7004c50140a5802602921a1c0131ed90c760098c688637004c76f41878026061a18cc0131d3d0c360098e72858f004c728426b80261492012c013004909a60708e8683ef17c404141f1a01e020a0f4c5310105076632f81b283ab0edc04141bb83e2020a05dd11b010501a635b80ba8047142c313402180e21b4200dc0130e42498426484850ad1004e0118069004201fc009896f21fa257423f89ad052a347c4c040138042004c00d90fd08fe01dc4ae81bb00fe05340ec81d512ad076603f802112ba01a40a68c1c83ab1a2c82d41bb8042257428881bb00fe01a401084390a321d4c0ea90fd08fe07642d4841f13021b244dc41d9804210e418c80130a32144400d846708fe01dc2d4841f1c62388c638876720ae0d6c303897112fa085c02141d5887201fc3a98511037614742fd802112de256c4b58f931326107a0ddc07f00d200844ae84cf03ee02a418685cd03b206ec4b789630c9a25aa0ddc405037607520ecc07f004243f4202847f12ae06ec4c041d5899e008487e847f12ba13340348981135a0d744dc41bb80d20a5486d40a98152020a03ec07f0e9901a621c8023137a008418c90fd12ba119c4d584bd13ce19fc03f896d1f32217c3e78c5912a1008e2218021940a008c2148020808b17cc041402184d610e4011831d00fe0764022802112de25b44af895b0d0a0f844ab8069037649f2034c26b00fe00844b7843912da257c342804512b6148428886a90a3a17ec3a98eed12d50086202804504d6008c18c831d063601f403489a3131e084401083ff04d21c3c3f68653147e2602034c06923d607620ddc607108a0762021c0431f9101f628e85190c4a0764034847306ce09ac270885d102a01f457289b880fb10e4135807f03b20d9c034847309c2217440a87530a22011428e85fb0a421aa448d807d1196267a03ec47309c2217440a83190d0a38b4720807d1196262a03ec2c7015a0eb455e4069808a076421c826b134226f44c6846900d226d4821835310b901a60ec8439134211a413589bd00460c741088f9910ba21a440a878900d20b1c93e80ad01b625fa034c6070b110116267851d0a2209ac0f485fd0b9a0e8c21c80a906aa01140348343136901a629084390a2209ac35485190b5201fc3a98e3d195207641b3847309c2217c3e7806912d626e44cf91bb129101a618c8e2d0a5a16044ab80691182085c03e8d731b9a07546d040458a22146421c85a900fe09ac3a981d906ce0c6428e844b068611cc23881bb1c4e329401984e11df2218c44d91f90c0e011416391ef1b3d0d9e13584b9097a268a1a1c1d9087201fc4d0896d068625fa0ecc49b03b207a61b3808283b310e4135807f12c6137c4d482171356122429085110d521d4c6e6849b0a3a14642fe81eb03b207a41aa8e9320ae38f226fc49b099f008c8d28082893710e4135807f133a26ac24485210a221aa44c4849b0e9a008c18c8e2d064238dc20489768937262421c89ab04d612244d6807f0a421444354851d135217ec3a98eec88e309ac2c081ba889709ac21c8837136910ce69e84f11c4d09ae011826b140a10a6205893a84d709ac214808284d7112c3318873128a09ac914885d0c0e10cc7f74455833243ba225c4390eda26aa21ec4c9231110e6225843900fe281421e89770026006c03b8455029a416a22ac96300e2115433284050422053461c44558ece31c432884050422314a225c90d140910f60118319141110e623a9211218a234c3978607058e02b48634433815a0b1a214c5f906cd0fa637990c286cf02a4186435580460c6418e84d501523ff21a9c81511950d0e038821700460c7418d8e4d0cfa218c056889b23d20ffa188c6f30f410c3626a922085b306640fa40b181c202c2165c2d9010507d60fa808284d7198c27241f7923601fe03f8082836707dc04141a78d3e0b2c1314151819e431a0a5c15102aa09aa041c0831db2069c0d9814b08fe10fc0418a1511ae41aa0a5c083034e06cc3948343097a21cc21f814a861713440cc910885f7178483542cf83321fc2166c1991a5d0aee38282bd0e9e34ba0d3c9ff010505b607685eb15b21e3c906843482973b644fb40ff82da16c2041c1a701fe0b3c1668777034e03fc37982cf0d5a0aec041814b01c2132c09c81131e710b3e0d382bb01061f144fb81a70576020c3e280ff0de6052c2ca80e10f8e2ee43d6879711aa1c7c39780ed0c0e04d41678769220a28ec26f8a28859f069c15d80830f8a052c2ca8071059e06cc1a880e1147a287a167c1a7059e0aee1858311061a0bec48188ff034e03fc3798a1508260aec514834709f61bbc46c83550f5a1f9446a85a50e5e44bc303839f07ed0aee15d81a686230bec18682e7034e03fc38284cb0e9628ec1858a152312167a187c5a70f3d0bee1738821034e0c3c17d80ff1e1627d215dc0ff0de60aea17dc1a701fe0bec0a387ad11aa232c27d430f890a132c3a08e7f0bc63f542058f150e920c3c4ed89dd25062762187c0ff0de6132c070828f0ff6180c7708f190d6e1e847ed88d302aa044c2498797041e02b41878311027a22a40d9846f10360c5402b43118256) (ReplayFast.packedGroup 6 0x12b4110830c86bb1a6c2cc840485270a4c55f435781460092084c199021104f60cc813c862b135c87242f98d2a061a179c1351cba00f418641d983b207ba04cc099206606ea173c5d70b5a1764427861c85c70cf41fe406f85de3cc43ff880309322054777806f0e590b4e7ad85e2859702a416942bf8b32122206ac2cb01a9006e39b801a850b164c2f6424b85960afa10dc4c10509083603f82e28113056404441f182b6083207fc2a701fd05ce0ae867704d505560cc87208263066417c412583321672070c321105a21047f486e280af11bc098828f0c060c540aa80568043008409284cb1e2a185c26e80e102e607c45bf80710da22a820f8c29502520d5a0b9c0e102e6008409284cb1e2a185c48589d315ae2b1c9418ad081c31cd410d81f1024a132c78a861701c207dc390867f1e7a2c4c58692831601086e0b9812509963c5407086f91f3e1f1c3d688d5091e07dc10e872f09661bfc30386670fd6168c2c780130032056449885f70a6107c609281cd08160384247821d084207c40ab8442840b44b43214173804204942658f150c2e05cc233844509e6102c1028a2116ca44dc5b7417382e6081639a812509963c548588a21051e1bbc3b98b0082e7008409284cb1e2a185c26e817314422d940948b7e82e7168c2af8eef051e044450b806b02e616da0a5c14b09261244770414b8d6e20742af41319df6124c20b4021899600840928f150d8a052c7ea84851216185c0628131040a29f451084110d7a291a102c21105ce02dc3778cd5198e0a3448782f28263132c01081251e2a1b140a58485121601c451092830da21d245244021824a132c78a813102961c14173861701c2081401088910816086c17082bd1bd5008609284cb1e2a185c070835d04960c840108a9286bb466c45f83351f020ccc0d982d7801a42a2125ce230816031489c8cd8840b1c1416b824b100d04c6382861709ba04a416b9233100d0496098873b0e8203843128a2b024a2ca43f2835d043a08140e6862d16250d763a0828d0c9108164a681690376188432a80a3014e115c01241258c2e04c43128a2b01c21be45dc904d023222ec3f7820509860af47858ebb18523b9c3f98125041e19fc2e6828d044a06fc881825f037607d445f812b1a4e2f3c50d42058fca04c439d874101c226ec783844d226e2e8410e829b02d2073410281bb0146029c32a835d043118963a0873b026218941468a2b0d8e450c324c6ef14c518963a0873b0262137409482e705be1b1c3128627857a0d62312cab1051e223a310c62103dd0d5e3778a848263185c31288070e760d5c919813086af185c31288070e761d045ca824b86ae2e541258b0c8c4b1cec3a0861705af0b5c881867f1e7a2e547638b0c84970af48a1828d04950b5e5418a8524660b5c403414b8c2e189c312890b090a10fc0a5874915822b0c316d137017211340a38e5b1f95052e3798fdb051e1e2c05c814b12e6015c5b346278e8218965808ec714f1188632e81b2878f0e5c26383c68c33186c7ec87308c2f038402280a9043a05a40fc45fd98be31d43848c728bf30c8456686e2839b172420581cd012642348e341cd8bf20d3c229840b01c2056c26584f3039a19440eb85fc839b102c2fc8453099613cc1a780e102b607340e786450bfb0fec258839f0bea04f20e6c5f908a6102c26584f3039a19242e483fa839b102c33485c501c205a40e6416f814e05bc0fc45f9881617241fc45f7907618b403b45f581f203d401245f388e20f5a044c08900c60092106c56704190fb634d858287430fb41d043c780be0f1c03b405f80b2017a2f8ce330c6638d22f6c2a1130917ae347921d0196323a2f4c64120c2139a2f3c7791cf904ee0cc813a8bcb02a4238866c8bc72b7421f87508bc31ae435d8343058e1c9a001c199000510ee0cc88b482931cdc21d40838292020a24dc49b0105035606a808285530aa4041447388e6020a169c2d30105176e80b80828b87186404142298452020a2dbc9cf010511a623480828897112c04142d585aa020a2d4d2650105167e4538082884310840414597a052020a2cacbdd010516268d380828ac7158c04145859f56020a1e8c3d1010510a621480828b03437404145018a02020a2bece5301050ede1db80828ad349140414565a08a020a2a7c9350105153649380828a9346d4041448f891e020a298d1190105149688f80828a43419c041451da026020a28cce9101050b1e16380828a2317a404144fb8bce020a0f6c1ed010507960f2808282df05bc04141db83b6020a0f1c1e3010507ae0f58082814f029c04141dd83ba020a0ebc1d70105028e051808282d305a404144f98bca020a10ec21d010507e60fc808289c317dc04144df8bea020a262c5ed010505c60b8808283df07bc041424b88de41343f9858b044a092c04144718bf2020a21dc891098a11f40708ef70d3241c436c84df04d21c84024870107863ef4238843a8027004c04144df81c2417435190ea80af1bcc02b87a0871701c45be42bb80fe2d540cc8b1f07162ec40a682ba87172c7c3e387ad11aa0e2c58f87c70f5a23547958baf0d361e9c7778083053a09cc7d5886516e905260a48260899f1f7c81642bf857e020a266c1990271126e26b91c8891310e43754431886237f2106c5c504d5004e009820c88e7))) (q (q (ReplayFast.packedGroup 6 0x1fc0cf872710a22ba20cfc07f0e7a2cac0cf86dd14ce1ade05c88d90c36408a0cfc07f0e7a2cac0cf807f0d6e2cd439e8b2b12162cc42eb850314cd1ade03f873f0e861adc9348ab48e8701fc7838ae88e7f01fc39e8b2b033f067c599473d80fe1cf459a86171662260c53343e987d21f1a39ec07f0e7a100c30b8b311fa62ccc356827f14cd1cf603f86171662344436e47398d360a9c00d424988e20922326c7390d8a19343934739a37a1c9a319c5a3054e05a43194619817a1862267c28f099d1c9e03f8727165d1cce03f814c8e6312bc22b472780fe2bf43e387ad11aa3cac5bb90b1158a0a740a68a7705c241a4337821d05750d5e0538356843305a410c4725857a0b32391c07f0ea6000a36ec72316da1b7457c472380fe2cb48be8a748dbb01fc59687c70f4a1eb43e788d50dba2da40108b6b21623754561843f24d22d9c5b784c1057a22ac78546dd8f8e031c42e8e4d087e2d9a149c07f0525063e278818e8ca30d441d183210cae194236dc6b90dba1b6c11a825c8e4319ec33a82608e2b05a42c1471181523ae2377c0e90eb247ca372c15702b6092a36cc4b102790d76153835c8a5b1284259813a839702a42c4868b03fa15040e5419d809e0674318852c85b7024c929419983320b6a101c199040507660cc81d88c4b06643124139833204e207dc19901f51b5e0cc91da862b066418a448f8332123a27fc19909fd1b1e0cc91ca83ff06640ff42f383320bca0b7c19902dd17f60cc85fc8133066404c40838332020a0f4c19903d114860cc85208a3b066428e45e18332178205dc199017515f60cc857c8037066400d42578332095a0eac19903a90aa60cc82a8845b066411640138332004a2edc1990bb5170e0cc85c28bff06642ff46bb833223c2115c1990455062e0cc818a8d4706647b54589833216221e8c19907a116360cc858c8d3306647a4469383322642347c1991cb91a2e0cc90068d0b06645e54449833211222b4c1990ad107e60cc81f88cef06644ba46718332443221bc199086d19be0cc91cc8caf06647db4581833216020f7c19903dd0a1e0cc82868633066418c4651833237c22b8c1991bd9156e0cc8cca8a5b0664700445b833234b20d9c199036510c60cc8cfc837706640dd441f8332379a1d0c1991a490e6e0cc8bfe860706646d542f5833235e2160c19919250a660cc8d5a846f066462d4209833234720fac1991b19076e0cc8df4833b06646fc418f8332317a0bec199199d054e0cc8dea826b0e6c89e40e9872e485a06cc15d04c102360cc813523ce148202ac19902a5013e0cc80d91b5a015466680cd192a02a40cc8055199a03646d680cd192a02340ed8d8f033a033c62e804f1bf606a46fb85711bfe193c03f841f20f20d446f7852d031e35ec2ad82c10eaa21dc10b85870d8a36dc14c408d8332013c6fd80d91b5a015466680cd192a06740dd808d0742357469580cf18ba15c46ff864f00fe300460180e9083e0d441b9812b011637bc678874f22a21c5421840e9833203646d68055199a03340548c9480ab06640278dfb033a15c46ff864f01b20fc4812841d07460d440748d5d03f20f1402a40e98332067406c8dad009e37ec074830318ba076c0be40e98332013c6fd8571033a37fc327902501b202a40fa4055918237ba027c169033203a46bd80d903f2013c182805518b903a60cc804f01b23a140fc4055833203640fc8dad033a357417a80e900a903660cc8236809f066466682091b5a013c0678c5c80ab0664338404f833208246d6866f1aba067402a804f00ba35ec06c87bd0f6205946f788e9174a37da02ac199033a0154337803b041236b46ae86511bee01dc0cc8656833b06646f94055833237cc0cc866f041236b46ae8055033a01746fb852f0152116c6f781650f72215c84e83510ced01560cc866f041236b46668d5d1af6015406c87bd0f6206640b28def078a0dcc33bc571083d195e1a883730a5e42746f78879007248f2104c1990cde333433b8c5d03ae363c10487c90f7e06640ca86568cef01ac0cc8ccd0cde357462e8df303ae363c10487c91d4e19c65e68df711d205946f7466f8332333464a866f033207e40d78199192a19bc0cc81f9032a06646ae8df7192a00c46bd8c3f213119be0658c5c8cd30d448654657a13235ea328c1990cc237fa326ced9160119260cc8d288a630984131867b0a61115e0cc84568c8731941d68c6a8c6708740de43bb8c8638ec71c86331b8d0e861dd83a08c8749246e486310c6e372a18ec29d063a08c412e46258a26147c2fd848e8c4335d46bb84f11a0904e605d831b027118766308e0506b63822301cabf13fa2d622fbc6930d4609aa2f8c5c51da916764e2859d0c6e18cc709459d8b3a38422f6c4812449178e37986f915ed16b66598cb70c6232d22cec6351c2d105e26a84168b2f066464b458f8be237120ffc59708e207fa29cc5bb0e0514c614d823489ff07bc27f81f8892714e429d8e248923303c60986311821123e0ab815b0375122613084e9046903ee268800b01f604e2233c4851dfd04fe34a82c6827304d409c813f0619115e26b8726803b04cc3b1801d03e50a6614c8b3a888b1af424286ec805700ac7d944438dda094c372442181ba1e144318e4485db06bc17642a5854a051a1f5c83d07d5105e05483da880b) (ReplayFast.packedGroup 6 0x32746128c9f070a1c62421c21d05361b5a203c407006d077e0ef8db88d0f11e43438434846f30cc2788c30831f063c11b483b99f630dc0678caa907308740b48580906f05c40fc482981520232410c2a704b5207635e85a88c3b1874137481b922200da40cc5f506310d6e6dd835b1b7d0b0611b82c10ab51d2e21f874a8cef13440fe867702791b8637081b88583032c1604387870e00da025c04b1ff622fa207c40f006d205e8c4803681a308dc0688302902707e42a287709023196c257480f80fa1b5a400c0990f211fee25084b309991fde65880cb1909037e06f8164813306ec04c871709691c661ad80368ae714840b485728acb02a438c85648fe73fec01b47f18cfe15323b8c1f9208207ba2b5c7d1006d11ce039803684bf0a742cc8519170e02a41aa831f1d7e10d42c880ed08e608c412f43558152150c1eb877107aa0c242258355095215aa3f6c0ed02790f8e37984c107c61c3407688bb0a42031c7e247eb93be1f1a3f4c03b043d1f8e17088ac851304ec10f811f051217d2283c7e50a4a02ec170850700491f7e4508e46868f0d1c01b43cf8d4e3ab416789e7079e21b23eecf89006d1f6624180368faf447401b47d38bca16a40d047cd8c1a1f543a8461f8cda0312138c75d173a3f4c1388f0b16210736205861f0cad00fe0e6803e8bc7098413c8262807f05a401f821d037501fe03f85e28c0701fc30147cb80fe2722169c07f05a5095e03f82568f8b01fc5f6455980fe156217fc07f05fd1f0e03f8bea88ef01fc23b47c180fe243a3dfc07f1e6d1ef603f8bd48f6701fc4b347a180fe25923cdc07f12d11e2e03f89608ef301fc55f477580fe2cda3b9c07f167d1dbe03f8ab68edb01fc59e476980fe2cea3b3c07f12b11d9603f8b488ec701fc5a1475d80fe2d1a3acc07f14d51d5e03f8aec8eab01fc55c475380fe2d123a8c07f15dd1d3e03f8b4c8e9b01fc5a8474b80fe1d4a3a4c07f16951c9e03f8b5c8e4b01fc5ac46dd80fe2d4a32ec07f16bd195e03f8b408cab01fc57a464d80fe2a8a322c07f15d5183603f8af08c1301fc49945a980fe1d2a257c07f0e9d125603f875085c301fc170446180fe29ca22fc07f14a9102e03f8a68873f01fc536431b80fe29ba183c07f14850b6e03f8b5a859701fc5ab426780fe2d3a119c07f15ed03ae03f8af280ef01fc55d403f80fe0b84205803f0caa383a01fc40b00ee185c01f87d11122466c01b807f05c2187203bc40b0cba191403b816903de03ac16d83fa81d717240f74077807e197403b81ed1d0a06da03bc40b007e1f44322865d07fa0fec183834f069a12bc258903d08be118422981ed098a13e43a08429059604ac1ab81c50466094c0b980ea807f102c01f803b092a191403b803f092a19141828f42807f102c30b84c5007e22443cf816904ce0874335862b03dd00fe262840b0c2e197432281d50b5200fc26580771e861e7c93e8059073e0c6c18c407780ee40541a783fc8b5319740f7864509f216a400681d28b53343c2058f4307fa0d3c03b449580fe465220cc0450c2e135405483d90e6608b2120c48704810fae15382be8273134409c43df84e600da173c5ff0cb6310216fc1690536098a137c385006d086624f84af232102f67eb8499017905167c18036817b02f47eb814504de12543d4844d07d5077e51c8d0c833f0e5c0c5cfa9006d05b603f8a70829b15fc02941178b9a19b201bc18b006e045c393875f0e91045e03f814d0c5e062c16981171c9a1d6208bc07f029a062c31782d3203a062c26b814d08ea00dc49b893915f612e4726920f242243149148c3510ba217c469872d0c1218340898115022e3fbc2c586b102da13320a6c14d09ba1d520a6c07f0316053457f82d3215a2dc20c5c07f03be062c3a580370432067c5bf8b03207247ea10cc19f183a0b7c166418b80fe077c01b8219099611dc0cf85a9031610641ef864d12f225ec57f8b6317720af41f48f071d8e22ec35a86b105ce30a2326c19f042e260c7858a568317121426584d9006e46a40cf86dd0de600dc05d85890152044c256821f02863ce491b80ed0f4e1aac223860f1dde05e457f810d057a062c78545a99606077c5be87c70f5a23548348a7a84331c9c326821905be16a421f875c8b53067c326821905be077c39382bd15fe10fc57d8e4d10ba20543b142df833e2dfc15e8b00843301fc0ef874f006e0b320efc1df029b08740a641df80fe00dc0cf80210c9a1d345bf87251601053601b814d043e03e42d182a7043105362d182a702d2077a01bc14d0eae067c8e8807f033e1d5c39987490d8a10fc3b2903924d2006c39b869b0b520b7c146865702323c1c7038e1d088e1ac401b8e888ecb1d2421f819f0f8e1eb446a87a50b161d5c8a182bd1f960a343f98447044a085c5b88169098211aa068c0d105811d8e4658a568ebb2c0c8568b728eb3214457d4757829a1d6457f875d0eae1c9a3aec749033e2bfc6d28aa524d22c0c4c18a568eb304640cf8f0b0df21d245dc87ff05de0a343ac872700362df48298a7a80371a6c2cc801a8eb301fc3e9414d80fe067c010814c8eaf484c52b4749833e1d243ab802116f63e7c57f47578e4e1d56326885116011d260cf87e11602046437c905314f11d1e5ec8c0d123e2fea3a2c0cd1f911d0e054873f808a1cf60b481f8833f)) (q (ReplayFast.packedGroup 6 0x100c1cb80a90cda38a4069c5cd0a3219fc1f140d1814a01bc041842f01aa132c00485a901a2100c1cb81a10c0e48dc0548113026103460418013014a48cc5ce80bd1539029600480d5002601bc05285a9176a39941c58204814b002406a80a500d60e2c2d387d101a1029600480a501a303645cf40a580de035400480830026029473691d7015a181c0a387ad11aa375459340a5806e288415a80d9173e029405b8a9e814b100c1e38397090a414435e8037136e10bc0a382a50f4e1ea40768eef0f0a3c3414e81a703ce0344069809b1c5219c4005816b0612029437081830895034610782e90152034206cc0bd153d01be009806f010603fc02b82b480df035426e806f00e200dc0358009172604a45da85a70fa203645cf40ff81aa13740378071006e020c2178009022a2e4c59384bf0252046437c8bb522f203fc5cf411581aa01bc03880370026020c2658009022a16a48c49233164a04b45c841158026020c26080d500de01c401b842f04e603fc33f87eb162202f4530406f80260354037828f056a0a540418009022a2ed45938485172612fc237842f02321f1c37c91790f4a1e9c5cf858b104603fc01b83210dc611741b141158026035417086270da2298207fc4850d7a0744187406f80260354041800901fe01ba083c60b1df903fe23781110f2e031c0a380cd230211bc0888797018e050c08a8499092e12340a380b3017202bc05687c71dde200c3cc858b105e2054895872d05d6181c2ae86b116160ed41d885f90bb217441898323006e3ebc735899480df01bc00940e7853a041c222401380121c9c379808301aa039c07f8e65081a16a400982b51fb602b405c8e6d0eb9004e260846f04e619fc0098841015210da07fc0e70106035426e80090f961c9c2d3876d0de603fc03587d1029103fe2d3876d08de10bc07f869f0f3e05263ae86b7063503fe2d38483170e0ad42af8fdb1dde02e4086875d01da03fc3cf4107820e119a075cefb1e32044c24b882d1ec604f2073c0090e4e020c01b8071084611bc0a486f309821e843cd80e7089a1ad435880eb07d22ee435f881f0b661c1a0a4c6f30d5a039a041c08300121c9c13380eb110210fc16d40e7915e0c6a041c00901062eac58c8a911e15020e06a84dd001210fc87c91030b520c7c33f80830f8e1e943d387cf1046039c732803700e211e41af844d1e0d039e18b8b911d762ed206cc6b7153d035600484af05c21ccc69d400981ce00243d984d70026217406c81510de212cc07581190f8e1e940df87370292099c0e2876d04da1d748c480371e1a0a3406a41c589ae02a423882031cca14848658154837f054400480eb0f8e1eb446a86f11ffe0b6a0a8c0090026217406c84dd02a20b6c356831b0f96179430c875c82a31cdc34d826881ab006c06a40e780121e5c009c0c70025036672382ba81ab002415d87331c9a0f3c133401391b20c6a004c0130012036427784f10e6e137416980e7164a2ea43e38bb90df211bc3d6879711aa1cbc30380d501da03e438f810d006e01ac54e88c91fae09c43e9911281ab0024009873709ba039c59290b1056a0b4c14d8169209a1fbc37c811905be071412d8225057206fc0d980a701460352073c2d1062e3cf407687f081b3004c26e80d901ce0b4418b80ed0a99039e00480130e6e135c4d88b2521623c1c15a86ab0536141a06cc49b0a4a035600480130e6e19fc0418f3d21623c1c4d882b50d561f943f1802481073cf4592401380121254399869b092a159415d84d710a243149078b0b13fa12ec15a8c3504e6044c01b8865099900260a8815508e2137c26b8e9b0dfe035415d80090ce207b404180d900260c5c18a9269242a12142f082350c46039c252431782523e7c5854315964a42c416f82b48013054426b8e9b01aa0aec37f86f102aa11c426f80ed05a20b4c18a828d0b32006c0098b25175226cc4d78b9105aa154c7838119209a2ee42378509097e0894358858b0f2e0dec1c98391072a10d4086853700110c56168835d164a2ea4237927e81ab054426e8733062a0354076843b1281054618b847509ba135c3998369066e133434c920f03d6345c21d815102210cde1b4831709ba1ccc19b867f01da00bc3c78d3f241e250438f843b22a2078c6814369862e1374399833709ae19fc296821f232203b4017878f1a7e483c4a0871f087645440f28d02866f1ccc2b1431785760cdc169869b062e2e441b4843d173a1adc54e4369806e01c43688a9c862f135c0548e6508e207a418b8202866f19fc79e43178b2a3df2163c45921cd063e0c7822a85530c5c5db427d8b4e00da13cc413006d02f630d80bc84c3103401b42299936480466a40b599a232640658c6080e70d0c1638ff48097012c0208073066e3f047f382a901fa02d400b853080e7135c1b4837706e60e14025906500823fec76086c70a16143c28986a51fea12ac13e827904521ef43618073035611940fc80a306ae17d4073826084f30104832804b070a0dcc1bb83691ff63b04363829b04f909de13c827684fb1a9412e82630f7a3fd4255850f0aea09f45c385130a160d44424873b0e6602ec35985f49093125427a812b036612dc3828e0b17c222dc706438584ea3fec903435b870a00dc1ad8c528fef1fdc61e48458786477a370c6df0dc10f161e28ec08e33) (ReplayFast.packedGroup 6 0x11e4070830f042e07a411982252086108443083ad104d08ce119807f00da0c8c491873915650c8e070807100da49a43688a64861f0384004830f09760c520f4c21708f219042f481e884670384261830f0bae08ca187c0e100120c3c18ac02104490c3e004821d00da168c038847900fe410c430882306c60c7c1908f8f021a0a34076928921b209960c08aaa8467130c10b8ef90c8207a61128895113e132c0638787149e1c7c04d80ed1f8a04f2070c06d01c215e42d1827d001201c40f482330bae0994112830f0de6130c23c87990f3a1f3c412870d06c619fc18f832121d61d42187c0e10af201b413e85a3001209941128485099601c41878823113223bc22f430f88f20d8c18f8321021a15bc3a8426580da03842d180090af209f40f482330bae130c77c821508bd07a6038847900fe19340369269044a391443088231dde26641b183210ea10386036807f0c9a0a8435e80e100e207a41199269044a391442f88610b163bbc4cc87510dc619fc18441e981c209941128e4510be162c0f4867f061d07a6036807f0c9a0a8435e81e906121d42187c06d07c210fc3a84265898601b403f864d05421af44e9848500121bcc37585d70cfe1c3445d922308bd0386036807f0c9a0a8435e86090746015c375867f04ca08cc26180e108e601d418a82250996274c00486f30bae1c3445d88c50ab220d4203834703da0c7c017830f07650c56036807f0c9a182418a821d03010c56036807f0c9a0a8435e80570dda137437584af04cb1a6c03640e180da015c03f864d05420e8c13282250c6603841c3826f068e106a132c4c300da01fc32686bd0542015c375867f0746274c00486f30bae1c3445d8559080e0c5203fc33104ca01fc03684cb0e82185c01f834b0c8a4a0c3ab426580fe008419840e180da10fc3a884dd063e22fc3e685770bcd01fe198800900da0c8c78c8d11105a22543ab80e1080e0d1c7e9823300fe3bec7ed848d092e02b473483fd0c8a181c3a287e681c30c8c132806d1a221d5c78c8797041a11e4786871f02960d6414680ed067a006c506823300fe1d4477d8fdb092e02b40708e690c8901b61b9822500da3b6432a437386fa01b41198655070a002426e81290c8a17943ab87c307ce118c4e18373107a12644688e82870b135c01f873b0696118c3ab434b84f21f5a036c37d06960e4c4a5894f044a008400483851a222c4c2f28b0d14c6488c46c80b70f0222543d6806d11aa084a1c9c34b044a00843f08008871307b40258036870b00840048bc116510d2e26e837d1db22ca426b83851636393442e8869018e1e24399834b14c50e161be8ed91652298c108854f0fbe0a3466943818e660f3a1bec37d07020e1411280090e0a01f41c484bd08ea177c39988428717134407e813c871347ac112438587020df41c1c02100110df61be83818de6195435688af08bd0dfe13087d686fb1f844c18a6286f7042409e84b1023e11941fc8103017d0de6035803686ef382c8bf8db086e73dec0a08757015a0d1c73442138426184439786f70d1a3b5c31f863d0d6a14a48948c6e86e30e5c174436f8982238a1b4c071080d0d9610680c519a10d4630b80088697452c89a8113013604ea1a4c8bf0b623b0215ac00902620ad219cc4d70e66133219bc00905c218a4928860f0c22296a19ac63300110cce2a58204866327f4112430f81360c6216ac0a90155042e40188051dde1e14085830f01b90ad60c18285868e07b2112c225164211ec3068295050a297c10882d4850b18341128b21052a2c8c86d8a5e830305a414287e5054e168c0da818106ae07bc0fc85bf056a10a2112c733044a2c8c153860d14be0b844c1866f065f087400442d589ae1ab474582ef0cfe1ffc40a8fff0de2115c74d81f7092901be03781ec844b1cd4306869b054e0b54112832f155a0f7c39a80091a46297a197c009042e133a196c69b095d0cae2bc81ec8647085c6d2431d868e0ff218dc27d062f015c18ac347006d01ce0b483ed01da1a6c34a86bd00e6074417d805685bf19fc16f41e7806e44440f3430f81361fb2184c1690daa0bae02b827d0dd50ba61a383f8803b048c00e40e18986038216dc4a708090b46758826e85771af436d42b9885e194215ac52306390a962f1848884e7184c2cb427188e219da09ac4d5026907a635e85ec838b07a40e2426d808e0f12133c52f092503ee00880fa84bf0d4420e425b86a20cca102c3510671080e1a88334806f0e2401b41ed870200da0f3c383006d06fe1988036834f100401b4183881200da0b5c371006d05461b9803682930cac01b414786ca00da0a1c5a5006d04c62d0803680eb01d401b412d865e00da08ac32d006d041e2c8803681ff166c01b40d986f200da06ac37f006d034e1b7803681a30df401b40a588fe00da041c34b006d01be1a4803680af121c01b4013851e041a004c06f00260354041846f001202942608057056a0344732840d0b5202a4139867f086e0f8c42085cd018e488c33690b7028d034604180d50026029403780d108de015c15a829d01b21af4242803700e2132c26c80d30da203fc33f8b870af23fe454440ff890a01c426087610fd603b42a48b1109e21042069c29d098211bc21780d309621484076810d0ec21e6433f858b04bd034e054842f07b2034c7aa40d9885e)))) (q (q (q (ReplayFast.packedGroup 6 0x2274300812b003a1c8427c81f70e05030e005800d008e030c30040cf996e31140678d1486df343461e80cf19610d9e0dd8ecf03dd0b5e70a8e1b0c62386216ac4b1093e402c136813c83b3109c805810881f70d9c07d816903b20b5428684c50b0107661b382d701f605a40fc81d90a8e13e432d80ab008247bc300434b89a20d2a1b3c21d01f50b5e07d8169043a170a07dc0fb04aa0f0c1e082d686c72f0c5df80cb17910b5e05482e10e66087c09d86690d4612bc69d41cb83a61ccc05d40fb85ae151c1e182d50156096c005800d008211f407d84f103950b5e16b86690a960b5410f84f1099604f408f8671021205a40d984d9132e0b840e9851506c6002c02081cb817e072a1b1c54b040a02ac30b80090d42417c70c92510c622f8216ac04705a90b5e0b4910306c606cc26582d7017614940e9850d04090b5e0b4910306c606cc26c84f102aa0b8416b86170806187c004862906ce0814020822886cf14342a08e5903a6124409a42d784060b5c12d4363808e02a410143338d4e0cca1b0c63108b50a8e151800886bf24246598cb7116e32d2173c2e70e12033c65a4017802e03dc18c4355830600221a5c73302750d0606281ca867b10e42d443378cca0022192c32504dd0cc607e9158865b09e400443259cee366a191c03d05b50c5e5de8c9a862b191c010430f81fa0812175c69b09290b8e153827d037104c60988183062d01ce2e48072851336644608d5484f714bc029426782ba056c132c0210c8e054a12ec061017d092e3ec847d0409090666f8cdb0c623372119c20d0c561672118c49502a90896264873b069508560eb81e30495079e3ec834703cd00fe01f8008842700f48c7420b89e60fcc3ec41ed842e08543ac41e98eb20af454641d180420b040038bbb055612d42e48c5083970b84114416199a235846c981611afd06960b481ee821b05a408641438776199c004410d8bb6271a07cc65301b50386133816281b70b84699408f82860022046c53523b21ee43b585dd0b56160203fc4cb0fb213d2039d08d07ed01be349802080db04c40044043820e01ba010c02100861914054808f044a391c42e80c70e663f143474043811e0894723885d018e010c46c8906808701b406d80a9011e1ccc03f821f01f21a3c08e84d50086002410b808d044a01cc25782a10d7a1b9c2218325048e1a44120827b06ce112c7da407385421af434d80730afa1bac285824081b7010c004808f00fe036c10b808d03d201b206dc0210086002410b808f044a391c431889b10d21e244308eef1046217440a847500e2036c5278255015a01ec04d80e10afe04341af803301421dec3be8ea7077e390c0b4829914b2232c161410d867a0cfc0868b0501da0fe408bc49f0db1038623a863f1ec20d8430382e3160902360218009011e08947238863113621a43c488611dde208c23a802100da15e413e864100e2036c1b18a4f0b9a0d8403d8313063e00cc04d810d06820284076877b21b20234403893d0dd1023e03f806d24d2121415086bd00860024010843f02d2074404784670b3214641ef825d0dd6081411885790b2603845878a5917ce232a070c43f090a132c26c8355089613c40e5408f80da10fc03f848509960a8435e867f011e069407080a905c20a0c14484f100da02a403f9269008600240f68a6514ba344423783e3022e296a0f6c0a900fe01b493480430012184446c922304fe260c3d68841088e2c7446a843709161cba070c06d00fe49a4021800900422c3c4c18a58811f010c004802100da09f436f8071011e0dd452c408f80da1214828833680ff010c004802100fe2a9c0478d111552179455989831481023e03f8021154e01b411284751c8e217c430858b1dde10fc15381690ae62aac07684b908d6416412386b90e3e0baa021c21d00421d0c10e807f00da2a9c49f818080430084021808f01c201b413e81e980ae0694150832d1179038603682a104fa08749448180811f0084112804301c201fc5208211011e002410e820d208e2aa40c18db0811f01fc0708021044a11d4821885d124a2484431889b102a010c109402180da010c13e805701c201fc0f480210012023c52041e980da010c07083a313a6002410b81e90bae01b413e82a100ae22f493489d30d7a132c26c82e1066e101c1a3837703da00bc1bd41e980da274c021827d24d22994004806d00ae023e19b8375080e0d1c1bc404380da010c3cb8eef018e21848358225061e49a404780e100da010c777886120d6089418789d30012085c15084850f3a226c2eb86410af20c52021c47900fe01b419182252086217c2c58043087e0a9c0b486d51555010e070847906460894821885f0b1608cc1328009042e010c30380710cfa02b41d1825503d21c142bc8331095e01b415080090e0a0e8c7c98c71034a46340ca84810daa082c52e4331801212bc15143238466099400481e90af201b4242830f05420c5645e867f00da175c26186f30e1a22ec4628815108e232c371843f14b90c3e070807100fe1b4452042fb864219fc1b7426581c20c5410e81e90af211e403f806d2086217c2c5843f054e05a494486d504c908ce03f806d0466002410e87351566254c0c0423380e2038411986d100da01fc5329269148108ce0708225042e01c4210809b05f603b412b41e980e2) (ReplayFast.packedGroup 6 0x84017868b02d2100c13083a3138e08ac10783dd009a01c46178c2d1856021c610404d80e202dc10081e8808b03dc0c74003805e0114001804d0e661a2c0f28083021901363998063036614442708067009a095c0018045081e162404c80d1007a0b6c19e8d02813301140d3804d018a30dc65580cb18fd020e23982f280c71ccc26a802f00c50136026802f00ce011420783a3118212bc703404d8e66135405d815f008a069c062820d009a020c239855680cf0114207802f0afa0bac0ff40638d1602ec664404d8006011426a802f0bea206403a804c8007055c0ad81b30dca0574022802f0746204400182890042163415588c11ba5011639984d5005e011412f839707b611c44088063043e00f48c7805924be018c022825f072e135401783db00120e8c0f283dd035e351c6818d09029a321a031c4d5005e011412f839707b61734399809900c608d44e34063808a026426a8733017600bc12f839707b60fc408683dd017e018c033409989aa00bc022825f072e0f6c2388810808b00bc02287330d15019e170806680f7127425483d48087015c021403580920c3a000c03501520e8c017812d00e202640008c25006201ec8b080a0813300d4054802f00820264124810306661cc204cc0350082463c00a802f015204b405691f3026a05440b480990a8e051e0e981b2813300640208099040904d600480b909aa485489c820b0d9206bc6e2412d801200d4054802f026a051c0968891034208140628148828f00640ac801f0022056c05f918f197e31ec66f8cbd049a30c209ac5470a82187c120412d89b200bc0a88065028e13bc292824a80cb47cc7df845900ca0d3405f826b012604d433d82e1025a00820a8c4d5015214441454147815203140178035028e05260208144828f03145e384d9040a09c419e8139028b01c461841398442463a01ac0a900120e8c0178145033e031409c85eb006a331466f82370c6a036466d4035805e03142f581690172314c6478d5701b201ec01880351b7d02e605c81ec827300bc0cf80c505c21354054802f02720f742e483d8827302a40178169016a06540b0412d9b9e107c1558d92820b1ccc06d410388e2012a07dc66b0545034e23e873281330cf42b040679936386c6318d81049a365202ac06705020412017c2e101f600bc2038055018a13c4265827904c213640b5815101a6026408182291d9e04ac091801d1d6e1c6c5c24103884e3b3c1b140f782fa032c2cb4099801218a416b40558132015407d802f080e09e40b5862900120bfc0a4409981f6034c01784cb09ee02ec13c840704c213640a3815102d2332407b81ef06ce109c04c81271d6e1c743128139025a040c40e8464825b0314106836e8133109c04c8b8481ef03ec01782610259015607d80d3005e132c27b80bb080e09e413084d902a205a407b8055025b07ac18a40558a8e002410b8021199207bc1b384271002049c0628eb700aa1c7415e8909195903de07d802f04f20024203826102d604b4314814901ee13740c18129017244e43af81e90041060e0c18909057a00820c1c75f0d1a44e20a4c0c50b5904b60628009025a18a42d6412d816e02e453e40f78c920d84027402f825a03dc07d80d3005e1ccc14d8729041a01f469d412d887e00ba07bc02f087e03ec017814902a205a40b581bd043a106c26d883f037203dc0df812d084e051c0698183023a049c18680891d72019c2ab81850ce611920c1c02f0e660c2a07bc02f01871ccc167402f81ee09b428580a3015200bc06180fb028e05440b48733022a060c22b84d70e6215a4332841b092a07ec1ff80bf00c60b8a0c1c733022a03dc136802f018603ec0b5815102d2072c2ff81831a8a352c6808bcd0f72215c1b68d4f0c9e3a820c1c0fb02a205ac061802f0e6604540e582310012060c33280c500aa1c241738d1284631ccc08a81d98c5e12ba0e5c733095e060c32780c506bd04561708d3a81ef030c07d814702d206cc08a81cb034e3b0416a800b001a02fc1ff85c501ed072e3de81150602106c1dc83c101f6030c017816903b206cc0a881cb096a171c07b41cb8d4612bc1a0411582d2030c0fc821d022a05a4061850d039606ca08ac0fb022a106c0b480c30366051c24f86810a1a47ba07bc0f72016095a07bc0fb018600bc180816b02a2034c0d380f707d608c207bc0c5095e000c07b89090e6632e20ecc1510956076422b81a7095e03141b1402f8a9609b412b854b04da0b8407d8151005e069c19880c502421fda198c7330d1d0c06061816904da08740fc4273997631340658c8a81ef17f413980cb0601030e2a3833104da03f406180f70a8e09b407d818307863ae438e874a86630f0c39983158662087a07bc3c301ee3b3c8ac825681ef03ec06181830786151c0a380d301ee09dc39485fa84ef16e41ce42358b3e31240658cb881ef03dc0f580fb01860f7421381510006136c0b5814701a605a41b981b90696047c170811d017e0c541e6867904ee08d21b9c06302b21ccc09c40f781f606fc21380c30306136c1e1854702d60544069816906e613441bb83ef036e022408e80f70f2239c438d8eb686ef134421384db113a048c394879086e703ec0a881690bb61802061c3c301f6054420d865f0cb6030c422842701f605441e1841b0cbe196c0b480c50f7a)) (q (ReplayFast.packedGroup 6 0x40488085006a192c33182df000211ec01a864b09c621844258f288123008401a8733052a0af414d8208810b03b414a8085000200d43258663021d021e000806b052a1b1401a80850c2a198c7c74085806a1ccc60e407b89ae165203cc32f01820a9c0b486ed01a207e2033c32f014e05a4013406588822a52030c001006a0a7a02fc001006a17ba026c4bb0099014e892840a809b21cc01040479e320c1a01fc001097a12ec32b403790a2008201ac001006e137401f80350252118c11283830cad00d6000803f099600d40a4803707061dcc32e802110f6089201fc383099600d40a484dd006e00fc0948041817a05b201fc0010e0a132c01a8149070607343b94037899600d40a4803f006e0e0c3b24037800200fc26e8129006e1dd201ac383006900de8be8a7c806b0004196803f006a1dd419f8479026e118c945828d0ee615e4081844502961dba01ac32d099600fc26e8035025201c43b28103006e1d8c25f83210d0e03b40b880e70e9203ac3aa4037807e00d426e8129087e1d9201ad283065900ce03581308063000402382030156152c7744027837a06d402e918e8033000448c4009810e20da001c00100061da2002c0570569000e09482ca8003083400280a90012000c01380c5006a00041eb803707ba006466f8cc50c6a336a00cc0030152001401a800107ae00dc1ee816909aa0f541168199004e031426c8019007a138403d815103fa02e4018821509de00cc8c74037815206940028027018a05a426a803509b2000400c819505c2000c0b04035800a07f40ec80318152002400183a301f603246518e3102d20f746b5827b1b39009e001815109aa001405484db23e63efc7c6834f09c202fc00f8064800b07f400281d90006002471880a919460e8c0b48d6b006214bc0e080530f6e36743bf80a100f218aa00cc0a90012000c2a183d505a21c6425880cb03a1001684384c70152000c1cb866d07aa13840b480190082092c27a80270bb6247c00240278006131c054839707aa010402f918f06e1001600180a9098e0e5c1ea8019008219b4270824b00be05a401085db0356312c27980bf050e047c28884e1211200240fe819d00c614e415f83cb048e001200cc4c703fa000c01381a7015205a4074866d0bb6312c48f8018804f02a433685110fb5006600180a902d2002405a801907ea1f6401b40198152002400183a31c1232646c9814d1ac1002603381af0152000c00482c1018a00640424009815213540048003010a01347c682010033135400180a91f1a14f41cb83d5001205440fe8027012200d4256811f017e002c00c8061069e09140328567034100d626a800301523e3429e839707aa00d4290404d8042019c107808503fa000c02680c50289021613e802703fa018c0044027800605a46b583a301520544651803103c21edc3bf80270142367403c81d280cf0024042821903aa000c26a84f308a60dfc90a80a90e7a14f411885671f7e019c36641d58432021400180a903aa1b3402c873305e50866042800301520862048c4d903b1021605481a50152092426a8009000617241ea808501220002042c00903fa0762004c009000602140b480a9036617244e6400981520022106c003041908666e282b71945085600183a31aae23046dd41fd88e2000c126821503fa08641a883308433000c126821508e2134c7c685f30432421c000421989a6000c238824d042a0f64398869b008a0862126c471049302a439e40038152000a019c62f0065002639f8008800318bc00042458c5e0cf2120c62f04a908de317841481e718bc079418183020022098c131001108d6317841a846318bc82f40f981f20022112c225001108ae3178812845320e4004421d8c5e1dc2106c419001108163178722840318bc37741ff8c5e18920fdc62f05a507de2db800883db147400441e988d200220e5c1f700110716317836a837f18bc5c241b99b6600220d3c62f08ed06863178244833f18bc750419d8c5e145a0c7c62f07a106163178790830710a4004417d8c5e1efa0b8c7350011057e387800882bb18bc7f941598c5e0ef20abc62f22f5054e317917082933f5400441358c5e12da096c4f90011040e3a0800881ef198400440d18cb60022060c5a30011021e2628008810b196400440638c5e16a2022c62f092900161cd800505562ff2019c019067a0882011c1a9035e07e2001c02f0006098402280990046021c2888399082d008e001826108060114033806b00c6185c004802f0746149c2708171004620a434581f901da13c40d781950aa2067433f80c1121200cc71f8d711c561c2c3b08792806700cc3188d6f194e02146c44033886635b46528d8700663eca060cce719ca18c46744099803200448c740878132083c043800304c2100c022806700c600841708cd5009a054a04cc0450006100c1308067010e0b8418b4087808a018c001861709e213ac19e85890646087a041c1a903ba339431b8ce680cf01647ce918e808b0114031c003005e071423884f10d1501160178045000605a426a8fb5065206cc26c841709521b02022c003080605a403180c504c200bc1d182730c02011416483dd0042013463e8cd9010e3302031c0030806185c26c84d5005e13c427585890d1602ec25684e10a22018c060817900320cf2031c00309e2) (ReplayFast.packedGroup 6 0x8cc00240ab8fce0012000c001015506f60008241000906e60028001046d03ce002800101e506de0028001046906d60008202834f000412d41a584620012025c0010095068600081e6833f0014000822a833b0014000821c83330814002418f800a00040ff41858bd200120c1c1fb00090606000861482ff09fc002417da42600120bbc5c1000905d6148800482e300040bf415f800207ca0aec1c5000905663e2800482af001400081be82a7140c00241518f2a00120a6c1a70009052e0cf80048293113c0024145831e00120a0c0050002061209dc17d000904de0009158826b3444002413186ea0012096d053000904969388004822b00048ef410f800a00040ae410382b2001207dc00102ae001207cc00102a6001207bcfc9000903d673a800481d70014000907281d3000480540e5a0d20012068c8cb0009030e09a80048183421c00240b9842e0012054c611000902860008ad0812f175400240918b9e0012047c637000902362eb80048113000411f8004810f00045c740858002201a03cc0010ee501b6000876880d300043b340678c720012032c63b0009018e31e800480c3000432b405f8c7e0012029c0630009013e0ec8004808b0114002404d8c82001201fc001148d00d6000840a8067001400084fd1509004e0028001001200cc0098a831a220dd41b48b80806700cc76c800122fa2a02019c001171a11d4273885d018e000446c8a82801300140008009020a004c5ca8d11170200cc1ba922300e222543ec834711de15e41c4403380022a0c009c7e10009003e000800524262b2a004c001000a036c3998fd31a222e0c00486d115090026035807106350016009800508ea00cc7cc885d018e003c01081192362478c37a8141015e0e7c004867f000a00cc25e84751f32217c3e7870d0bce0bc429985af074a0aa2019c005009a0004002800f0cae05c40298772804f029486b4005806a003c00180010066009c004803f0d3e013c2bd8004809f00040078035007e1d3c0b887250ed2002433f86e300c221041f28076807f1a8400440338002003c01a87690ea6000c0b8862d0e49009e19a800f006a000a004c00f006a00fc3c58169065e00cc16582a701820cd428c802708e60022019c035007e003c1978169009e1d3c01987250d8a01f402f828d0eee098a02fc0010d5a003c01a803f009e1d3c3b480330e4a086c23687ab0b9a181c0478142809f03f40078035007e27b4001403f82d200cc0278071001e11d401f84e310c23bbc02f828d2006098a02fc0711f1d013e019805f009e47ac3568475001e00fc27188611096217479084610ef20a4c82385d3084a05d44aa852b0689013e0008475001e00cc01f84e310be162c032840b02da10fc027406588ea003c019803f0e25017e000800f00be01943b9844102d90196000800f006647ac32b844108c1017e02b806d170d013e048839e8067072c22b87010451003e01a87330042003c0e587050066019c027832f02d202342184033801e072c0198065043e3cec0eb823d00bd0196019800f09ae072c11d82530d46019409d4033801e126c26b81cb0066094c12785688067003c0e580330e0a3c4479d82510376025c17080db01ee34d46768cff1a6e34e417b8ea91015019e033806905c23b12034c00f03963cec3528f11023a12c43fd821f0a4a126c26b80f903c6075c17085cb05f20492033c033001e072c03384550d4609640f6833701b5019e07a8033001e072c197848f06ae05a406d80f700ce11cc0de406583ae017e170806e8067003c26b81cb23221a640aa82cd0a5a1fec1238f751a361b5c15581d71a11003e0078013802600ca021c2e500dd00ce000830b023a12c401a80c3014e05a419780db005e43ec22980a500e21eec019830502be0452019cc4901ee057c04481b6802700d4399400f801e004c03480650002004c03484750cc6138c42f858b10ba031c007805f11b22a840198fef00862422034c001002611d433184e310ba031c00788d91509010e0008131000a01d418f88bf1d821f542a580ed0b0500ce1f086cf0cfe007607687148027003c02f80351766004c0308ae08027003c01a8013003a2e9c2378a9b000200d45c7828f00d208445cd87a300660b7200ec00100260a3c23a866309c6218477780430221004e000800f00be00d45d982390cc6138c43488090f1a2a82007c05f006a003c009801d15920c4200ec6cb001d004e00786cb001e00742378013008701ac19a401d806a2a3c1088310801f000404287bd010e0304153832f02d20cd494481b500ba00243488079001e10b407a8021231e0d2441082bd05ca14143818005008608a400e83a080f3000406082a7065e05a419a9289036a017401a835703f209d402180270e661492021c0c1054e0cbc9448169066a06d402e80090d2207e40c181e900ae01e402140098a3203948c7835700ae00240fc812d057d024615381690372039415d8308810f021402f803515be2b6c902885f10d2162c4048169065e00d403e8a51000200d456f8acf0422411c7898dc515aa0a3436a8354810b00d414d8061065e1ccc407406181820a7419792890301017e04891eb010e02443628061010a05dc02f40858d5e0a5415e8f3305fa1ffc0478f21205607da030c0850d8a0182048c0010d8a00d476c8614810b))) (q (q (ReplayFast.packedGroup 6 0xf400a8031003e12140358131007601040238797003a1c7a020c009002a01ac09886f30986173433f870d008e22ea01dc0090de6130c2e688bd0cfe1c3401d88ba807f0a9c00f4031803e121401a803104fa010401f82850185010600a847300ea007c13e8031006a000c26584d909e201041539260808302241e4851f061a050201fc033018500c6018803d806a0054035813108c100c600f827d000600f427880c30012000c046803d09e238bc00f84850d8a00540358347050a0c7c01f86070062125c77d82a702d237846b482970a5e0cec0b1403180121bcc261808d075e00c441888330e563bbc46186ab088e04444fd870c807f0d1c1fb8189063900f600a806b0262007c90a8407026a1d6200fc035003e00240468db70cb9007e01e815302d9005600480350006132c00a8071003e014c105804109da00bc190803e803f0024001801500e204c401a801f09e21184046843f18d602941908c650a8e069a00fc009090a000c00a8071006a132c26c84f3005e319c00f8321011a31cc0528043a1b204840ab401f80122efc63383210dba4364021869d0256007c1114015807a0184068816d00ae000c278802f0fb200d413e83870eb6005440640618012015c20380350e921adc2304057806a132c1058053018609f42b5404189e200bc633403fa1f601a201ac00900ae020c0c1803f1b6e01041a38035010e002c006807b0962482201ac0091b6e01ac01a403f801236dc01f40578012020c001818300d212fc38284f1005e36dc020840706420ae434380f1058a05a43fc8fb11acd00fe050816c806b04c40b6403180122334468882f11360ebc033831f0655000e004803500621b1401e803f000605f4230403d94560022018c009006a00c402b806100ee023401e81530eb100f600486f30986132c1c7812502ea083c05d882d031e02ac04d821f0162043408e803d08e6009203bc03500ed0186018806080ef1d2405e846080c306dc06d40578062015c0dc80da80af00c401a84cb01e60532018c009006a00c40308347009e036c03f805700f201ac06a8085011a1bcc6a6808f054e013c07b86ed015a1af47f88076811f0024261808d08ea410c7c7885f051a1f3c45880f8810b002402787250c0612ec7c786bd1c9101fe004803f0cb901e606d806d84fa003a018c031037a036a018c4db006a132c0a68037006203b438f879700772ee40104031843e00c486680a4806f0024038842f097e0c84342868702e203b45eb8d3f043e13ac010803b11f604e201ac009030600d401b806d08aa00848cc806902261be40768423097e22cc03c876500c21b3c5dc884080f30024515803680db002401b803500da0184515804180821d92036c009030600d401b8069014e136403881b50642036c69f868517ae13ac04786ab1e0e0082034c00914561d32030c40700fd00de01a8037000500d634d8183004200d422a86a309be466409b84fb023a126c29280610d2a0a74170818680c3002437c82e517a234c464283ab074e1afa01ac69b006a049c38a403581b600bc3de875f0936135c382833905c20e846988bd3058a1b043fc806f1d4e090c0b28cfe80130394042806d00c2002401a807880c303fc004806100d21ce201ac6ad02fe00d2072c00901fe01847ad800901fe0e04030406d8012039403640ff81fe0026004802081ff00d4068c8d91cb60342072ce4d10ba205401080e5006903e602786e681ef09dc9308088807f03fc07c80f7007e2a6207fc0f7025103e600180f7804205240108db71c8a217406391e302d9033e02481b48187031417f81590182337a052c39f014301c4098408f844204e410987e8808740ec87581bd0149007e090812f0281005600a81ad002a14fc153825304a208f40cf801f00fa010c34b80c30376009c0f881c08087007c1288253002a14fc15386830d5206c421584e90e66067c051853f00fa1ef444e825d02ba036a00fc251033e094c3de80150a7e15e4153867f051a132c00f851b01f21a0c35481bb034a06c40cd842b09d219d40b780a30fb2021c0af8179004213dc41d85f1019e010c05c91310c4232b461c85350055010e3e387a710961b4c3b28079221e197200fc251033e005415383d311d2014c4484015854e014c04784cb09b2010c1538015112213cc07c845104a609440d98671132e032200ac251005e023c02182a7002a094c866851b01f2051a00ac043011e132c00a800d003e094c18c408f8086094c848821e8087094c153804300fa094411e80a1011e030e0e782e104c9023e03e81bb0286030c04780270d05028602182a700fa08f414d81d705ca0992013c1bd005e009a047ce331b8a023c718404381460a6c11e82510996136415380430246028407b854501f2109c0a040f7837e06ea050c1d705ca014c1324043853608f412882a70142146c07c858103ae010a050c3d3005e1812007c1bd001d00fe05c80a9007d021e20381a0801302e47858008807f03dc7a680d08067151c08180eb0315004e6e28d6b18e2065c48e8d84801f06dc01783471035002600490b10041002600480130066003c01b8086801f06f40078057053a1a6c2cc88bd020e03fc1a1813f08ad003e007803e8067004c01980a101071cdc1ae4033804249a4019400581060012064c0c9000907062c78004837f) (ReplayFast.packedGroup 6 0xf746518d9d008600f401f80290f921fe403587af1d6600cc15982b100d21ff46c28895032a017a035ce431ad500a600581b702d235ac0148e2280d30acc15887fd02ca22543d78f1700c5016600581b7003a05a46b58e230072076c60d820f1c6601640238041005a075c6ce81650f5e1ed47598ebd077e00cc15982b10ffa1e0444a805f00d6065406b925d1b09017e107826f0af2065c02f8ca11b09019e69b8c85008e34c200ec00b004606dc00e400981ce0022032d2830011000e8fd8002806300c448440618f46000a02ec03102a1016660c800880af1b8c00440539f420022028c129001101268998002808f0eb40044043813a0022020c3a5001100fe1d38008807b0eac004403b852a000a01ac28f000500ce01882c2805b0ea4004402b812e0022013c2ef000500660188a8c802f00c4550401580622a6a008c0311529003e0188a52801b002470c8c9b075a381a005c0090022002c0008407009e0034087801503ca0f740a2800f013a027c3998d471a0634246a8818d0b6a1ebc75e80a9038d003600084070022013c00687331a9900360048017005e003200bc733190d004600084070022013c00ac00301721ccc68b40118002026c005840703c6075c007c0030062002401780b90e660044035800f033201f40c0859f1a7e351c5ed8d031a1212ec7229243062600b41d29151179a217443480810f5e3af402881c901de046c15680e28023002401880030172108406e8f8b1535002e000840702d6002c0188003001215e405c827d00fa060425d84e510c6226c026800d875a1ccc69f400b8002101c06a800b04fa003403e802706960484643400d800600c40048579017209f403e8181044e324461384bb248605dc0c281970346025c646802b1915002e00180090062026c00080b9080e09f40c092430062002405b8db71541001e0048e051c160eb464c400182d2001c006800101fa04da000c007001a151c00a81eb0ce2045c00583fb05d20fe42dc80eb0002069c229834d002217dc75b400b801a002c003400d8042000c05c800d002e036c0d9812b013604648c180af05c2382c6c98d6119ea05ec4054017802a036c00c812f000e075c0ad8035002e03f40a580e8802f01245ef831d002e033a00cc01503ae001c18f800d09b6042433881170032128c4cb803507f500660048031022e19c409e8e710996135c54d8a951b6e179c01d8aa0802b000c00380db0172136c5fd8015000602e45fd84db0a8e00640e7819d006604841c581368067135c33884fe8033000c2a380b909b60d9c0f784d101a604ac091871102ae1c746e240078062000c004800d0172001c1818dbb1aae14ec01c80190066362c0f7809b02ca1ebc3da87b71d7a0efc0b382c302320acc8c180af038e0e443e387a50f5214243c28a4f064d00ce00180310172355c18180df0006002401880b9039e323c1d383ab0b7e355c0a7853b06262fe4181811902ca1ebc3da88a50f8e1e94063882b10ba0abc37d86fd09ca368c42981290aa61a246e1854502e5006600180b9000e2fec06d84db002b07e40dd80a3024604cc3604007801a006401981eb07ba00f400a8195000d005600c803307ba0b840b04007832e0b4419287190196319400382ab002900f600c803307ba07ac2b882990ab60b040fa819517e60bd2019c00924ea036c00680331aca335c71080b3015e00f464e809f0196390c32187af035e06547598e1f2126360a01ec009012204ac0eb8cf71b2e4214405401580620b0c3fc87f51d4e3af40b2801480670034170800919a2358470580af02ca0eb43d78c991d7a075c85e8d928033000c00480db123e02b405c80190232281c7028c0b083e460c3d283ab074e0eb44158e0b05660f746c9401981b6247c20f803101b6247c00682c30ff21fd47538ebd002a059470240159aca0054644850103ae219c6a94015801202741d681c31ad20f746a9400d801a00640108003001202dc06d80b90232478c55787a901361e1444d91b900d600cc1ad85db1b7600542bc819103ba0eb40328d75040e362a019c009000602e448f861d1c0a15e41d6804c803302dc00c400d816e003400cc2e119a10036001831f0032026c05c874701b6136c00684a1096600d43388547028201240008717102e1cca00cc00300122abc89a848d092e1e0a006c00300120c7c05c874701b6136c00580350136022c5579135071a3d4a005c4db001a002c05f400d801a047c04a8e710229002e005811500321fcc019403582d206cc04980bf069e01ca018c0210012000c05c82bd1e4a03d2011c0b90005007e0de806c803b013c6e24015801244846e04005837a1f740db4003800a1ccc00140058012007c2428015006a000c26584d9006211e400e84f101e600bc00285cd0086008c01e86f3054e49840b4819d035e1b9c17d80a4804703ec04c80a703d6463c1a7805900ba09dc1db4005801200740018015006213c4017801f090a001409590d70046251c052402380460022002c00900060054018801d09e2007c24280050047023401e4005804603cc653803f1b92050c16c81f9019a0fc4002403f85da1f0470c401d803a002401e808d05c2382a00ec015000600c404c801f006a136407d801d035e0d4c29e81a9033a16ec2dc85bd0116030c18282c6807719fc38a401d807e)) (q (ReplayFast.packedGroup 4 0x13c4017806680030024001800101b604ac003804b018a02d2003c00301b604ac00340038042003c008800500121ef4009801500061c740f281eb043e04f408484f109de047c08e8001054a05e40d580b4800700140048013002a1cdc7ad828d0046009c14d8193002e19fc001800a802f0024002801102d2008c22b8f3b0d4619c4278810b03ae00041b28e0b1ac2364c1178d7e802b004c00a800907ba07ac132823d0d7500560048013089205540eb823d04c9004e01080131bba223c0024013800a0024009803b1eb6002c33f8584801f001401181de8017003c0028a93177204d44208a8b00ae002a009c00900360012008c00509920022002c02110a200140108011006a003c52640118042008c024400580121ccc24d8105037a0b8469d8bd3008a04ec00282a1003e016c080828300ea0092007c1190df204b2005c407000100260058015002601c401184d909ba01440328017003200040178061001e43e4008803709e2002200ac013001606f40008015003201740294015802a004e050800b8026002c02e80c1018a00c47334013809e00cc014801d001606dc0b48e330056083c0608e35019203640d68013006a378a019c029001606dc2a380eb00ba38d2014c00b036e00740b48d6b03b6306c1078e230a7600e402c85cd03d6) (q (ReplayFast.packedGroup 2 0x91c6c0826900aa15b41a140018002079400480050e3a173439b8021000603b40118f9f0f8e01243d387a9051a3bbc44d85191eb61c7c0268063022a002c2bc852b0aaa161c43c87b101c2275a000c009000a00840018001005e13c400381d700de091c22b86f117a234c469b802d00821afa003c0050002) (ReplayFast.packedGroup 1 0xb8400780050f7a002401080030046000413383591c1e34ec60a8c17005e13b40958e07001a326c023803d007e137c1ee81e5008609946ca8d6300d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30231 : (runProg 6 (evenMask 217) (s30231,get4 s30231 0) p30231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h22 h31 h40 h63 h64 h78 h79 h84 h87 h90 h93 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have good : Claims4 f s30231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R Z5467 u22 22),Z1154,Z1154⟩,⟨Z2076,Z6586,Z2076,Z2076⟩,⟨Z2784,(R Z7795 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1400,(R Z5561 u87 87),Z1400,Z1400⟩,⟨(R u107 Z2271 107),(R Z6920 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2949⟩,⟨⟨(R u107 Z554 107),(R Z4359 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1663,(R Z5722 u93 93),Z1663,Z1663⟩,⟨(R u49 Z2495 49),(R Z7305 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z970 84),Z4616,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1884,Z5820,Z1884,Z1884⟩,⟨Z2645,(R (R Z7545 u31 31) u64 64),Z2645,Z2645⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1245 84),(R Z5486 u22 22),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2102,Z6713,Z2102,Z2102⟩,⟨Z2819,(R Z7819 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3842,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1448 84),(R Z5584 u87 87),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2316 109),(R Z7023 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u78 Z698 78),(R Z4469 u93 93),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1742,(R Z5744 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R Z7358 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3206⟩,⟨⟨(R u84 Z1027 84),Z4684,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1939,Z5850,Z1939,Z1939⟩,⟨Z2671,(R Z7632 u64 64),Z2671,Z2671⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1340 90),(R (R Z5521 u87 87) u93 93),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2205,(R (R Z6773 u16 16) u40 40),Z2205,Z2205⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7851 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3876,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5672,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2335 45),(R Z7106 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R Z4524 u93 93),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨(R u43 Z1793 43),Z5766,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3307⟩,⟨⟨Z1057,(R (R (R Z5420 u22 22) u87 87) u93 93),Z1057,Z1057⟩,⟨Z1980,Z6050,Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z7674 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1358 90),(R (R Z5538 u87 87) u93 93),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2239 107),(R (R Z6857 u31 31) u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2883⟩,⟨⟨(R u1 Z414 1),(R (R Z4325 u22 22) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),Z5700,(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z7161 u40 40),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3091⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4570,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R Z1862 u40 40),Z5791,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2588 49),(R (R Z7462 u31 31) u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3323⟩,⟨⟨Z1132,(R Z5449 u22 22),Z1132,Z1132⟩,⟨Z2008,Z6402,Z2008,Z2008⟩,⟨(R Z2759 u22 22),(R Z7755 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,(R Z5471 u22 22),Z1164,Z1164⟩,⟨Z2081,(R Z6600 u64 64),Z2081,Z2081⟩,⟨(R u63 Z2789 63),(R (R Z7803 u31 31) u40 40),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,(R Z5568 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6940 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u12 Z581 12),(R (R Z4380 u87 87) u93 93),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1668,(R Z5727 u93 93),Z1668,Z1668⟩,⟨(R u49 Z2505 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3176⟩,⟨⟨(R Z988 u87 87),Z4632,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,Z5826,Z1888,Z1888⟩,⟨(R Z2653 u20 20),(R Z7563 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1276 u26 26),(R Z5491 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7829 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z293 78),Z3854,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1457 84),(R Z5656 u93 93),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2322 109),(R Z7036 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2993⟩,⟨⟨(R u78 Z705 78),Z4493,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1756,(R Z5750 u93 93),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7365 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3210⟩,⟨⟨(R u84 Z1031 84),Z4696,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1960,Z5857,Z1960,Z1960⟩,⟨Z2675,(R Z7652 u31 31),Z2675,Z2675⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1344 90),(R Z5525 u87 87),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2216 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2871⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3880,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5681,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2358 109),(R Z7136 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3056⟩,⟨⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R Z4540 u93 93),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨(R u107 Z1818 107),Z5771,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7392 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3311 u127 127)⟩,⟨⟨(R Z1067 u22 22),(R (R Z5424 u22 22) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1985,(R Z6166 u64 64),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R Z7684 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨Z1369,(R Z5543 u87 87),Z1369,Z1369⟩,⟨(R u43 Z2243 43),(R Z6869 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2889⟩,⟨⟨(R u65 Z449 65),(R Z4332 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1636,(R Z5708 u93 93),Z1636,Z1636⟩,⟨Z2476,(R Z7171 u64 64),Z2476,Z2476⟩,Z3101⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4575,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1867,Z5797,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z7475 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3327⟩,⟨⟨Z1136,(R (R Z5454 u22 22) u93 93),Z1136,Z1136⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z6418 u31 31),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2770,(R Z7772 u31 31),Z2770,Z2770⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1209 8),(R Z5476 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2089,(R Z6614 u31 31),Z2089,Z2089⟩,⟨(R u63 Z2796 63),(R Z7808 u31 31),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1420,(R Z5573 u87 87),Z1420,Z1420⟩,⟨(R u45 Z2307 45),(R Z6981 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R Z4396 u87 87),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨Z1677,(R Z5734 u93 93),Z1677,Z1677⟩,⟨(R u113 Z2509 113),(R (R Z7337 u16 16) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1019 84),Z4652,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1898 45),Z5832,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2662,(R Z7604 u64 64),Z2662,Z2662⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1284 90),(R Z5496 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,(R Z6742 u40 40),Z2175,Z2175⟩,⟨Z2841,(R (R Z7836 u40 40) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z304 8),Z3861,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1474,(R Z5660 u93 93),Z1474,Z1474⟩,⟨(R u109 Z2326 109),(R (R Z7060 u16 16) u31 31),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u78 Z711 78),Z4502,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1772,Z5757,Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R (R Z7370 u16 16) u31 31),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u84 Z1035 84),Z4710,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1965 u40 40),Z5864,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2688 49),(R (R Z7661 u31 31) u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1348 90),(R Z5529 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2226 107),(R Z6812 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2875⟩,⟨⟨(R u8 Z365 8),Z3884,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u78 Z1561 78),Z5685,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7146 u31 31) u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4544 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5776,Z1837,Z1837⟩,⟨Z2574,(R (R Z7396 u16 16) u64 64),Z2574,Z2574⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z1093 u93 93),(R (R Z5428 u22 22) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1989,(R (R Z6261 u16 16) u31 31),Z1989,Z1989⟩,⟨Z2742,(R (R Z7711 u31 31) u64 64),Z2742,Z2742⟩,Z3547⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3771,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1385 u11 11) u31 31),(R Z5548 u87 87),(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,⟨(R u43 Z2247 43),(R (R Z6873 u40 40) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u12 Z474 12),(R Z4348 u22 22),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5712 u93 93),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2481,Z7261,Z2481,Z2481⟩,Z3105⟩,⟨⟨(R u90 Z927 90),Z4592,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1875,Z5803,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z7487 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩,⟨⟨Z1143,(R (R Z5458 u22 22) u93 93),Z1143,Z1143⟩,⟨Z2032,Z6434,Z2032,Z2032⟩,⟨Z2775,(R Z7781 u64 64),Z2775,Z2775⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z5481 u22 22),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R Z2098 u72 72),(R Z6658 u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u63 Z2804 63),(R (R Z7814 u31 31) u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1440 90),(R Z5578 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2311 45),(R (R Z7010 u31 31) u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2984⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4404 u87 87),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5739 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7345 u16 16) u31 31),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3188⟩,⟨⟨(R u84 Z1023 84),Z4664,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1924 109),Z5844,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2667 84),(R Z7617 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1335 90),(R Z5501 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,(R Z6767 u16 16),Z2201,Z2201⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7845 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3868,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1492 u31 31),Z5665,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2330 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z720 78),(R Z4519 u93 93),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1781,Z5762,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R (R Z7374 u16 16) u31 31),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3303⟩,⟨⟨(R u84 Z1039 84),Z4716,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1970,(R Z6005 u40 40),Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R (R Z7666 u31 31) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1353 90),(R (R Z5534 u87 87) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2232 107),(R Z6842 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2879⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4321 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u78 Z1565 78),Z5694,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7157 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R Z7443 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3319⟩,⟨⟨Z1125,(R Z5445 u22 22),Z1125,Z1125⟩,⟨Z1993,(R (R Z6270 u16 16) u40 40),Z1993,Z1993⟩,⟨Z2751,(R Z7740 u64 64),Z2751,Z2751⟩,Z3557⟩⟩,⟨⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1390,(R Z5556 u87 87),Z1390,Z1390⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6892,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4355 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1658,(R Z5718 u93 93),Z1658,Z1658⟩,⟨Z2485,(R Z7279 u40 40),Z2485,Z2485⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z957 u20 20),Z4605,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1879,Z5809,Z1879,Z1879⟩,⟨Z2628,(R Z7533 u40 40),Z2628,Z2628⟩,Z3373⟩,⟨⟨Z1147,(R (R Z5462 u22 22) u93 93),Z1147,Z1147⟩,⟨Z2044,(R Z6469 u40 40),Z2044,Z2044⟩,⟨Z2780,(R Z7790 u64 64),Z2780,Z2780⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z5468 u22 22),Z1155,Z1155⟩,⟨Z2077,Z6588,Z2077,Z2077⟩,⟨Z2785,(R Z7796 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1407,(R Z5563 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2273 107),(R Z6923 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2952⟩,⟨⟨(R u107 Z558 107),(R Z4360 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1664,(R Z5723 u93 93),Z1664,Z1664⟩,⟨(R u49 Z2496 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3153 u93 93) u127 127)⟩,⟨⟨(R u84 Z971 84),Z4624,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1885,Z5821,Z1885,Z1885⟩,⟨(R Z2650 u20 20),(R Z7546 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5488 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2834 u127 127),(R (R Z7822 u40 40) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z281 78),Z3843,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5653 u93 93),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2317 109),(R (R Z7026 u40 40) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2989⟩,⟨⟨(R u78 Z699 78),(R Z4470 u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1749,(R Z5745 u93 93),Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3207⟩,⟨⟨(R u84 Z1028 84),Z4688,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨(R u84 Z2672 84),(R Z7637 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1341 90),(R Z5522 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2206,(R Z6775 u16 16),Z2206,Z2206⟩,Z2867⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3877,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5673,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2337 45),(R Z7110 u31 31),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R Z4528 u93 93),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R u43 Z1801 43),Z5768,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),(R Z7388 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3308⟩,⟨⟨(R Z1063 u22 22),(R (R Z5421 u22 22) u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1981,(R Z6098 u64 64),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7676 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1359 90),(R (R Z5539 u87 87) u93 93),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2240 107),(R (R Z6862 u31 31) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2885⟩,⟨⟨(R Z429 u11 11),(R Z4329 u22 22),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5702,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7162 u40 40) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3096⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4572,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R Z1863 u40 40),Z5792,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2590 49),(R (R Z7467 u31 31) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3324⟩,⟨⟨Z1133,(R Z5450 u22 22),Z1133,Z1133⟩,⟨(R (R Z2017 u40 40) u47 47),Z6406,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2762,(R (R Z7758 u40 40) u64 64),Z2762,Z2762⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5473 u22 22),Z1167,Z1167⟩,⟨Z2083,(R (R Z6605 u31 31) u40 40),Z2083,Z2083⟩,⟨Z2790,(R (R Z7804 u31 31) u40 40),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1411,(R Z5569 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2300 45),(R Z6945 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R Z4384 u87 87),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨Z1671,(R Z5728 u93 93),Z1671,Z1671⟩,⟨(R u113 Z2506 113),(R Z7334 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3178⟩,⟨⟨(R u84 Z1016 84),Z4636,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1889,Z5828,Z1889,Z1889⟩,⟨(R Z2654 u20 20),(R Z7572 u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1278 u26 26),(R Z5492 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6733,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7831 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z3858,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1471,(R Z5657 u93 93),Z1471,Z1471⟩,⟨(R u109 Z2323 109),(R Z7053 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2999⟩,⟨⟨(R u78 Z708 78),Z4494,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1768,Z5753,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z7366 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u84 Z1032 84),Z4700,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1961,Z5858,Z1961,Z1961⟩,⟨Z2681,(R Z7654 u40 40),Z2681,Z2681⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1345 90),(R Z5526 u87 87),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2217 43),(R Z6787 u40 40),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2872⟩,⟨⟨(R u8 Z354 8),Z3881,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1558 90),Z5682,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7139 u40 40),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3061⟩,⟨⟨(R u78 Z819 78),(R Z4541 u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1819 107),Z5772,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7393 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3312 u127 127)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z5425 u22 22) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1986,Z6182,Z1986,Z1986⟩,⟨Z2731,(R Z7686 u64 64),Z2731,Z2731⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R (R Z1381 u11 11) u31 31),(R Z5544 u87 87),(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,⟨(R u43 Z2244 43),(R Z6870 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2891⟩,⟨⟨Z455,(R Z4336 u22 22),Z455,Z455⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5709 u93 93),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨Z2478,(R Z7172 u64 64),Z2478,Z2478⟩,Z3102⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4576,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1869,Z5798,Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3328⟩,⟨⟨Z1137,(R (R Z5455 u22 22) u93 93),Z1137,Z1137⟩,⟨(R Z2022 u47 47),Z6422,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2771,(R (R Z7775 u31 31) u64 64),Z2771,Z2771⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,(R Z5477 u22 22),Z1210,Z1210⟩,⟨Z2092,(R Z6618 u31 31),Z2092,Z2092⟩,⟨Z2797,(R Z7809 u31 31),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1423 12),(R Z5574 u87 87),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2308 45),(R Z7003 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2978⟩,⟨⟨Z618,(R Z4400 u87 87),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5735 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7339 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1020 84),Z4656,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 Z1899 45),Z5833,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2663 84),(R (R Z7606 u31 31) u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1290 90),(R Z5497 u22 22),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,(R Z6747 u64 64),Z2176,Z2176⟩,⟨Z2844,(R (R Z7839 u40 40) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3862,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1475,(R Z5661 u93 93),Z1475,Z1475⟩,⟨(R u109 Z2327 109),(R Z7063 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u78 Z712 78),(R Z4514 u93 93),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1778,Z5758,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R (R Z7371 u16 16) u31 31) u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩,⟨⟨(R u84 Z1036 84),Z4711,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1966 u40 40),Z5866,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u49 Z2693 49),(R Z7662 u31 31),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1349 90),(R Z5530 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),(R Z6823 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2876⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3885,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5688,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2363 109),(R Z7149 u31 31),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4546 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z5777,Z1840,Z1840⟩,⟨Z2575,(R Z7417 u40 40),Z2575,Z2575⟩,Z3316⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5429 u22 22) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1990,(R (R Z6262 u16 16) u31 31),Z1990,Z1990⟩,⟨Z2745,(R Z7717 u64 64),Z2745,Z2745⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3773,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1387,(R Z5549 u87 87),Z1387,Z1387⟩,⟨(R u43 Z2248 43),(R Z6880 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4350 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1653,(R Z5713 u93 93),Z1653,Z1653⟩,⟨Z2482,(R Z7264 u64 64),Z2482,Z2482⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z936,Z4595,Z936,Z936⟩,⟨Z1876,Z5805,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z7488 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3339⟩,⟨⟨Z1144,(R (R Z5459 u22 22) u93 93),Z1144,Z1144⟩,⟨Z2038,Z6438,Z2038,Z2038⟩,⟨Z2776,(R Z7783 u40 40),Z2776,Z2776⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1238 84),(R Z5483 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2099 u72 72),(R (R Z6669 u40 40) u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u63 Z2807 63),(R (R Z7816 u31 31) u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5579 u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7015 u31 31) u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u45 Z637 45),(R Z4408 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5740 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3189⟩,⟨⟨(R u84 Z1024 84),Z4668,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1925 109),Z5845,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,(R Z7618 u40 40),Z2668,Z2668⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1336 90),(R Z5503 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2202,(R Z6770 u16 16),Z2202,Z2202⟩,⟨(R Z2863 u40 40),(R Z7847 u64 64),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u8 Z310 8),Z3873,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1519,Z5667,Z1519,Z1519⟩,⟨(R u45 Z2331 45),(R Z7081 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z721 78),(R Z4520 u93 93),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1782,Z5763,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R (R Z7376 u16 16) u31 31) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3304⟩,⟨⟨(R u84 Z1040 84),Z4722,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1973,(R Z6006 u40 40),Z1973,Z1973⟩,⟨(R u113 Z2712 113),(R Z7667 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1354 90),(R (R Z5535 u87 87) u93 93),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2233 107),(R Z6850 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2880⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4322 u22 22),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5695,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7158 u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3079⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,Z5783,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z7455 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3320⟩,⟨⟨Z1127,(R Z5446 u22 22),Z1127,Z1127⟩,⟨Z1994,(R (R Z6289 u16 16) u64 64),Z1994,Z1994⟩,⟨Z2755,(R (R Z7742 u31 31) u40 40),Z2755,Z2755⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1397,(R Z5557 u87 87),Z1397,Z1397⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6895 u40 40),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z503 78),(R Z4356 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1659,(R Z5719 u93 93),Z1659,Z1659⟩,⟨Z2486,(R Z7295 u16 16),Z2486,Z2486⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z958 u20 20),Z4607,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1880,Z5811,Z1880,Z1880⟩,⟨Z2633,Z7535,Z2633,Z2633⟩,Z3375⟩,⟨⟨Z1149,(R Z5464 u22 22),Z1149,Z1149⟩,⟨Z2046,(R Z6470 u40 40),Z2046,Z2046⟩,⟨Z2781,Z7791,Z2781,Z2781⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1160,(R Z5469 u22 22),Z1160,Z1160⟩,⟨Z2078,(R Z6597 u64 64),Z2078,Z2078⟩,⟨Z2786,(R (R Z7797 u31 31) u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z211 1),Z3811,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1408,(R Z5564 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2274 107),(R (R Z6924 u16 16) u31 31),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2958⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4377 u87 87) u93 93),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1666,(R Z5725 u93 93),Z1666,Z1666⟩,⟨(R u49 Z2499 49),(R Z7308 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3158⟩,⟨⟨(R u84 Z972 84),Z4626,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1886,Z5823,Z1886,Z1886⟩,⟨(R Z2651 u20 20),(R (R Z7556 u40 40) u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R Z5489 u22 22),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6725 u40 40),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7825,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z282 78),Z3847,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1452 90),(R Z5654 u93 93),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2320 109),(R Z7030 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u78 Z700 78),(R Z4471 u93 93),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1754,(R Z5747 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z7362 u16 16) u31 31),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3208⟩,⟨⟨(R u84 Z1029 84),Z4693,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1949,Z5854,Z1949,Z1949⟩,⟨(R u84 Z2673 84),(R Z7646 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1342 90),(R Z5523 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2212 43),(R Z6776 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2868⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3878,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5675,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2356 109),(R Z7112 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3052⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z4532 u93 93),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1807,Z5769,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z7390 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3309⟩,⟨⟨(R Z1064 u22 22),(R (R Z5422 u22 22) u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1982,Z6118,Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R (R Z7677 u40 40) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z5540 u87 87) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2241 107),(R Z6863 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2886⟩,⟨⟨(R u65 Z440 65),(R Z4330 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),Z5703,(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z7166 u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3099⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4573,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1864,Z5794,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7468 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3325⟩,⟨⟨Z1134,(R Z5451 u22 22),Z1134,Z1134⟩,⟨(R (R Z2018 u40 40) u47 47),Z6410,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2764,(R Z7765 u64 64),Z2764,Z2764⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u31 31),(R Z5474 u22 22),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2086,(R (R Z6606 u31 31) u40 40),Z2086,Z2086⟩,⟨(R u63 Z2792 63),(R (R Z7805 u31 31) u40 40),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3818,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z5570 u87 87),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R Z6958 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R Z4388 u87 87),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1672,(R Z5729 u93 93),Z1672,Z1672⟩,⟨(R u113 Z2507 113),(R (R Z7335 u16 16) u31 31),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1017 84),Z4640,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1890,Z5829,Z1890,Z1890⟩,⟨Z2659,(R Z7599 u40 40),Z2659,Z2659⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1279 u26 26),(R Z5494 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6735,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7832 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1472,(R Z5658 u93 93),Z1472,Z1472⟩,⟨(R u109 Z2324 109),(R Z7056 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u78 Z709 78),Z4495,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1769,Z5754,Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z7367 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u84 Z1033 84),Z4704,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1962,Z5860,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z7656,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3467⟩⟩,⟨⟨⟨Z87,Z3721,Z87,Z87⟩,⟨(R u90 Z1346 90),(R Z5527 u87 87),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2222 43),(R Z6792 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2873⟩,⟨⟨(R u8 Z356 8),Z3882,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u78 Z1559 78),Z5683,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2360 109),Z7141,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3067⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),(R Z4542 u93 93),(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨(R u107 Z1827 107),Z5774,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3313 u127 127)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5426 u22 22) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1987,(R Z6242 u16 16),Z1987,Z1987⟩,⟨Z2734,(R Z7687 u64 64),Z2734,Z2734⟩,Z3540⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3767,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1383 u11 11) u31 31),(R Z5545 u87 87),(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,⟨(R u43 Z2245 43),(R Z6871 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2892⟩,⟨⟨Z459,(R Z4344 u22 22),Z459,Z459⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5710 u93 93),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨Z2479,(R (R Z7180 u16 16) u31 31),Z2479,Z2479⟩,Z3103⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4580,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1870,Z5799,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R Z7482 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3331⟩,⟨⟨Z1140,(R (R Z5456 u22 22) u93 93),Z1140,Z1140⟩,⟨Z2025,(R Z6426 u40 40),Z2025,Z2025⟩,⟨Z2773,(R Z7776 u40 40),Z2773,Z2773⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1211 8),(R Z5478 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2096,(R (R Z6625 u31 31) u64 64),Z2096,Z2096⟩,⟨(R u63 Z2801 63),(R (R Z7811 u31 31) u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1432 12),(R Z5575 u87 87),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2309 45),Z7005,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4401 u87 87),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5736 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7340 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3185⟩,⟨⟨(R u84 Z1021 84),Z4657,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1913,Z5835,Z1913,Z1913⟩,⟨(R u84 Z2664 84),(R (R Z7611 u31 31) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1306 u93 93),(R Z5499 u22 22),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2177,(R Z6758 u40 40),Z2177,Z2177⟩,⟨Z2847,(R (R Z7841 u40 40) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z307 8),Z3863,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1489 u31 31),Z5663,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2328 109),(R Z7064 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R u78 Z718 78),(R Z4516 u93 93),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R (R Z7372 u16 16) u31 31),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3301⟩,⟨⟨(R u84 Z1037 84),Z4712,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1967 u40 40),Z5869,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2694 49),(R Z7663 u31 31),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1350 90),(R (R Z5532 u87 87) u93 93),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2229 107),(R Z6828 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2877⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3886,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1563 90),Z5690,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7151 u31 31) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4548 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,Z5779,Z1841,Z1841⟩,⟨(R u49 Z2576 49),(R Z7422 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3317⟩,⟨⟨Z1122,(R (R Z5443 u22 22) u93 93),Z1122,Z1122⟩,⟨Z1991,(R (R Z6264 u16 16) u31 31),Z1991,Z1991⟩,⟨Z2746,Z7734,Z2746,Z2746⟩,Z3553⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1388,(R Z5552 u87 87),Z1388,Z1388⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6883 u64 64),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4352 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1654,(R Z5714 u93 93),Z1654,Z1654⟩,⟨Z2483,(R (R Z7266 u31 31) u40 40),Z2483,Z2483⟩,(R u45 Z3115 45)⟩,⟨⟨Z953,Z4600,Z953,Z953⟩,⟨Z1877,Z5807,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z7506 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3341⟩,⟨⟨Z1145,(R (R Z5460 u22 22) u93 93),Z1145,Z1145⟩,⟨Z2041,Z6442,Z2041,Z2041⟩,⟨Z2778,(R (R Z7786 u40 40) u64 64),Z2778,Z2778⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1240 84),(R Z5484 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2100 u72 72),(R Z6697 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2810,(R (R Z7817 u31 31) u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z251 8),Z3830,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1443 90),(R Z5581 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2314 109),(R Z7016 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2986⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4412 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5741 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7353 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3195⟩,⟨⟨(R u84 Z1025 84),Z4676,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1930 109),Z5847,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2669 84),(R (R Z7622 u40 40) u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1337 90),(R Z5504 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2203,(R (R Z6771 u16 16) u31 31),Z2203,Z2203⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7848 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1523,Z5668,Z1523,Z1523⟩,⟨(R u45 Z2332 45),(R Z7089 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z722 78),(R Z4521 u93 93),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1784,Z5764,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z7378 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3305⟩,⟨⟨(R u84 Z1041 84),Z4724,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1975,(R Z6008 u40 40),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z7672 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1355 90),(R (R Z5536 u87 87) u93 93),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2234 107),Z6852,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2881⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4323 u22 22),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z5698,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨Z2435,(R Z7159 u40 40),Z2435,Z2435⟩,Z3085⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1858 u40 40),Z5784,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2586 49),Z7457,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3321⟩,⟨⟨Z1128,(R Z5447 u22 22),Z1128,Z1128⟩,⟨Z1995,Z6298,Z1995,Z1995⟩,⟨(R Z2756 u22 22),(R (R Z7747 u31 31) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3797,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,(R Z5559 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2269 107),(R Z6900 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4357 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1660,(R Z5720 u93 93),Z1660,Z1660⟩,⟨(R u49 Z2490 49),(R Z7298 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z959 u20 20),Z4608,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1881,Z5812,Z1881,Z1881⟩,⟨Z2634,(R Z7538 u64 64),Z2634,Z2634⟩,Z3376⟩,⟨⟨Z1151,(R Z5465 u22 22),Z1151,Z1151⟩,⟨Z2047,(R Z6502 u31 31),Z2047,Z2047⟩,⟨Z2782,Z7792,Z2782,Z2782⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1161,(R Z5470 u22 22),Z1161,Z1161⟩,⟨Z2080,(R Z6598 u64 64),Z2080,Z2080⟩,⟨Z2787,(R (R Z7802 u31 31) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1409,(R Z5567 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2276 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2963⟩,⟨⟨(R u12 Z579 12),(R (R Z4378 u87 87) u93 93),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1667,(R Z5726 u93 93),Z1667,Z1667⟩,⟨(R u49 Z2502 49),(R (R Z7324 u16 16) u31 31),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3163⟩,⟨⟨Z982,Z4628,Z982,Z982⟩,⟨Z1887,Z5825,Z1887,Z1887⟩,⟨(R Z2652 u20 20),(R Z7560 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨(R Z1275 u26 26),(R Z5490 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6730 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),(R Z7826 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z290 78),Z3848,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5655 u93 93),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2321 109),(R Z7033 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u78 Z702 78),Z4488,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1755,(R Z5748 u93 93),Z1755,Z1755⟩,⟨Z2522,(R Z7363 u16 16),Z2522,Z2522⟩,Z3209⟩,⟨⟨(R u84 Z1030 84),Z4695,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R u84 Z2674 84),(R Z7651 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1343 90),(R Z5524 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2213 43),(R Z6777 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2869⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3879,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1556 90),Z5678,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2357 109),(R Z7117 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3054⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R Z4536 u93 93),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R u107 Z1815 107),Z5770,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3310⟩,⟨⟨(R Z1065 u22 22),(R (R Z5423 u22 22) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1984,(R Z6146 u40 40),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7681 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,(R Z5542 u87 87),Z1362,Z1362⟩,⟨Z2242,(R Z6868 u64 64),Z2242,Z2242⟩,Z2888⟩,⟨⟨(R u65 Z446 65),(R Z4331 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1625,Z5705,Z1625,Z1625⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z7169 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3100⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4574,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1866,Z5796,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z7473 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3326⟩,⟨⟨Z1135,(R Z5452 u22 22),Z1135,Z1135⟩,⟨(R (R Z2020 u40 40) u47 47),Z6414,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2769,(R (R Z7770 u31 31) u40 40),Z2769,Z2769⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,(R Z5475 u22 22),Z1201,Z1201⟩,⟨Z2087,(R Z6610 u31 31),Z2087,Z2087⟩,⟨(R u63 Z2795 63),(R (R (R Z7807 u31 31) u40 40) u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3820,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1419 12),(R Z5572 u87 87),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2306 45),(R Z6976 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R Z4392 u87 87),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨Z1673,(R Z5730 u93 93),Z1673,Z1673⟩,⟨(R u113 Z2508 113),(R Z7336 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1018 84),Z4644,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1892 45),Z5830,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2661 84),Z7601,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1283 90),(R Z5495 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2155,Z6741,Z2155,Z2155⟩,⟨Z2840,(R Z7833 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3860,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1473,(R Z5659 u93 93),Z1473,Z1473⟩,⟨(R u109 Z2325 109),(R Z7059 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z710 78),Z4496,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1771,Z5756,Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R (R Z7369 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u84 Z1034 84),Z4709,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1964 u40 40),Z5863,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7659 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u90 Z1347 90),(R Z5528 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z6800 u40 40),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,Z2874⟩,⟨⟨(R u8 Z359 8),Z3883,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1560,Z5684,Z1560,Z1560⟩,⟨(R u109 Z2361 109),(R Z7144 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3068⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4543 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),Z5775,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7395 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5427 u22 22) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,(R Z6257 u16 16),Z1988,Z1988⟩,⟨Z2737,(R (R Z7706 u31 31) u40 40),Z2737,Z2737⟩,Z3545⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3769,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1384 u11 11),(R Z5547 u87 87),(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6872 u40 40),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u49 Z2898 49)⟩,⟨⟨(R u12 Z463 12),(R Z4346 u22 22),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5711 u93 93),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2480,(R Z7184 u16 16),Z2480,Z2480⟩,Z3104⟩,⟨⟨(R u90 Z926 90),Z4584,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1874,Z5800,Z1874,Z1874⟩,⟨(R u113 Z2613 113),(R Z7485 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3333⟩,⟨⟨Z1142,(R (R Z5457 u22 22) u93 93),Z1142,Z1142⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨Z2774,Z7778,Z2774,Z2774⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1221 8),(R Z5479 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2097 u72 72),(R (R Z6626 u31 31) u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u63 Z2802 63),(R Z7812 u31 31),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5577 u87 87),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2310 45),(R Z7008 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4403 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5738 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3186⟩,⟨⟨(R u84 Z1022 84),Z4660,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1918 109),Z5843,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,(R Z7612 u40 40),Z2665,Z2665⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1334 90),(R Z5500 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2178,(R Z6764 u16 16),Z2178,Z2178⟩,⟨Z2853,(R (R Z7842 u40 40) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3866,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R Z1490 u31 31),Z5664,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨Z2329,(R Z7065 u16 16),Z2329,Z2329⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u78 Z719 78),(R Z4517 u93 93),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1780,Z5761,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R (R Z7373 u16 16) u31 31),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3302⟩,⟨⟨(R u84 Z1038 84),Z4714,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1969 u40 40),Z5978,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u49 Z2700 49),(R Z7664 u31 31),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1351 90),(R (R Z5533 u87 87) u93 93),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2230 107),(R Z6833 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2878⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z4313 u22 22) u87 87),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5691,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7152 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z5780,Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z7428 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3318⟩,⟨⟨Z1124,(R Z5444 u22 22),Z1124,Z1124⟩,⟨Z1992,(R Z6266 u16 16),Z1992,Z1992⟩,⟨Z2748,(R Z7735 u40 40),Z2748,Z2748⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3793,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,(R Z5554 u87 87),Z1389,Z1389⟩,⟨(R u43 Z2250 43),(R Z6885 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z492 78),(R Z4353 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1655,(R Z5715 u93 93),Z1655,Z1655⟩,⟨Z2484,(R Z7272 u40 40),Z2484,Z2484⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z954,Z4604,Z954,Z954⟩,⟨Z1878,Z5808,Z1878,Z1878⟩,⟨Z2626,(R Z7511 u64 64),Z2626,Z2626⟩,Z3372⟩,⟨⟨Z1146,(R (R Z5461 u22 22) u93 93),Z1146,Z1146⟩,⟨Z2043,(R Z6446 u64 64),Z2043,Z2043⟩,⟨Z2779,Z7787,Z2779,Z2779⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1242,(R Z5485 u22 22),Z1242,Z1242⟩,⟨(R Z2101 u72 72),(R Z6698 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2816,(R Z7818 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z260 8),Z3831,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1446,(R Z5582 u87 87),Z1446,Z1446⟩,⟨(R u109 Z2315 109),(R Z7022 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4416 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,(R Z5743 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R (R Z7354 u16 16) u31 31),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3205⟩,⟨⟨(R u84 Z1026 84),Z4680,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1931 109),Z5848,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2670 84),(R Z7626 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1338 90),(R Z5506 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2204,(R Z6772 u16 16),Z2204,Z2204⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7850 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3875,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5670,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),(R Z7101 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z723 78),(R Z4522 u93 93),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u43 Z1789 43),Z5765,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3306⟩,⟨⟨Z1042,(R (R Z5419 u22 22) u87 87),Z1042,Z1042⟩,⟨Z1979,(R Z6026 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z7673 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1356 90),(R (R Z5537 u87 87) u93 93),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2238 107),(R Z6855 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2882⟩,⟨⟨Z406,(R Z4324 u22 22),Z406,Z406⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),Z5699,(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z7160 u40 40),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3089⟩,⟨⟨Z883,Z4568,Z883,Z883⟩,⟨(R Z1859 u40 40),Z5786,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2587 49),(R Z7460 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3322⟩,⟨⟨Z1131,(R Z5448 u22 22),Z1131,Z1131⟩,⟨Z1996,Z6350,Z1996,Z1996⟩,⟨(R Z2757 u22 22),(R Z7753 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1399,(R Z5560 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2270 107),(R Z6917 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2946⟩,⟨⟨(R u90 Z505 90),(R Z4358 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1661,(R Z5721 u93 93),Z1661,Z1661⟩,⟨(R u49 Z2491 49),(R (R Z7299 u16 16) u31 31),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z960 u20 20),Z4612,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1882,Z5814,Z1882,Z1882⟩,⟨Z2640,(R (R Z7540 u31 31) u40 40),Z2640,Z2640⟩,Z3378⟩,⟨⟨Z1152,(R Z5466 u22 22),Z1152,Z1152⟩,⟨Z2048,(R Z6570 u31 31),Z2048,Z2048⟩,⟨Z2783,(R Z7793 u64 64),Z2783,Z2783⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30231 ok30231)
