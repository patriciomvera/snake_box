import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32661 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473689) (lf 155653) (lf 155653)) (node (lf 1279072873654419468) (lf 12885426211) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 69823216705567) (lf 9371864810638310735902) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 792721504474628104) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134926082057) (lf 3391821) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 9297870661063897497616) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 8265042167208377647162) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 8707628891700623392780) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3375485) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879686285) (lf 7527046284777389129752) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 9372081009808703979598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 140748495519780) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182728842672787832836) (lf 116561319460892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515669) (lf 1008908577555300380) (lf 1515669) (lf 1515669)) (node (lf 581655) (lf 122608298491966) (lf 581655) (lf 581655)) (node (lf 16980599021) (lf 6789167521225479897124) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 13691805772) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047669808) (lf 102265856147496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 7674593206973476683784) (lf 1826975) (lf 1826975))) (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 102264245534736) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 123157785346106) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153051256375050252) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1187857) (lf 1187857)) (node (lf 11476983951) (lf 8265006119719660945432) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 1004399483054063624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 936842191719497770) (lf 8255332403) (lf 8255332403))) (node (node (lf 253975) (lf 1134993975838007326) (lf 253975) (lf 253975)) (node (lf 4362543145) (lf 927853678659469340) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 1004403882979688484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445881521099733975230) (lf 8560081975002093977638) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 16912769148) (lf 352291) (lf 352291)) (node (lf 141300197630113) (lf 7600896322462261133356) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 8707800026287440527368) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 9298086833846011674640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 801728704534691860) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 1134996725959720976) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416605737) (lf 123155503644696) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 1004407179904008204) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 1044932980823097394) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 11543273516) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104751532957909018) (lf 16912449564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272217) (lf 1062972119417978928) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 8707691961886615994416) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 11611185285) (lf 9371630615761105649680) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 9298113870836938735660) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 855771899526365196) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 1008889885857382424) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 123158724870216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1153018271562596372) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638247921714299016) (lf 1144021517937393688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446778294416) (lf 837761893560287260) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 116009215361044) (lf 1990867) (lf 1990867)) (node (lf 17114833147) (lf 140750643003460) (lf 17114833147) (lf 17114833147))) (node (node (lf 3959660571) (lf 12482723875) (lf 3959660571) (lf 3959660571)) (node (lf 1532077) (lf 7527109338470707314718) (lf 1532077) (lf 1532077)) (node (lf 2056415) (lf 140753059438696) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1153049060304551992) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 548883) (lf 548883)) (node (lf 10551960982613777399822) (lf 1135012670153392192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 9371900839435329765406) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980386013) (lf 1044923083607834632) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432583) (lf 3440975) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 9297915697060171284496) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8707655913298387664908) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 7084387477402337886232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 139652204838996) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 828753601639153702) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235091) (lf 548892) (lf 117108257235091) (lf 117108257235091)) (node (lf 2007205) (lf 900825483422728220) (lf 2007205) (lf 2007205)) (node (lf 1777863) (lf 129756533358700) (lf 1777863) (lf 1777863)) (node (lf 16980549869) (lf 7010555471708161441828) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222979120) (lf 105564391079976) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 6789194527430081380360) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793297612932) (lf 3440987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 7527136352371890192400) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 139650460008506) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 747685508603494414) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 837748700024881168) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040419471) (lf 7600959361861928157208) (lf 16040419471) (lf 16040419471)) (node (lf 44535523155985) (lf 1004417075240370184) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679253) (lf 1098971778305130538) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893319) (lf 1008898681950724136) (lf 10268893319) (lf 10268893319)) (node (lf 466985) (lf 1135019264605519900) (lf 466985) (lf 466985)) (node (lf 729173) (lf 1004396186532397094) (lf 729173) (lf 729173)) (node (lf 141304359002337) (lf 1153051258119880742) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 1144052856904466556) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9297996777246626889772) (lf 581699) (lf 581699)) (node (lf 942181) (lf 6789041407241773760524) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9298086860234290741312) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1062937482922655764) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817679) (lf 107212584484888) (lf 114909770817679) (lf 114909770817679)) (node (lf 11215908654132547092496) (lf 9372080980121890029592) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724066449) (lf 1099000914021089292) (lf 114912724066449) (lf 114912724066449)) (node (lf 206715971502136) (lf 882806692772347960) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 101715631349897) (lf 1144021519279570988) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845889723) (lf 7084306415907579953182) (lf 16845889723) (lf 16845889723)) (node (lf 680011) (lf 140752455090226) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 8707800048277673082928) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 837748699420655632) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 138550008840236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1062937482385784844) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 6346391613663047041048) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 9372081006510169096264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 747687708834709540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 102258473984028) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 1144006672784883740) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632900) (lf 116009483894820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816755) (lf 1062977066146562152) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959644179) (lf 1135009369000722467) (lf 3959644179) (lf 3959644179)) (node (lf 2072769) (lf 9371783745845017919518) (lf 2072769) (lf 2072769)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131)) (node (lf 3326223) (lf 8707746012778725933118) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 105014166282391) (lf 918844288233209928) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 139648580960286) (lf 12819325087) (lf 12819325087)) (node (lf 1135030266232471756) (lf 6125057697579801018376) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 7822194185559232315408) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 7822347331036307374138) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 16040468651) (lf 8264979098121896673304) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 9372081019704308629600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 1062940782262845478) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295441557) (lf 774708756708950046) (lf 14295441557) (lf 14295441557)) (node (lf 4228325427) (lf 1008911876090232860) (lf 4228325427) (lf 4228325427)) (node (lf 2023635) (lf 134155385176180) (lf 2023635) (lf 2023635)) (node (lf 2089087) (lf 7010591500505180471332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (node (lf 17248559295) (lf 8265096200508301541416) (lf 17248559295) (lf 17248559295)) (node (lf 123709890896033) (lf 7674647250169005228040) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 97318121808009) (lf 9298023783451228373008) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 109964048269376) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 855771899660582926) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389073414974177288) (lf 864770297789153296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040583311) (lf 7822338305145354944536) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395977) (lf 1004384090159480844) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101522781798484) (lf 855780696961564720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 837764093187670060) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 1135020364117164060) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 140752454991910) (lf 6510288921) (lf 6510288921)) (node (lf 141304291885248) (lf 1153018273038991402) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 6862873421732043227152) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559947) (lf 3195245) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 756688302966538264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 6272631656766815633428) (lf 7449960523) (lf 7449960523))) (node (node (lf 114909770817677) (lf 918841536568459288) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686313) (lf 864777994168942620) (lf 11879686313) (lf 11879686313)) (node (lf 941365585509941392) (lf 1004392886386851854) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056315) (lf 1098979474886524984) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 900827140340645946) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550758555) (lf 6862963501421172195358) (lf 12550758555) (lf 12550758555)) (node (lf 614427) (lf 140752455139384) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 1153025970157371442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 9663905808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 6493992581253686394892) (lf 7315726437) (lf 7315726437))) (node (node (lf 918813498284261508) (lf 3408249) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 9298167931624653324364) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930162339885) (lf 828752502127525924) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013756563) (lf 105557613084700) (lf 12013756563) (lf 12013756563)) (node (lf 1515699) (lf 1008900880973791260) (lf 1515699) (lf 1515699)) (node (lf 9003002018649834406084) (lf 116009886548010) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 1099008062188847212) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 4362592315) (lf 8265006123018195828766) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 1152998479547695112) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 1153051260938453072) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1144019871287689374) (lf 7084387486198430908456) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271))) (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128457) (lf 7084387473004291375120) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 9371873833230728282170) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1153025967607234572) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 12819243151) (lf 7379562404179991855128) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 122606285029384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 792727003643379754) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910035) (lf 10603749406) (lf 1677910035) (lf 1677910035)) (node (lf 1396149973103820822) (lf 918844280247222300) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 14093884496544365527102) (lf 8707718976887310499876) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 15033983072) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953460897) (lf 9298167911833444024360) (lf 12953460897) (lf 12953460897)) (node (lf 141302345375905) (lf 7674701293364533772296) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5033517067) (lf 3539297) (lf 5033517067) (lf 5033517067)) (node (lf 101716705222793) (lf 112159850332176) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 7822338327135587500096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 738678309751390228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724190736521) (lf 9663963152) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176731369614) (lf 113259898847256) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12396576851988690042896) (lf 1004396184787566604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549845) (lf 1098975076840013872) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428896601853558792) (lf 1008900885470511148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 1135023662652096540) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 1071979318270083114) (lf 15101272277) (lf 15101272277)) (node (lf 141304157438144) (lf 7010591507102250238000) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 7600743184681767469072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 9371864818334892130348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 765699906978791436) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 3162479) (lf 42334217674763) (lf 42334217674763)) (node (lf 15772115115) (lf 900803493189877784) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162629) (lf 112163608428616) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 6789167512429386874900) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559497) (lf 10939990040) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460881) (lf 1008893184392282140) (lf 12953460881) (lf 12953460881)) (node (lf 696403) (lf 1004407180038225934) (lf 696403) (lf 696403)) (node (lf 8389615675) (lf 1098982773421408318) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161560200) (lf 1008908577555300387) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001528610987) (lf 94568603549726) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1099000917376532542) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 1153025970560024632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 6862900443329807499280) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181895) (lf 105565599039546) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 1153011673955860492) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234445) (lf 7379454317788934766616) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 116562057658446) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 1044925284241702948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 112163272884252) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466517) (lf 900822184887795740) (lf 1466517) (lf 1466517)) (node (lf 9003002017000365523092) (lf 122607493185586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065690716) (lf 6789149506826970382372) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10478164980977407000588) (lf 954870336271843392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 109961766567966) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 7674512142180183867400) (lf 6241820749) (lf 6241820749)) (lf 3326229))))) (node (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 113260301500446) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 801728703729385480) (lf 8389369885) (lf 8389369885))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 9371657637358869921808) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 109963645616186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1153014972490792972) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15906250925) (lf 8264916047727113371672) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 765703206855852070) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981044251920580612) (lf 123158389325852) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2007225) (lf 12482723868) (lf 2007225) (lf 2007225)) (node (lf 12617996333166321254422) (lf 107762877620292) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 17249050869) (lf 7010528450110397169700) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 1144026468625399884) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028280) (lf 9371783751342576058408) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3539287) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 9297996761853464100880) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 9298167921729048674362) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1153055654421626892) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 878296495001272336) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040419495) (lf 105563317338136) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 1004403881100640264) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1044928582776586282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188423) (lf 918826693899681832) (lf 188423) (lf 188423)) (node (lf 4362543129) (lf 954875276826345500) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 1004407181514620964) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 1153018272770555942) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 9445602264933327044768) (lf 7822257251347178405932) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397715736690848) (lf 8781587002582412951560) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 116557896908816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 7822347334334842257472) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 828750302298963988) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97316511015049) (lf 1135014318145765392) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 9298167903037351002136) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858284177) (lf 1004410478438940684) (lf 114912858284177) (lf 114912858284177)) (node (lf 139654554599654) (lf 1098976176351641650) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 84122774184073) (lf 13087637548) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 17046683676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564270233) (lf 1071979318672736304) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 1153022671488221232) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 711647907975233552) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 9371900847131911159852) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 882793497290637324) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 10200776728) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 9298167929425630068808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8707691946493453205524) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252850316) (lf 89620801110044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 864783491727163420) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 122606285127700) (lf 1728659) (lf 1728659)) (node (lf 16980599027) (lf 1062963872007028816) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080595987) (lf 12483584058) (lf 2080595987) (lf 2080595987)) (node (lf 2072763) (lf 8264979101420431556638) (lf 2072763) (lf 2072763)) (node (lf 1826971) (lf 1099008066416705644) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 1153051259327840312) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 1135014321366990912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 1062937482117349384) (lf 14832804045) (lf 14832804045))) (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 9371702673355143708688) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 112162668904506) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1153018271025725452) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3506557) (lf 9731956871) (lf 9731956871)) (node (lf 11879669927) (lf 7379535382582227583000) (lf 11879669927) (lf 11879669927)) (node (lf 61028331806735) (lf 9372081013107238862932) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 882796797167697958) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1597468) (lf 14295408787) (lf 14295408787)) (node (lf 2007189) (lf 918839882200645660) (lf 2007189) (lf 2007189)) (node (lf 2023641) (lf 129757338665068) (lf 2023641) (lf 2023641)) (node (lf 16980549853) (lf 8560081973902582349860) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 14227767331) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575609) (lf 9371810772940340330536) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 7674638242969750470664) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793767399558) (lf 3539291) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 7822284257551779889168) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 9372080998813587701818) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 765699907113009166) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 878304191582781456) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819161231) (lf 7822320290746845429784) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 140746615840776) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566565) (lf 140748898172970) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 11275624488) (lf 10671546515) (lf 10671546515)) (node (lf 466969) (lf 1144026463994478620) (lf 466969) (lf 466969)) (node (lf 5973385241) (lf 1004399485067329574) (lf 5973385241) (lf 5973385241)) (node (lf 141304358772929) (lf 6789194546121779052586) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 684626310076760080) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 9371783753541599313964) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 720657313635139596) (lf 827459) (lf 827459))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 10994520700901422022666) (lf 139647641436176) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980235) (lf 8265096213702441074752) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1071944682177413140) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417976457) (lf 878304192119652376) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381414440) (lf 756691601501437980) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085556881) (lf 140746884276236) (lf 123709085556881) (lf 123709085556881)) (node (lf 206715971371064) (lf 936849888300892216) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 119309428072601) (lf 864793387331960867) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824107) (lf 92369580261406) (lf 12550824107) (lf 12550824107)) (node (lf 1007699) (lf 1004407182856798264) (lf 1007699) (lf 1007699)) (node (lf 3318163) (lf 1153049059767681072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 864770297587531792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 139649520484396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1098966279404814348) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 3342709) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 113263388508236) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 765702107344224292) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 107214866432028) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 837764092583575580) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 122606553661476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816747) (lf 1099005863165591656) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 1144016570873266234) (lf 10671579283) (lf 10671579283)) (node (lf 2072749) (lf 7379562407478526738462) (lf 2072749) (lf 2072749)) (node (lf 2056347) (lf 6493884492663606050824) (lf 2056347) (lf 2056347)) (node (lf 3408145) (lf 1153035866567475262) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1335429) (lf 1335429)) (node (lf 87421577519247) (lf 927851487487967304) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 6493992579054663139336) (lf 794719) (lf 794719))) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 94567664025616) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8265069188806141919290) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9002839847275296391180) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 12819243175) (lf 102264782405656) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 139654889193596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 1071947981517602854) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408773) (lf 878296495940796446) (lf 14295408773) (lf 14295408773)) (node (lf 3825623079) (lf 12885426204) (lf 3825623079) (lf 3825623079)) (node (lf 1728663) (lf 17181179987) (lf 1728663) (lf 1728663)) (node (lf 1720444884832075870) (lf 8560118002699601379364) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 1135023667417153620) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953526449) (lf 116559507521576) (lf 12953526449) (lf 12953526449)) (node (lf 141302345474209) (lf 7674674271766769500168) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289445) (lf 9371810759746200797200) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 9298059838636526469184) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1062937482520002574) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 878307490117713936) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855780697633505422) (lf 112160387203096) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535388905489) (lf 87970326142988) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662549) (lf 882802294725836848) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 878304193461829676) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526441) (lf 1144027563506122780) (lf 12953526441) (lf 12953526441)) (node (lf 729161) (lf 792726998475997226) (lf 729161) (lf 729161)) (node (lf 1157564759124213952) (lf 8707691958588081111082) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 7084234350616960499728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1153002877862707212) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 3244397) (lf 42332338626571) (lf 42332338626571)) (node (lf 11611234443) (lf 774702701744455704) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 9298167925027583557696) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 6493992585651732906004) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559501) (lf 954870333587488792) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 900806791724777500) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1004393985898496014) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523849851) (lf 140749837697080) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969822190145161576596) (lf 918836583665713187) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845856939) (lf 7527046288075924013086) (lf 16845856939) (lf 16845856939)) (node (lf 1007643) (lf 1004417078864248894) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1134986279256293392) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 7600923351756606799930) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686315) (lf 9297870665461944008728) (lf 11879686315) (lf 11879686315)) (node (lf 114912724033677) (lf 138552156323916) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 855774099891798052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 107215269134364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 11543085084) (lf 12416606373) (lf 12416606373)) (node (lf 8117540287063797563540) (lf 122606956314666) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347548) (lf 140753327358060) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 105563719991326) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 720654014831771656) (lf 6510321741) (lf 6510321741)) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144024269602144328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 7527109343968265453608) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1153011673687425032) (lf 1843423) (lf 1843423))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 7527109330774125920272) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 8265096210403906191418) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 1153029266142167052) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706439) (lf 139651063988259) (lf 13892706439) (lf 13892706439)) (node (lf 16040583345) (lf 7527136356769936703512) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 1004392885984198664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 801734202898137130) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080579607) (lf 13087522846) (lf 2080579607) (lf 2080579607)) (node (lf 1396146674166186006) (lf 13422362652) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2023623) (lf 1004396186398179364) (lf 2023623) (lf 2023623)) (node (lf 141304358985975) (lf 1153025969217847332) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 1135030264486920288) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17248559281) (lf 138549740404776) (lf 17248559281) (lf 17248559281)) (node (lf 9445746397716005191888) (lf 1153025967338799112) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 128105521225897) (lf 9298077826646756917264) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 8265060184905422045248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 747685509006147604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417992845) (lf 10939924496) (lf 88520417992845) (lf 88520417992845)) (node (lf 1071961176731336846) (lf 9298086838244058185752) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858317001) (lf 1004399483322499084) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 140749300826160) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 1008913530458210348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532782744) (lf 1144030862041055260) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368585) (lf 140752455024682) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 7231952435987167510576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 11611218085) (lf 8264825971336519286800) (lf 11611218085) (lf 11611218085)) (node (lf 117111747322053) (lf 113261241024556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 792721504743063564) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3211631) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 918817891967795224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 113263120072776) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8707628896098669903892) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844690577) (lf 10201096216) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751766697) (lf 10603446300) (lf 106114751766697) (lf 106114751766697)) (node (lf 679955) (lf 1044957718626762766) (lf 679955) (lf 679955)) (node (lf 8523833459) (lf 1044942876427747396) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9297933719155262193694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 140752455188542) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 8560226100085774745656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3408201) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 7084261372214724771856) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912794631) (lf 9298023806540972556346) (lf 6912794631) (lf 6912794631)) (node (lf 7315693637) (lf 6494019602851450667020) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 15906218155) (lf 8264898033328603856920) (lf 15906218155) (lf 15906218155)) (node (lf 130306960629901) (lf 123159127523406) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 1062939682751217700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15944596496389) (lf 116553869975580) (lf 15944596496389) (lf 15944596496389)) (node (lf 2007219) (lf 918836583665713180) (lf 2007219) (lf 2007219)) (node (lf 729111) (lf 101165807853624) (lf 729111) (lf 729111)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654468628) (lf 1008911876090232867) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 69823350956063) (lf 9298059819944828796958) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 738678308946083848) (lf 8389369941) (lf 8389369941)) (lf 3375385))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 9298086841542593069086) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 828750301493657608) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9298059835337991585850) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 6789194529629104635916) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611185293) (lf 94568200896536) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 792724804620124198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981046450943836164) (lf 286748) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443187349) (lf 1135009369000722460) (lf 16443187349) (lf 16443187349)) (node (lf 1777875) (lf 127554087092307) (lf 1777875) (lf 1777875)) (node (lf 17249050861) (lf 8707628904894762926116) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 13825761358) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926223028272) (lf 7379562412976084877352) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1153012773199069192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 9371783738148436525072) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 9371954898024021098554) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 720657313769357326) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 837748699420712976) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819193999) (lf 9298023787849274884120) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 1004407179635572744) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 1062942981286101034) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 1008898681950502947) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 1008918473160097820) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 1071979317867429924) (lf 6510288981) (lf 6510288981)) (node (lf 9445881518900173848766) (lf 8560118003799113007142) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3260721) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 8264979109117012951084) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034123400) (lf 123154966773776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181295691) (lf 8265069192104676802624) (lf 7181295691) (lf 7181295691)) (node (lf 128108541313192) (lf 936836693356052500) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114908697059465) (lf 1144003925214478352) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 138548666662936) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573265) (lf 1044957718492545036) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852597305) (lf 140749435043890) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715631349911) (lf 1135014320024813612) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007709) (lf 140752455073840) (lf 1007709) (lf 1007709)) (node (lf 3260675) (lf 8707718983484380266544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 15369281669) (lf 756683904920027152) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 936836692819181580) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3178869) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1134990677302804504) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 138551887888456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 1153025968144105492) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850312) (lf 107212987154460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840787) (lf 1008898681950502940) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 1004407180440879124) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 1098992669026058320) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595979) (lf 12482797626) (lf 2080595979) (lf 2080595979)) (node (lf 16980074669) (lf 102265185058846) (lf 16980074669) (lf 16980074669)) (node (lf 1728667) (lf 140753327874156) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 1153055657374416952) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 1144019869408149568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 9371954882630858309662) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1098966279136378888) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325703) (lf 3244369) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128485) (lf 6862963493724590800912) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 9298077849736501100602) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1153019370537369612) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 12819243179) (lf 7527109335172172431384) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 138553498501216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740300103782) (lf 936839992696242214) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10268876933) (lf 138551552344092) (lf 10268876933) (lf 10268876933)) (node (lf 16443023509) (lf 927847081589604380) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 130856850292846) (lf 1777815) (lf 1777815)) (node (lf 16980484317) (lf 8707655926492527198244) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 14228414548) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575601) (lf 112161460944936) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 8560081958509419560968) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 792721504877281294) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 864770297587589136) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040583335) (lf 109961363914776) (lf 16040583335) (lf 16040583335)) (node (lf 44535523123217) (lf 140752454746120) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566549) (lf 801737501433020464) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 837764092583575587) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1008919572671741980) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 1004403883113906214) (lf 6510288969) (lf 6510288969)) (node (lf 141304224555201) (lf 7010555475006696325162) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 6272559594774731063308) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736881380184383522) (lf 9372080975723843518480) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893197963) (lf 116561118134336) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1098966279941685268) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316510998665) (lf 878307490654584856) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369121227708629008) (lf 774706000279355420) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085524113) (lf 140752454778892) (lf 123709085524113) (lf 123709085524113)) (node (lf 206715166064696) (lf 1044936279357980728) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 119309428007049) (lf 864793393975787578) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824091) (lf 9297915704756752678942) (lf 12550824091) (lf 12550824091)) (node (lf 679963) (lf 1062972119954849848) (lf 679963) (lf 679963)) (node (lf 3326211) (lf 1153051258790969392) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 918813493921284112) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 9372080991117006307372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 140748226920460) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416805) (lf 7526983234382605828120) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 792723705108496420) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 105557411520540) (lf 10134659219) (lf 10134659219)) (node (lf 16308986035) (lf 918828887084204060) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 116009618112550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816699) (lf 140753058922600) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 1144016568389754938) (lf 10671579275) (lf 10671579275)) (node (lf 138551351525548) (lf 7527136360068471586846) (lf 138551351525548) (lf 138551351525548)) (node (lf 9224371956932425629850) (lf 6789032397843495747592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457297) (lf 1153051259730493502) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 954873085252239432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 7084324435803647606824) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 6789140484234552836104) (lf 778319) (lf 778319))) (node (node (lf 92919001325701) (lf 3473749) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 9297933711458680799248) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 113262180548666) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1153022669072302092) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879637135) (lf 9297996766251510611992) (lf 11879637135) (lf 11879637135)) (node (lf 114912858300559) (lf 1004379691844468744) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1098969579281874982) (lf 16040943823) (lf 16040943823))) (node (node (lf 954846693886673028) (lf 10603487262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228325415) (lf 1135012667535654940) (lf 4228325415) (lf 4228325415)) (node (lf 1827015) (lf 17181179999) (lf 1827015) (lf 1827015)) (node (lf 1720444884831944766) (lf 8707691955289546227748) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079192) (lf 1144030866671910996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953526433) (lf 9371900844932887904296) (lf 12953526433) (lf 12953526433)) (node (lf 123709622460577) (lf 8560117987306438590472) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 101716168319113) (lf 109960827043856) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 9371846814931498893376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 1098966279539032078) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035389090457605750792) (lf 918841536031588368) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176731369638) (lf 9298077831044803428376) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 122606285062156) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461525) (lf 1044931881311469616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 918841537910636588) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 1008922871206674460) (lf 12953526425) (lf 12953526425)) (node (lf 5973286937) (lf 1004399485335765034) (lf 5973286937) (lf 5973286937)) (node (lf 1157564759124213952) (lf 1153022671085568042) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923201055662114) (lf 7379382255796850196496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 97926681079912863791333380) (lf 112161729380396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 738678309214519308) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3309933) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 837753097467166744) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 138551351017536) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 8707601874500905631764) (lf 7181262891) (lf 7181262891))) (node (node (lf 97317584773257) (lf 1008913529116033048) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953460905) (lf 918821190502694940) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322158224) (lf 1004396184921784334) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389615731) (lf 1044939577892864062) (lf 8389615731) (lf 8389615731))) (node (node (lf 7969822186296669536392) (lf 918836583665786938) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 7822194193255813709854) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 1062972120357503038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 8560145035292481929272) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 1143993478645252112) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912811079) (lf 7822284280641524072506) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3449251) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577771) (lf 9371657641756916432920) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 139651667968076) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590604) (lf 882795697656070180) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 109962102112284) (lf 1220629) (lf 1220629)) (node (lf 16443187379) (lf 1144008871808172060) (lf 16443187379) (lf 16443187379)) (node (lf 9003002018649834406036) (lf 116010289201200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756268) (lf 140753864228980) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 954868679756480547) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956091) (lf 9298023791147809767454) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 7674485120582419595272) (lf 8389402717) (lf 8389402717)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 927853686511222860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 7822257249148155150376) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 6494001586253917896712) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3408215) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 7600896307069098344464) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 116560715481146) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 1153035863212032012) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892837519) (lf 734170311808974864) (lf 13892837519) (lf 13892837519)) (node (lf 16040468623) (lf 7600923333064909127704) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 1004393985495842824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 828755800662409258) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677910023) (lf 1134993975837745182) (lf 1677910023) (lf 1677910023)) (node (lf 1396149973103722518) (lf 1135017065582231580) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1630359) (lf 792723699941113892) (lf 1630359) (lf 1630359)) (node (lf 141304358953151) (lf 1153051257985663012) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 17248559265) (lf 139649252048936) (lf 17248559265) (lf 17248559265)) (node (lf 8302034753247350751392) (lf 7674728314962298044424) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 128104984289417) (lf 9371864802941729341456) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 112163071557696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 765699907515662356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015053) (lf 9664225296) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176328683662) (lf 9371873814539030609944) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573325) (lf 1004403881369075724) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135041812513980628) (lf 828760198708920370) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330573028832560988180) (lf 11543085091) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 15033171996) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1004403883784994864) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 7674674293757002055728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 11342749829) (lf 83572547584016) (lf 11342749829) (lf 11342749829)) (node (lf 125907840344261) (lf 9371873825534146887724) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 801728703997820940) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626565) (lf 3244399) (lf 42332338626565) (lf 42332338626565)) (node (lf 1417261) (lf 927825091356753944) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9371873840927309676616) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 6789194534027151147028) (lf 15906726059) (lf 15906726059))) (node (node (lf 6493974569610265067656) (lf 13087473688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318390276241) (lf 1134993975837704220) (lf 97318390276241) (lf 97318390276241)) (node (lf 1745107) (lf 1062972117136277518) (lf 1745107) (lf 1745107)) (node (lf 8523833451) (lf 1062957274937262148) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612379) (lf 1008908577555374138) (lf 2080612379) (lf 2080612379)) (node (lf 1581243) (lf 9371720695450234617886) (lf 1581243) (lf 1581243)) (node (lf 1810587) (lf 1099000917779185732) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 8707800052675719594040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 7526983229984559317008) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 9371810782835944980538) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 6789167508031340363788) (lf 7315693605) (lf 7315693605))) (node (node (lf 43431850270731) (lf 3187075) (lf 43431850270731) (lf 43431850270731)) (node (lf 130303739125901) (lf 92369177608216) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 138552290541646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1071946882005975076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190542357) (lf 116559171977244) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443138213) (lf 927843783054671900) (lf 16443138213) (lf 16443138213)) (node (lf 680007) (lf 122607895838776) (lf 680007) (lf 680007)) (node (lf 1711436585663037532) (lf 1153012775078117412) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654468620) (lf 1008911876090257472) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228341791) (lf 112160789856286) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 747685508200841224) (lf 6241820701) (lf 6241820701)) (lf 3408153))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 116558836432926) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 936836692550746120) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 92368640737296) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 7600977394952135344186) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7010555458514021908492) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3441021) (lf 9731956875) (lf 9731956875)) (node (lf 15906218149) (lf 9371720692151699734552) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 138552693194836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 801732003874881574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876947) (lf 1335324) (lf 10268876947) (lf 10268876947)) (node (lf 1351829) (lf 1144016568389681180) (lf 1351829) (lf 1351829)) (node (lf 1827033) (lf 127558315409512) (lf 1827033) (lf 1827033)) (node (lf 17249050845) (lf 6789194542823244169252) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 13826023502) (lf 123705863954577) (lf 123705863954577)) (node (lf 1441187619047669808) (lf 8265006128515753967656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 7674611221371986198536) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 7379562399781945344016) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 138550948364346) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 738678309348737038) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 837759150552727568) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583339) (lf 9371810764144247308312) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 950373879711924232) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 1071950180540858410) (lf 8389566579) (lf 8389566579))) (node (node (lf 10671562903) (lf 1008898686447255592) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 13690830876) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 140752454975524) (lf 5973385289) (lf 5973385289)) (node (lf 9408965512754617893054) (lf 1153035864956862502) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 102266124582956) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1153035862943596552) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009301034107016) (lf 9371954874934276915216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 113262583201856) (lf 13893214411) (lf 13893214411)) (node (lf 128108407095464) (lf 1044923084413141012) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 97317584773263) (lf 1144021517400522768) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416572945) (lf 139648178307096) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 1071979316256817164) (lf 123709085556937) (lf 123709085556937)) (node (lf 206715971502168) (lf 855785095008075832) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 101715094446217) (lf 1144008874291871788) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325099) (lf 6862945487022662680606) (lf 12819325099) (lf 12819325099)) (node (lf 761883) (lf 1004407182454145074) (lf 761883) (lf 761883)) (node (lf 3285391) (lf 1153029268558086192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 774698303697944592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 9371954890327439704108) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 1044923083876270092) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 139651399532616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 8560226080294565445652) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252833928) (lf 92369915805724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7718002739) (lf 11274616860) (lf 7718002739) (lf 7718002739)) (node (lf 64327135043605) (lf 140752454844436) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 140751448309840) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959676955) (lf 13087752250) (lf 3959676955) (lf 3959676955)) (node (lf 1581229) (lf 9297996769550045495326) (lf 1581229) (lf 1581229)) (node (lf 2056395) (lf 140753864745076) (lf 2056395) (lf 2056395)) (node (lf 3293455) (lf 8560172060188781084734) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1138821) (lf 1138821)) (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200686117023) (lf 138549069316126) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 140748226887688) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370119) (lf 3375445) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 7379472327789397770256) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9371864826031473524794) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7674674273965792755724) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879669903) (lf 7822257240352062128152) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 139653010145376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648378493627318350) (lf 1044926383753330726) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 117108257235077) (lf 139651063988252) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476094877844) (lf 954868679756480540) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728711) (lf 134154579869812) (lf 1728711) (lf 1728711)) (node (lf 9445872513900345131228) (lf 1153018272636338212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 14227767363) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 113260972589096) (lf 12953575585) (lf 12953575585)) (node (lf 123709890961569) (lf 1153018270757289992) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 101716705222821) (lf 105562780467216) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 828750301896310798) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035244958226898321416) (lf 864780748316999696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16040386703) (lf 9298059816646293913624) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412305) (lf 1004380791624548364) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852564565) (lf 828759099197292592) (lf 7852564565) (lf 7852564565))) (node (node (lf 711652314142883974) (lf 837764099630121004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543129) (lf 13825064988) (lf 4362543129) (lf 4362543129)) (node (lf 794713) (lf 1004407181648838694) (lf 794713) (lf 794713)) (node (lf 141304291885280) (lf 8707655929791062081578) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 11074183301) (lf 11074183301)) (node (lf 24741763391493) (lf 6346364587667236257808) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663171) (lf 7822320301741961707564) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 6493920523659648335884) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 10994736873683535806474) (lf 711652306021744664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634004080183119200394) (lf 9298113881832055013440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 140748226986004) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773261) (lf 900827138058944536) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369129474381414416) (lf 837756396002066460) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8265082710607389065360) (lf 122606285078542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693417238545760312) (lf 1062950677867495480) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6789122479188201341064) (lf 864793387533336634) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845856947) (lf 9371702681051725103134) (lf 16845856947) (lf 16845856947)) (node (lf 1007691) (lf 140749837066296) (lf 1007691) (lf 1007691)) (node (lf 3350935) (lf 1153055656837546032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 1008885487810871312) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 7379562422871689527354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6272631652368769122316) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3375481) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 8264852997332330070040) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 123158993305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564993069) (lf 801730904363253796) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10403094675) (lf 105564055535644) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376418857106) (lf 954857684640038940) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 122606687879206) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372081034555501134010) (lf 1071986464424575084) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550660251) (lf 900825489529700416) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 9002947964452679057476) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 13423370312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 94569274638376) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 7674584199774221926408) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 9371720687753653223440) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 9298086856935755857978) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8707718963693170966540) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 16040468647) (lf 9371783742546483036184) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 1004380791356112904) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 140748629737510) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (node (lf 4228276263) (lf 1144019866924613660) (lf 4228276263) (lf 4228276263)) (node (lf 2023647) (lf 17181696160) (lf 2023647) (lf 2023647)) (node (lf 1720444884026638398) (lf 1153022670682914852) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079184) (lf 15033720928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17248559289) (lf 123156577386536) (lf 17248559289) (lf 17248559289)) (node (lf 141302345441441) (lf 1153022668803866632) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5033287691) (lf 3514795) (lf 5033287691) (lf 5033287691)) (node (lf 128104447385737) (lf 9298059812248247402512) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 7600977398250670227520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 140748226936846) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389090457605734408) (lf 1008913528579162128) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071953479747289230) (lf 9371864807339775852568) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750363153) (lf 1004392886252634124) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 1062946279820984368) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 954870334929666092) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 14227767324) (lf 12416524441) (lf 12416524441)) (node (lf 729113) (lf 1004407181917274154) (lf 729113) (lf 729113)) (node (lf 141304291655872) (lf 8707718980185845383210) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 7526956208386795044880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 9298077842039919706156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 747685508469276684) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3342701) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550758539) (lf 864774695634042904) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710733) (lf 139650862661696) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 6494019607249497178132) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817673) (lf 10200834072) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879653521) (lf 954849988058529820) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229187940496) (lf 1004399483456716814) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389615723) (lf 1062953976402378814) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969822190145161576584) (lf 954870335869190202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911211163) (lf 8264916051025648255006) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 1071979319612260414) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 8707718987882426777656) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833174565) (lf 6346391609265000529936) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912860231) (lf 8265006138411358617658) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 8707601870102859120652) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3473785) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234469) (lf 7084306412609045069848) (lf 11611234469) (lf 11611234469)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590572) (lf 936838893184614436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944596496403) (lf 109964249595932) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466533) (lf 864793387331960860) (lf 1466533) (lf 1466533)) (node (lf 9002984002601856041108) (lf 122607358967856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756252) (lf 6494001601647080685604) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279038238836817932) (lf 954868679756505152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592287) (lf 9371810767442782191646) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 720657313366704136) (lf 6510321693) (lf 6510321693)) (lf 3293461)))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 1008918479804039244) (lf 88521357598865) (lf 88521357598865)) (node (lf 1441187619047669808) (lf 8264979106917989695528) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 6789149491433807593480) (lf 2089183) (lf 2089183))) (node (node (lf 110512261177481) (lf 3424599) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 8264979093723850162192) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 9298113878533520130106) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1153049057351761932) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 878285499884830736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819194023) (lf 7822284261949826400280) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 1004396184519131144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 882798996190953514) (lf 7852679219) (lf 7852679219))) (node (node (lf 204823) (lf 1134996726899245086) (lf 204823) (lf 204823)) (node (lf 1515577) (lf 1144024264971190300) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 1004399484933111844) (lf 2023575) (lf 2023575)) (node (lf 9445881521099734106334) (lf 6789194543922755797030) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 7527109346167288709164) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191840) (lf 8560226073697495678984) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 6789194545579406164104) (lf 113259361976336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 9298077853035035983936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542568) (lf 792721505279934484) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114908697059469) (lf 13087408144) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 116558433779736) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 950363984375562252) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783987) (lf 936846589766008882) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 11544059948) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576115755) (lf 1135030259721961500) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 1004407182319927344) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 8560118009296671146032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 15369314469) (lf 9297843639466133225488) (lf 15369314469) (lf 15369314469)) (node (lf 112713432342661) (lf 116559775957036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 828750301762093068) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 954846689523630104) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8707655917696434176020) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674566190327676371080) (lf 1135014318682636312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106114751733905) (lf 1144001175226662940) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 140752454795278) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 1098986071956291652) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378251) (lf 1008913531397734458) (lf 1946378251) (lf 1946378251)) (node (lf 16980123835) (lf 7084387480700872769566) (lf 16980123835) (lf 16980123835)) (node (lf 1827019) (lf 140750642372676) (lf 1827019) (lf 1827019)) (node (lf 3326221) (lf 1153035866164822072) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 86871082516496) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 7527172404258653405242) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 7010528436916257636364) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390243469) (lf 6862963498122637312024) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 1098968479770247204) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190509573) (lf 116553870237724) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515685) (lf 954865381221548060) (lf 1515685) (lf 1515685)) (node (lf 679959) (lf 104464342736958) (lf 679959) (lf 679959)) (node (lf 17249050875) (lf 6494019616045590200356) (lf 17249050875) (lf 17249050875))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341883) (lf 9298077834343338311710) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 765699906710355976) (lf 8389369933) (lf 8389369933)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p32661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c70b83711c6608f413b8e21062a37d483e830b1c4e1b3c05a82cf107223b4411906106f237e283ec3071c2e0b9c83e50d3a1a60c1c70b867d1c720dc4719823d04aa207c47e883520f6389c36783951c420c54867d0cf1be941ee1b8907b1c65434e1838e1706e238cc173907b1c4d43467218df5218f1b4c86748eb85e623ac713464d9bea191e02e823d0c8e09ac322864d04aa431c8674647847a20ac41688fd11fe207c41b82550c8e433a475c2dd060e385c11e8303060239044758deea19f02d416750cd8fea237c41250cb8c0a15d283dc30b061a41ec71050c9888e137c22c50c7a0e2207a848c8ad10ed42261838e1705ca422227dc81f11fa20d41838e17047a0c6c85582cc89df13bc27d85ec91d71b3c059909111d5431627685ec88ff11fc01450c3888e159c22b50c1847a0b7c05a82cb107242fe476882304b142f636982cd107223b44118254a12b208484a834a8fef092c1838e1705ba0bac16f82ed1bde389c72080bf0fed11be34683071c2e00ac01f803b006e38f46fc8def089615bc23750bb9c8642be35086d3215d23ae40f83071c2e00dc11e88eb1c420964129867d04ea39041818e2aa1731a1435f50b789421b02475c8eb1c7e1aac40f83071c2e00dc11e825904a619bc85ac2730d7d41be34386be91d7207c1838e17006e08f433b825880df01bc13847cf80a240e21a4c7cf11d50c1e1c48e45060e41bc14f8e3305460d22859c1f303e200a2858c0b30d9e0b3a857c241105620d41358005059d42b641c87c320b142ae3698e428f771eec005509f872a017471c909f04d51efe3df800aa15308fc135839700ba38e41928df4a13f1a8484f478191da234a384c0f70e121e343c08ff2a14f112c237c4f908dd4296223867f0ace1162851c3971c4142161c88e32a0d716ec2ba4307a0d638ac122830705ba419c71e8447214a099c007802b0096013c6f78df905c20bbc7138e41210a1b7416d838906fe38c41f18e451c661c1c33f85672145429618382dd20ce38f4223906b1c5619bc34886951c82391417782e31bde389c02580bf070e0ddc1bf8df91c6238cc07b8567007a428e26887c708b142863f8880591fa211a3e8c7d11009427e1938e42a13b1cc40c288e98f9623a284dc84b11da20e284cc6cb0d361bdc32888cf11fa22ea83ac44b08dd239e03785a0907f111c22c873110ea1ef646f88e6860f0e24722824506fe38cc183804b060a099c34583498e8a38fa183c37f1c660ddc71883871bf20e2472282451bde00d418390671c7a111c33f85670f8e1164268834909be390434886dd04ce1c1c00783e305b50d266f7830720ce38f41c48e450cfe0e1c6fc8035088e159c1bb8e3106fe38cc3e3845902d641ac7158e2720ea1ef43f8883f0306061407083b1075e0d2283ac0b306ee38c4121837f1c6641ac715883521020b3c83a86d3072638e4721832d1c411f1e0b588750f8e1fd484d4307870e37e401a83771c6205ac1c48e4504860dfc71982f7060e09841318e271c821b3c0598679059e20d43de87f1119e426426884df1c7a112c237856521370eac0c150998df2390284bc83511fa21ba84ac8ff1081424e328882d11fe22f2848c7bd106a0b3a847ce43066237d246bc7cf11ad423647e882a905f233c37c47c38f8620ba845c6510f9e2312844c3cb1c4d421e36782cc8db70e5471046d98db21b6c2f65085809637bc007906b1c5609141778e410fef0f2c3fb5083907e0d32840c0b305c20b2a83fc8ff106d41ae837907f20d541d61df9074a0ff0dfc719839120e941f61858e26a0f70e5471c50798f121c0283bc6dd0e0121363e3884ca0df3884837907586ee38c23eed0710fb941ce22580530d2e11aa3fbc6dd05b51f2e3e587f6a0e323f441a506f86fe0e4c719506d905a212647f8848a0d70c4c71c4507829e381a280c5070bb21402834c8ed10e5419e12280530d2e099a832c8d320c723b441150618cfa00ec12c505f8dce032c16d505d8f8622fc328505b8c0a16e431e47058e0a195438450598482017413550579222204a82ac6890d79414e347878ea0a3160c40b88f5113d413e828904f1572149455f5051956a33642948cdaa09f14cc2968ceaa09b016c34f826aa09730ec3968c32a093109c823c8f311ea2192363c6c717f1411647b904391c621fa820c61b0b7e153431e46c78d6e2f2a362c6c70ca61b1281fc61b0aba16e42d0503d850209d470c50198c3614f4263851a8957187480c44a1895612842d04d3f9a7e35042d0503b8dbe1c72802d005043a12fe0f68028897312fc2c484b8a073112c2b7869308dd1b7e37086df0bd940de2e181d4a06b170c0eb5033916240c64828890a05f17f42b5902d83f240ae449902991ea202a813c809204b241445850238986138a266c4cd0a4140861178b50a03f104420b8c22a03b0edc0c881d4a037186c2a0901988fa147a80bc76d0f45405630d85470c0e18ea809ce1d1c520a147165011902624443fd500f8c32079c3af8209201b1e54805c81b116e245a0ecc1e10781073e0ec858d039d40261e880c905b5401e34d86d30e1d40160d581eb0439400e34386bca00318640ee8ffa9fff07bc10b4ffd8b6e0eac3a54ffb87ee3fda7fcc6130b4a17c43144ff78342081a7fac5f30a6a138a312c5b10c493fce05e80c10bd9) (ReplayFast.packedGroup 6 0x9cc1468e3f0d560cf4720867d016200dc124823d07e609c402b810104b2418c3f244fb8d1242da19ece3901f238c41df8e2704920ef436e82fb05b6005c13842cb801238ac17a8def060e385c17582cb001238ac0018e3901f238c41df8e2704a20c846fa82f51bde04941838e1705d6208447f884106990be6342870285eb000c71c80f91c620efc7138251064209241de80091c560c1c70b82fd05f2093c72086c90cfa0bb417a8821104623fc476884111a61bdc37c877109a20cf41a584f988360fb219ece2b060e385c17c82891c660fb427c80f485eb00240018e3901f238c41df8e27077a093c32e8655067a0bd227cc43502c90cf671583071c2e0a3485a8e3e85eb002471583071c2e000c71c80f91c620efc7138249077a0bf472082ed059509460018e3901f2428c718424f849202fc17c82da8013000c71c80f91c6200241df84f91c4d002607c8e3104a2391438f83071c2e1a0411e84fb1c4e093c7108317062a141c7218df5016a0b4441c88ed1046212c45f83690002002412c865105ce1a6c72090d71c7d09461838e170c9a0944337867d1c820cf417a84418dba41e219ec0031c7203e4718833d1bea0c54851433d800611041838e170c9a094433b8e3f0cfa390407d90d7067919360018e3901f238c4851850786160c5c8558e2684a3000c71c80f91c62094434c8397072238847198317054a390c34d906f1c7d094622082511c8511060018e3901f238c418b90a284a3094472080031c7203e471883071c2e110447f883708de389c27dc0f91c62000c71c84f98616428a237c23d077e0b9c84344419c8e236c38687910f060f2e21d87b084a3000c71c80f91c620c1c70b823d08de1a341288e3f06061e2483b8e27077e093c71083151bea02d4168883911da208c1e5829108810f2e1838e17070b08f412b4327827a03ba18fc8dd0e19094612790d71c41093e0018e3901f20e5c7184003860e385c11e8327063e389c00182dd05be0b9c17282511c5639046f7831306320c6c7108df51c8609dc13d80b50da61a847198e3f049e0b4441c88ed117e0e0c07c8e31060e385c11e8e45070a1c7c328424f860e385c18f8e2700060b9c72082df1c560c9c1898e2104f638fc18d8e430d421b4c18c8df5016a01741728def04a2093c16e80f91c6208f427d8e450e3e0e1432888c510be1f341b2800a870b1a146938d29088e38f427c804d0e110c7e19383071c2e0c3418f8e2b04ea3882001c327060e385c11e800311da20e41e58e2b04ea3884196832b21a1000e19380f91c620c1c70b823d104622fc28386db06260c6c7108e4304ee1b4c3508e33000639141c2864d1c81000e11e871f000609621c2c3071c2e08f41c246db8a0e208c19383071c2e38ac14486db1c650e161c290611bf11b6e1838e17047a096401d83811bf1193623782588a0f0c9c1838e170d02391427d8e2b0512110227dc327060e385c1898e2104ee11061c18e32864f0c1c70b823d064e3884189831f065a0cac7158e271c8637d416f90c7107223b441182ca864f0c1c70b83271c4e110472082e709f511061938e27060e385c11e8441077a13ec16f8e2b06320c6c6fa8e43016a1b4c35090ad05a1110622084fb864e389c1838e170596191c40f8df511fa0cc485d4441864e389c07c8e31060e385c11e82dd05be38ac18c831b085a37d472186d30d424164415882d11fa23fc40f88bd08823914340871f04ae000e001865088831e241f643d58f123912193c0f91c620c1c70b8249061a0c9c7158e430d4242a441588fd103e0b2c17582ed1bde39041e382fc85970c1c70b823d04a60954015803f007600dc33e86811c7a37e46f78e411c8a13e481c40f9860e385c11e83711c6603e471582890596207c47e882b09f638841ea8e390882389c192909f1be911061ea8e3909f6388422082cb103e23f41b88e33060e385c07c8e2b051242bc323908e89f70f5471c84410596207c47e8835060e385c11e831f065a0cac8688e2687ab0f54220c0f90fee38aa1eac0f91c560dc4719841d060e385c144909505950bf636e80bf05fa0b6a1e6c7890d1a1c1a165c3711c660c1c70b80f91c560a2486a40f9860e385c1e68def006e0b2c07c823d08820ef41ea90891c4e13ec129444186f20c1c70b83cd1bde08f46fc8e47088239041789061103e23f441a907a819303242f6444181f210b447590d2879b0b2c07c88eb060e385c1868e27079a0b9c720837b21aa0de472288271bf222b401d88771c0e053c07a84d109f2429471e43cd81f20c3471382cb060e385c18983190c9a38821e5c31b21560c1c70b823d0632433a165c0f906e238cc1838e1704ee0c4c71040f9a0fa0b2c8448def11d60c1c70b8d271a520f2c1e783cd1c4e0b9c72084ef0a0e03d607a800f01f10b2e2208379060e385c47586db06f63914340907d077a0dc4719823d1bf200ec1e582591c4e207c47e883505960e9460a42cb86e238cc1838e17047a09dc71083151bea02d416546db9c720dc471986db04e642c4713907d077a0c1c70b823d055238fc33b8317217a390a858c3cb20f941ee1838e17047a41ec8588e26a1ab0c1c70b823d06f60de47228df90d0200ec12b44419c0e1104723507d91d641f472090d51c8d435e34286ab05521afa86ac43b21a71e141f6507da1a6)) (q (ReplayFast.packedGroup 6 0x46462fe915aa31f11cc24e515f845a4102423c5fd108d451e1fd83ad0c32066c2db915f228d1f2600588ad0f9146362fb81dd21e7186487945758e7215d28c5c19b0379434630c911121a222ba8c4c07b037d3fde30c84031fed461e1d4874aa30b22c4482880903f9460e35b918187521d328bfc0cf03f145f62e1809d02ce059405d80f7009a012425b859d03a11fae3fb87eaa2f71d34479916b91ea45aa44bc8b7112d1fbe43687ee910f2444443517995260eec1b08c17068e3f0a0e0c04101dd06e60e0857b0371436630d822321b145de2e985c503f545d60de90eb10c9116e2ae845aa2e70384294813284a31574128517187f2108a8b7c347152545b6307878ea2d72194214506b8aba183439c906aa2d322dc47c874ca2cf05d40ed81faa23316ac88c45758aba18342ba5165834e188410f821503ae074c0829164a0273e8414d9012a2cb061c0445163a222458645a88b710d210a28afc91110c223bc3fd84270e9a0a640df515d8eb245428adc17d03f5438630c90e0a2b315742ba5157824607f28aac6b10e9645068a089028db70fcc0cd84230db6349a8a9c75f22a31004806c617201945162db9144a053180407087ff205207e28a7c5b70c0615640be872d0ada4536895874aa27315640be9138a297064c0c58028a293131c2f650258c2617d43a99024a28f204c48782070ba61e528a2c1bd067a1d2a8a1c80703f9450648288f0a27f203c45b890aa01b4034103513d8b7a074a89dc55922731cb42b651378c0616dc396907aa26b081c36d8426a2671b24212513182ea07ea897c5bd217d44b604e9034a25740c447840898122022401451298c2616bc2fa883490a70e641e0885310b7241442d485192222142389c7132249449e71988ee9137244444d8582a24b1cfc3a0866ca17b0fdc37bc6f72179448e2e98e26a2431c943a5486b90da21aa445c8e31115447e0be872d11b53fd67fa85d103f9447603e81bea237184c88888b5116e21a41d28422a23305f40de500b8c32100c805511781c239a288ac3b5039d43ee2ae873921f5444e1d28708a22316bc2fb86289c8f185c723510f8c261d7c1ff9024a21b0fc421150ad874a0fe430b85af0bee42b2885c7ad2209442631084151ffd441e3d491058c1218fa2bac1910ae9440e35586c0a2031d4c71350ff8b0206ea723c3ff0f290f560fd83d51c8d43f631090fca0171d4c8058ff6a1fb101c7ff50fb8c1a15d287cc911121e38aa87bc5f71c2d43d6086823aa197157486550f39c2e066c45c8207103b21b440e50f18c0e152c31e485591ea2152877c5f70b62385c0de90ed916643ae47a87fea1d32444723500ba016389a873c90512061de2872c75f21bd438e4308869122222dc40988b5040e171c31450e18dee081a86fc3f91bf337e471546c98d92243a86ec62108223ffa86dc62121b3104418350d58c3e103c10b85eb0f4140e681c8812a1a71dac3b4866c8e47007c07b45618ac21da439150d19222204c80050cf8c3e1db420a87a6a17f157430585748ae315742ba445b88b615c285ec1a11a4d42ee3428700a16f033c0fe50b18aba15c2857c8b7116942b671f8628a157067c0de50a983c207ea851c1fb213f1fdc3fe509583ba066c3578206a11f40440de40ad87de1092055c0ab001a02b2844c61f082e1e82843c813122242164308424a0fb1c4c38c866ca0f705f4423c559108d41e63ac8776a0ef184c7fc88af1222204c7fb505b8c2e409281cc911115d391e30b8e46a04b18a445789111c8f243c3ca4e458c063882721c1ed020a085246dc5ab0ab2236a720cff91c7f108c71cc8b5116e21a2719c911121d1f3e3e78f5c9c631d4c715c61707f21e52713c61708061e52710c3fb117d385e2d886289bf3243c4888df590c2108a6f7c47d097934a648289029a4f18641f981e7040d30564588ff891d7225c45b890b0eed2246448890510f5224e47a889291bb240c482891291b715b40de88c5912224143fe48bf8c2e1d4c3588903120a244c3ca487788261e82423c56d106f224c47a880b03f520d63bb86291057409448148238e4a1dda40dc8b710351fde48288088f1322d445b88f88e130fdc80086f788461b6e40986c992222182358c7530eed1abe0fd864d90260f564888806860f069c7ff42f98c36416a12bc1ed042d0946305845b0ae503e61d785b7037d01be35886af0b41002612386b100dd000e07c8e31060e385c11e8d271a520024715825100060b7416f82ed05d6389c7208def04921b7417e80bf20120f4c277864d1bf200ec0b582f907aa095c40f88fd108e0da438f83cd1c890f566948d27001238ac1838e1700060bb472082df1c4e0b7412486dd20120bac6f782fd07a613bc337868107aa1c1a17cc0091c560c1c70b800305da39041468e3f05ba34a469382df1c4e092436e900905d637bc17e83d309de0be2326c04901ed141e16a866c867b23e417ac8b71005000e0018e3901f238c4842825101f238c41838e17047a0e046fc803b02d60e0c72286810e3e09641b482cb900a207a128c0031c7203e471883bf1c4e0944190800905ea38ac1838e171bde0bac6fa8125059609cc1468e3f0d560cf4720867d006e08f4283834f217e210a283c3071c2e000c1288e3901f238c41df8e270642002417a8e2b1bde0bac6fa81250596) (ReplayFast.packedGroup 6 0x1fc28b8c6e305b545be3968ffca2231d843d0510f8ec21e7a877c4c30a19438e2fb91a8a19313842e78778a12b01442355081900e07ea83dc4c70a3541864629198a09b010c0238572a07b01a42d0502f8e4a05d42bb50218c0a18ea80ec615239506262de8188a01f184c87750058c26438a488c619212924162fe907a907f19fc41f48ff8c42401247ec559205d200e0f3880291eb0e948b848f38b5e443a476c401201d238e1a0916e91c3184c88848df8cf6432246cc27f20792346143904c919b090484048c3847a418245bc5bd203921b6111902084131864104462d8c2618b21b4c24306d109ae11f826a859f090416742cd84820b32168c24105a11156223845488af111c22b4459888e116212ac23d04a9096611e82588a1f1854287456d8ab215b22b4c5590ad118ae309862a8f2b185c3ca420d8c320832102c6190409082e30c820a8f27185c3c947998c2e1e62289c6150a25143630a850c8a2318542884253847a094a42ec86d10b9227645b889c901f22dc40747c191da1f023f9c8ed0fe51f5e47687d6914f23fc45347bf91fe1efa438c8ff10e1208647f8820918323fc468488391c6220a3f6c8e30fd9227e47a889e917b23d447948a1920a2282440c9051101228e48888a290b3244442c485f90be2382456c85f119921e642f88788fcf22b43f347d9915a1f623fac8df0fe922ae47e88aa8f7723f43dd48bb91fa23623f0c8fd0fc119464608650915722ec32848a991861942453c8bd0ca1175645585d4914b22a42ea48a3914a1752450c8a70ba9160e4518582913f227c2c1489d9142160a3e6c89d0b05002e3e6800a8f8b1f1400547c18f82002a8a8c75f03ce45428e7c1a1040f186410351a98b62189e309862688b716ec305845aa217069c10b47978c2e1e5a7fdc6191ff543c630d90f0a20f170c8d442578c42095a863c61f220d429630d910aa02f00f485250098482431a7ffc61f202d133630e84cc88db112c2364563849240220b9c56302e5099e122826684e3091c13846418c36190231fc61b0c7d18f630d863c8c77186c31d45798aba15e22b9c55d0ae515de2ae8576899f113c2674469889611a2235c44b08d5146e30e851a8c87186c3214483889a120a16dc24905b5147630e851c8a33187428c451f8c3a147a290c61d0a411e9e30f87a68f3f187c3cf47a38c3e1e8a1b7c24b06dd086e310821a842b188410a48738c423ffa10bc621042d086631082188f43187c3d047a58c3e1e9239fc5bf10e5158639f856085fb092417e505f8492417a80ac5bf202947360889018843b188410e51cb840a174428751c988fa150c25e46258b62184c0df90ed0c49471e2638502a38b449c3a551c38082028a8e0c19f073946fe42d88148313074c0eb81890111390e3108e42a37b01cc22884b69027204c488914290e7186c30385470c791e063c08872a377180c85451b583ba402a8d6c90b110b22dc4425169912e242a87bc1dd03f5385e3a986030eed20d6309883490ef187c3b688769123224424b48b58c26385c45a88b711f245a224dc61321ed0426040849a820b04140848028a27316dc3019138a2d316dc1d891b4a2bb069c88446298c2618a247bc759225121fe85181b89007066c8ae449b8aba16dc1d886b721f61d342c088f711f2238c45b887f1006126c0dc845102ea15ca87dc5b70762020435b9169037d240e11181d2860f186c1118306901316a4396874b11e2241448187768ecb23c43a3407f901201fc62683e3182e0eb4623876518ca16fc2dc90faa2f316dc3a651638c32066c1034d278bfa05f48544765982e0f8c626876500fe202462383ad0c3e319458286090f52441c31d8d2722f1202603f8765189a0f8c4048c16a1f72c1462f91ad18a121f6582817d18bd20262fb86130ec2187c1d68c47160a43ec2d791110b1622c445a88b3120a22dc47a880910d221f4854842302fa0fbc62f87a70b761c6c6288c5b01021adc295918ea1f717dc3098b05222222c44828809215205d40be90fb18bd01fe3b28c4d07c601fc2e0916318c945d645a88b710d20eb4214407f989a305c1d08c4d23660f8c3b291630c3e305c6328609220e1ea4111822d0c762f648b783611526148c1f9807f083e40542a0886718aa316c47180e101fe1fb40995163982e0e8430f8c4722ea184c8b151758c2645bc88888b5116e21a421183ef07e62f640d3821f22e9349e113854d17b2349c62851b982ea15c28dbc8f511e64602364c6c9084146d635b874ca3670f8c6234765989a305c1d091b28ec71d943b1866ca36731341f18c4721ca31aa8d8c8f510f915ae2ac817d215240ac2b551af90ca108a408c86d102146b604091ab8bfa05f40dc909f2151349e2da8081033606fc8088d26a353069c10f809d03a1469e0ee8ff6a34b0e0c1c581d2a3471d3487488eea20b186c88251a18c261d7c31490f9115d212e476884aa33f243c3fd505b8c2643dc457890f9222243c723c75f1c8d15ee2fb875f03c2100482d857b201939960708e64a33718848cd45758b7a15d28cec6210bba466e20b8216a33315642b551978c4218242e082230c7d45d6086821aa2d745d421447ffa2d61ffa46dc17d11b544d630c9134a32b1fdc431407f982e0eb48b786c518a22a4c35b807f1f7e072471651938d6e31428b4d1691005))) (q (q (ReplayFast.packedGroup 6 0x1de29885f50b62184c31281bd005e123403b8493113617242ad84e309c21bb445487cb25fd4cd61129334a69f114c2f89023110247fa9a6c1ef04314d2e2c6859d09751e267fe878909354d260cd92eea68f0bb47c15345865208729a1ce4718114d060f581ab042d480e2f892028e2f1c5c22a51e183d64782203c40704314b763a591410ef9036e06d92dc8a23130c28851458e4a451299fc5e70f454cf62438568a3f706b48fd533b821a0862990c60726414ce60be85ab03ba423a8f5c5a923d54cde2a28640965716a42d98b2aa6571eac995533588164cce086821aa6574cac31f858b0b1a4352998d2930e994cbe2a28c02a65b16fc2a684bca65717742ed840f24924ca620787a0a5f716dc97d53278816086a8a6c72d22994c962df854d0c854c8e0be8ece91b717f40cf88daa643152c320531f81c218040fe52558b6e495298ec5b700e6484a98dc11d04313d862298f60a63311cc828514da29a15a298bc7ab1ee913a62fc845309d123ae2fd872d11d615b298ac6f30ef106be2c6863e82db05b40d7508f8336423c8b144a5896212942d046a98d521a9c2d0531388a64662988d1690d6147163a991c50f294c3e3a587890c4d4a662299298a61b171c985c5c5201947b62d491eca613067c8a253078b7e18fa982cffd224f449c7235303921e240283fd07f1081467e8cf91d8a6031cb42d4874aa5ff061406b87c8a5fb078430181fca51716bc94550f78bee43da802c3f70342401421143df87be317a97dd0eb24254be60f081fc87bf0f7c58252f788a63a6a928c7530802474446e879487bf313492883df16e5454e0cd81dd22a54bd685181ba87bf08c4549822917b2048c1ef8c68a5e70ec403d81b8982b1fdc60a52f180e60b1a977c17d201d4bb60cf900ea4a32dcc582925118c94bae396877683bf077c3e44c4f98a6405462752e9a3a24b9e6948814a5cb003c05252e38e8a3a7a96fc8a3100d0f7e11492e125be07841ef8bd0a5c3077496fc17d0bfa481685191d8a397476480891a68247066c0ee902d2272472c0919204a57b4af440352dd81c2034422a92db90f2002a96cc04b01dd4b5e12e82c6a4a349447fc52d5a11601d400552d3a04e126a968c5d90c754b3e13482c4a3130ec48c452cda24622ba8e1c06723854b2e22785eca5931cb489452b7a56e18a2963c56908a213fa962c6dd0e0d4b0e2f88626a5831cb419e52bf881a1c6c3d252bda0ae498295dc59f04394ae67fc92b787fa079c4579057239d4ad642b885510363fde48a8ff6a56709b415f52b1917a3ff2957c8a9255b424422a52ab8e361e9a954c0ff04094a9e69485fb0eed4a967fc88b3117a45ba951c28b1f851c5e43c88288e231c5c388866ca5431a3c2354115805207b408a8214a53f0774103529d8906168294dc1a122a14806480877289d315a490084e8a53317e481192010ad14a5694a85688f9b34a43e652978eb2228a94ad0310ec94a4e44e88f8a523227c48a528f88a21412932c80720ae221c93282048903120408d901890bb0f0442e890ca51b207447d528ba04e18a2944d0af0c514a1e05d80eea50b1db43d3451988fa1462941c5cf09c94a0626188a2a4ff162c2cf81d0a4fb167c0e9527b8bd2140a93cc0ff041143be23990eea407480c2b6527788da1a3c2815275843a49ce0898119005149c63a28f4e905f22ac41746cd8d9a228a937c6b70e8d49b604d81cea4d71a5c83a52698b3e075a933c1a703ad49962c0850ea4c7114425d526187fa079c8e7525f8dae1c0a92ec0670581496e03e9259833e472a92bc4510e4a42c292ac07d2425494e2cd8520a4a322cc927d0eb23b3067c8ec48ed81fe23b2926d1690ee5492e875901ca493167c10b5247a362126287fc49f093a159c87f52198b6a1c942bc8451093e486424c5245819e1412921c0fb043944868908570a483139491fc883101948f644788991c6620443c981f98ba607e2844c761211148ee03180a4a473105c91bc76d0f4148d648a819f113d48ce4458818a4631acc25d522f808e0104280522d89fa0134236522b8ba2138a914c04901dd489e7f980f2a247415c7198ff7a2463fda810c5b9204148964898d2923a1488e3a987929c4f389c8938ffca443156425e84b908e211443e690310ad1487e0f7821ca43b010c05251ef82fa0eac8f7501d902e222480e433da4260cf47fe521b8f76207a90cc5810e8a06fa8dcc75f0f291b7e39291b88a2f1b7c28b84cea42f0eac3a6521588a640ca909c19f075606fa908c4730a1d483e45388c8a41b011c234520b817603da902d205111d40b6301817d205a44e2904c19b03ba0812819c5f10e5a3fe48198568a40f17dc31481dd115e481682b8204a40740c44588628a403220c44a51ff9162189a448c5f908a622448cc51fd875606f28fdc1ab005147e63a98794a3ef17a429051f586ae0572244c89f091246628f9c69308d544ae8958568a3e3131c28c51ef8b5647b639685fb23d745342b651e98b56156439685fb1ffa23bc478889b206212242b451e78ba2143a8f2c5f10e5a478e31390330ad947860d58172a3bf0fbc10e51dd8ec21e8a830c60102fa44642299060a3b71f2445451d9875644628ebc48d11354756344846aa3a716ec2b85179917a45e28e8c60320f1472e2db817d227223140dd51a98f76) (ReplayFast.packedGroup 6 0x6c40ea838b1a9a379c6d38d2d0d0200dc2efc5df07093746220841b27b613741898dd11b4e09dc6d844dd8c3616643108587070e13729edc41b0c3618847098235275e36b66d682ad1a451fce3f98838a75f19dc2cc8587070e0adc0ea4e13a7de37126f2c1e722c515be30f861b0ade1eca5b6c61b0c422db411b4d158b66384a15bc68b056d1ed6310861f0836106215bc2b7008a099a156c2ad27b515be1f193b889bb08d46a281d48883106c30d86210882350469e841d1a7635343da83e3046e35141ab8d1527fa0a3c2b74441888213746e9cddb1b5f371420e8dd089bb106c26e8daf07c64f726d7c41b0f691376220841b0c3e186c26e87b296db026c11a44dd9b7e04949d486770c3618843c282351baa06c417784dd1b4234949fe93a50062177e02c93ff104d13766ea861b0c4208d42ef85d702ae026c6e9850300fe13745b6444188364ea4090815508da4ebc6e88037083619dc696828f00b236bc04187d510424e941c282f105ca19bc3408de51b7611046f34daf8c3618846d753ff8fb2020a9d7cda70836186c2cc86210b0e4eba9fec61b0b3218842c383e3046a07541c393dd1b454fee32e870288db106c23653f982aa106c30d85990c42161c9d683870f6a0f8c3c293dd1baa0bc46d153f39b2e106c3da83e327724fca9fbc41b0c3e18841bf838106e20e0c6b58d631af2364401b868104b205ac38f881f100a0da41de83f127d5362e6c593f727eb0f8c9fa53f7a77a36029fac41b0f6a365a6c5c41b1b2e1ed43c28d8b05d20c346b947b58c3e186c3da53f3a7ba36029f8c2731ad609d41468d6f27b6361a6d0cdbf1b960a546924d239a4636846cf828f1a41368614a82891a35348e6de8da10516348a9f7cdd1052e37829f6cdcb0512368a9f5c4191b014fa611b814b03a94f3e9e78d76a7cf1aac13853e58d561afa9f1cd971b4e07241458d2c8cef0f9c1f093dd0ced4f860f09136a7bf2fbc2298beaa7bb187c31093bd18fb370c63e8bf68cef0f841f3861f0c42106433b4dad9b5a36f46cf82771b5536b69ee8d99051236b29eec27d04ea368233bc3eb07ce19da9edc6ab27b3019c13853d78d9e0b3a9eacd451b014f4e8d8918ea7a335bc6b582791a314f3e6b7827d1af9347668e827504fe346a68ecd1d051636629e6c6cb0df14f2e30d862104694f2602c8086a78f06c4041411f818a18743108321057e050408f53c58c3618849e1c3b704694f069d48d80a77f16b465753bd87f2187c31083f107ee2fa22b7c61f0c4215bc5e7c61f0c422f3c5e4840118552f3e30f862107e60fd45e753bb828207529dcc61f0c4210626e1c40307fe2f7a6d7c1b10469352602d93b498fb0ff463e4d458c3618840aa82369a87187c30d87b51abd34c605a82ce978f187c30d87b51b8919de30f861b0f6a376a236c61f0c361eda12ac25304aa1a046a486771a8a1a0c6a18031007634542368d308c8f191c18c83131aa5191e6ac832d862a36ba002c0051b860cb41988dab0c8e355a002c6d320120b3c6ab800506564ed46d5456f98322f1c1fd8c2288db15bc23653b780ba09aa9dac6a104d54ece34f826aa76314bc61753af870e4eb60ea8234a587169496153aba30a18aa9d4c61b0c4208da9d3c6b9106722b4419411f80c6047a9d2c03704a54e8e2e0863e82db070c0b6507f81661b4c1a6907f059d4e8605982cea677102c99d539f8eb20ff430181dd239e20543fb885b1a5207f41e182e90ef54e762e0822d21e14e6e239852b0a1d4cee112933aa6d7010409c936a815301940e180a888db12bc344804708d913a62d384e8a73316b42958626818705bc0618028a72f16b431650998ce242629bec5f71c7e18a29a7c0470d1212bc2354e1d8c1a183c83a4e138a624d3a708ce13051a0a0414c8e109c27384c149827b1c39384e9be8e12a327464c60b40a9808602a29caceef1e0e09ec7a04019801a00640ca5393951a2dac0708c3ea72307d42f651e38b4a478a9c7c7ef11714e361108216a71714f431d5389845e4292914d229270f039406f8a9aa45329a40718b7aa0a73fcc91447358c1a1cd482990b0a70b1ff43fb81f6a3ff1fdc8ff4f9d9f1e39e41778f9ca707417c37185630bd94e0604a808d00514dfe1738ec8a6fb0a1c7bb537b9fe64bfc07751258026005489253798c0203940ff42018c0a16e431f41f783ee171c100537794ba14d459953758bea16bc31450d38f461e943a090d2a6e717cc3135371881e04129b7c4371e754db6026936b817603c27fac8b111021fdc2fb8ff4a6d316c429b807d0c5a43b4909520fa41e1ae29b3c04f0af14d9602780530ae54c360d085af08064c34966d2cd0c514d5e0179163041617340ee81e503c6016444f8185089246a2984c8bd21d64d5a128c5bb08b60944392817526114d8e11f8243073501de35a80768b93172428653619032222c40b861901fe11cc44f935f8b92143a9aec71b1ffd4d6e2db81bca6af16dc9ab8ffca6b3086c2f4859d0a414d5e36f81bca24316dc93081e7102e423c45e817522414d5628f851d0b3a17a410e53538b7609429a8c22502094bfe024804d0ae504169a08104915309b41994105820a12fe9a0821b043206b425f47cba24a1e92085c107021600a2045c093011600a2389c7a10e261e8a3b9c77301c64a0a312c5b10c51)) (q (ReplayFast.packedGroup 6 0x448201bc5b7224e485a002c0050836186c3108037023e4fca01bc2cb08da053c20d8037275e4f2c6cb40378596053c2368daf006e0ef4002841b0cee186c2cc8621047e0c9419583c71b2e37146d38dbb046e4f2c0a5813b02aa22dc6968d5f071600c417e90c08657053c2368dd2864b305c6e28ddb1b4e0f1c16f8dba8597053c2368daf006e001420d86770c3618846cb8dc51bb6384c11b93cb02960f1c0aa8dbb070e0b1c6d382df182d08fe6d6814f806e106c30f861b07c61ecc0a74239847e23420a7c23904e600dc1de814e847308e4002841b0c36188408f8239000a106c33b82cb063305341b042cb8632001433b82cb1ade34649e88287059a361a165c037077a00142eb85871a320dfc1c08371070635ac2b88d631af2364401882fd02d61c7c1654319847200dc2f185e106260c2c1b883da861b05348e1423986fe00dc20d861f0c3608e41f187b31b8a35146d34239806e0ef4236814f9b920dfc1c08da70076359a0a3c24905b61994014411f829e08da01bc005083600dc9de8239036205541c3838b03221ed46e58da3028e047c17e81211b02052c09d8d251ab200c42ef42fd8cde1a0c340867d1bba378c02690a6823f4fb408f42398836186c310823504710b3634582558096099a11cd3bd083608e208fcda31b7e0a3c08f8d248473187c31093ea82ab186c2cc86210b0e4fa40e9403788364f7420d861f0c42106401b838306e20e041bf841b0cee186c3108da31aca371c6ec803b02d61a0412c88250fea360411c823507da06c403f8180806f0dfc00287b51b4600dc6df8147029e36020a3c41b2781047e20d93d4806f0bb416f8dd505fa36da002c41b0882047c0a3830d000a355c1778d5d0632357a002c30d028e055408f80050882106c30d85990c42161c16683251b5e0c64195841d1b820bc46cf838704aa00da195cdbd05de373218cc61f0c360c62192c41b0c3e186c6df82ef1baa376c18cc7850f650b365e7861b0b3218842c382cc861b051c0aa811f000a110420d861b0b3218842c38d2f1a7a34ec20e8d41179e0b361c3823504ab4eec11b414782aa110420d861b0c4209540a38d2e84ab055420d861b0c42051c0aa811f000a110420d861b0c4209546af93f9046d095612a84dd1aa1055608f80050882353c69a8d8b1afa35dc20e82e11b020c946b9411f800a11040aa811f1a9e34d46c08319059a0cac9e742cd9afa0c94198832b1ae636346b786d3274220e483193a51ad60e4c1bb8d78823f106c30d8621023e0b340a3c147046d0b360aa844108360b3208fc155000a110420d811f059b35642b78d5e823f106c08f8dbf27720f8c5e3411f8836186c310811f028208da08fc41b0cee186c2cc86210b0e047c11a81d5070e0b3208fc41b0b2a165c30d85990c42161c69f93ad1a4a04ac33b8da1182e0e1c08f82bf1b6e0cbc83f8dd6859b348c60b832b057d055622080050cee0554166841b0c3e186c1f1830d0f6636ba186c61b0c42106c11b81471a850b3633b93f502a900de20d93ca800b110420d8005006e35649ee841b07c6350a0aac61f0c4205545ee83f3189505561fd83f517a100de1bf8005083619dc2ca85970b32161c01b8db102aa34fc6d18d2504720b3460b82e505d636dc1878dbe859b0a2c13c832d1b7d08e620d93c482ab00dc1bf841b0cee187c30d862127524f740a383e3046a0edc3d98da71a9a37149f18b6c806f0dc41bf80050836178c2f08d351ad636049fb93dd05d60f6c1878d76800b0dfc220841b000a00dc18c8d50806f106c220800507de19dc01b8d2f1a9e055468b82550472305c13c86468473186c31083b706ae08e212ac2e5061a355201bc41b08820c64002c61f0c422f3c0028d351a5e34ec69b8d1b083209541928331077a207c69c8d4720e21b4c1664005979e1f0c01b88cd1aee355c6d88d21000a09e41958daa800b094c40f908d20e20c940028db4919b19dc30d8621119a353c68e93c3182d347e38f83689a3b0a3414582751ab6345c1568d52919b23341458d1b27e2346268dcdb106563472466c0370c3e1884129881f08324234838832506620cac1de88cd1ae636a46dc8db11a92347a3e1c61f0c4235ac6a88d9f08320c94198832b077a366c6d28d99119a20e43e18db11a3634746a44db18c3618840e4814104712f3e5e78db11aa2367c17083251b3536c617582e51aae0c946da4bcf9a5e34ec69b82df064a34e25b6c2eb182d1106236844127e6106c30d86212786353422093f308362db46e281551a5a00b45e7837f1b4e187c310841906260ef46d882791b912f3e6a6841b02aa34b40168ddb1ba22f3c6e4c37f07020dc41c18da71ace37246f3871f02d61a04165c36905960e126e8c41b1bb64f7420d81551a5a178c2f0837f06e2369c6e883da82ab186c31081c902aa08e26e8c279061636c25b6cd4d08824fcc20d8b6c9a8b09d4145828d1b6234b41568de096db19dc30d862106fe369c1758c1727c608d2220d3f3083619dc30f8621088211b46e88d4516da305c9ed83c708312db66a68dc527de04846e884410836187c31084190c3618841de83c7046a2db46dd81b11a5a2334016805901061f5c41c53ef88364ea29edcdc51a9a0b846dd4d45a7e6106c6a293f308364ea420d93f308da13746e8861b0b3218842c38121046a) (q (ReplayFast.packedGroup 6 0x4e9616b83da88fb066c2918ba7173629c429e807d08fa2eba9d0c5ff1146135c3bc53938e3615429c6c3a5085143262ff90c8a71744fc0fe44978b6618142dc84972715499607f84c324ca07f29c5cd43101644c29c4c59f1b014d368898bb6a4830384920931ea657067c1fb832ca62b16bc1d29004912b225494b4d7982d635e2966c453252d4b0e1d48c28a56311cc99852178986485a94bc5a90bf215a294ac74b11f621ac2115293a4fe3602941c5ff262949f62ff9078a4f316a494a525d8b7e150431d5049a0921d2a373c6e7099d495e29490228aff03fc26185ff0c32079c1f98759041215f440a857f1141485e294850e89cf485c2735233a3d24b02865c5b9219511fe226847ea37b123444f42f58ab216dc17a874b08e24a4a3a7c0e31d410bd62db874b11e223e481882f50ad246f40df4497917a46c43a79257092d48a637984e09b872194213447d81fe11cc92580f8826b1fb409a411b88fa046a2bec619098603fc2948dc3040a15f44508814a42f114439287c2a42b151417c521380be078c0f287c50fea0602900c3a50e9547ce1d290bd162147961d281a121c1478e26189809bc317fc6f0432d875e22f487588551a423ff419680f907320e7438f816b06d241b411c50e78bfe1bcc21190e110c6174c8734849905a21241b445438f721e82255c543095522564458894a3ab0ebc36d485d90ba41e26d1c06f04e1197e32f86690e86368a8e1c65b0cc21af2895c6590cbe1af2354c6a90d79449e32d8661048e0914890c6bd0581447e7198796a223014c9354fe988023fa2587c453161d43b626189811225229644f88a4a1d31d7c20091a2a1834ad420183989b5b415c7198daca14f195432b876ea0ff16e486591f3064911ae254904d08d5418e6e48ca6a0073ff494692609baf0b1c15f86ab200510263d584091bae18fa822c4a723a940ce2d4913aa0231c147b94ff7833643ea6fac6f318d51a566fa8f4e85ff1954331873c84ab1a5417f82549beb3b240db8e0a8d4737d43514fc983364aa27dec7590ea632a2709c7591aca48022c3c5870bd938462c587a69beb195c33186fe9acb18646b24de78a4e4dca6f1d2b1120d1a8e346873c8ca30e641ce83690d4619426b3c8171fed147e35b85f908a6359a08dc1170a3e046c0144ddd9bba0b1a6f0c7592629377692e80a49bb710048dc4dd98de6038c2724dd78b1648da2abc51d0a4211f42ab4dd580fa48623b9cd29110217fc37987728133026412e82be9ba705d469e449f8e8a127a6e8d18b21da18926e6d04d03a1372e8a087489b93066c8a84dc787f20fc45f44dc591c60d1460b4dc3898603fc10292330a1d36ee6dd8fcc9b6f0fec6db8dafa0ae38cc6d74dc1868a10a26dec3f703360ebc19e8ffd11de23ec82b886b1b7936fe1fd90e10ba637e26dec20b024e109a6ddcf370c723f226dcc5c5250536de1d78df49b6b0fec21391351b6321842e990e89b5f0fec6d6c7950ba6458a6d5c3f30336379480880f89b531bcc6534da78b6e0ebc3a64da58f5244426d1c44d0abe16826d0cb9b1b3f1adc5b34d678b52359a6cdd0b90d0a4fea6ccc36b02e5365e74284db1f7905ce0d281729b1b162c93e4071835201c26c5c4bd096e1a2483a4d8780c601040534d818f7221da4c0c5590bf222824bec97d130200a26bec191099935e6397872906d2194642686509acf44ac3a74d6583ce4a5a195c5a9065513361db926c822f045c2664d5f8352023c0e84d5d81420edc0e74d5b88224d326acd1050b1642220d7c219043617740d74d578ec21e84389858b0e69355639688be9aa716fc2a0863c9aa31bcc5ec4d4f8bfe114c8a64d4d843608642c685dd0c79351e0888d458e36147a6a1c571064a1c94228874f208a125a6a0c6171c66226c2e587949a7f151431e85890b1a146c2f482149a7b17e49894d3b8cc2091c12486670e3a0cd269cc5f7259934de91493929a6b16dc8c4433d8b6e0cf2697c5ad242922462d3889086b70ecc1ad4d2d87f2370a692c5f123c5348e2d290329a4316dc90b4d1d8b6e484a186c2a70619346e303938a9a33069c9c6416d80ca05b2595c5b71655237e01c88de8a1b069c28643258b720c9268bc5c127113126114932a979f1d7c1fa879486db0db42b04bc786c60f14164837706112db6301911e8a2f08bc100450d844243f2251c52b08e61432063c5ed018e145a034c0690946120a50ec1ef0c421d9c30785ec9427087c0d381d71c860222482c4c3273523ae3d68200919b233452148d98cbe196435f48d18b4a23aa466ca210de6270a3e1c5b90c0a42c23dac44f089a15143bec1110a351dd6225844f0c0e152c27e46838896113432f86590b7e153425a84b7013e1afa33bc40d0885191e22585bd032215ca195c72d0655178e158826689bb384426e88d91ef60a2c71143d787ae17b22f0c5df1f660bb47d545df85be0b9c7e045d78ece17b22ccc40124f1165e2cb85270a62284a2cbca1d0a5628422cac5c3096d15be7428e9105c639f226ece111c5a3e2c13c8fa088db17c48c292c288830acc166441d81ca07da1adc25b06b60b1a1e3ca231436114c51a432d875e4d6a195c5fb249a15b2192c6050ae50bf606f80e117a50b2e2d58904847f1dd42e2877c82ab1704863414f8b5e47920a5cc4b2016312208fc3fd0756) (ReplayFast.packedGroup 6 0x16bc9d688b312ea22f463c800519a216bc03b8b231afa064461491831a7232c466b809d252527d68c18c2a891336b48b187fb111e205c24481ba892f01240ca4077800a335400289f703ba01dc24b90f10b7227d2697c35302b9125e4fb81dd000a125c4fad1371999125e0028cbd13ee077403b82f90a4627d4626849719730f8463c44978756077465e82f90a4627d462685b90c0a1534658810918520d742a28cc708e6180c2db84970d66096c65c817520fe15c48268383058d32e68dd909f231527de0028b9280ef01dc0028cd093eb0394379853112d248fc6dc45318c061bcc4b481bda27e1de203bc07703ba066c24d88af20ae081445887f70bee188c2db90b70f720eac0de43738a7e41ea0dec0fb093622cc87581b1037e3d4c03991f5077501de0028b9507560dcc2db93ad116643ac45e88af20ae0014311896d036201dc0cd8619037a06fc0ba916f1ffa4c345c7872526ae2e5c305857107de1db42c5854286e700140d893ef16ed01de0028ad700ee0eac3dc8f5280ef001459189f50a6201dc2d7839f275a22cc875819b037e07744579057040a0164807817b02ee121409087b9077a16bc9d688b3117a0e7c1dd8273010e1f4c3ea880510421d2c393872b06d20e147a283731e0127d62d78531275a22bc82b800513ea498463849f58b5e4eb400287b91b2631e44bac8b10fee077430c875912ea4bf2298c077000a2e2c56b8531254a2e3a298c5af073e001456b819b0bea189445990eb037e01cc45e88b1110235e40ba85bb0a622ddc7fe8d210e4a1acc2bb91c908a22e341f08527098648a46264531800a4fba03bc39f0b5e001429893fb275a22bc45888b3110222f487593491a5e066c9778cb913ea27dc03b87889a5f2c6c6978b1ea6932c649a48caea7f72e2c5c78d2f171114c62b280050f724c3c29893f9164632f42d793ad116643ac45887f7115e415c0ee839f0bea066c0df820500e603ec85b8e6d02ba03941ae8c4ca7f31b147b693f38d6e30a2298c39f0a614c3e0028cb08a6317d45c5897112da2b5c298819b0c4a22bc45888b3261e220445e90eb00ed4fbe0f38ad727d70ff487453b9a5a64bf29dacc830a5632529d0d31311f14d3632d82450cd6484a995c6dd0ac54c4e8579374a5cf199c38052958dd615bc17482ef1f5546fe39688f6a1e7024c0ae50e98bea43ca6e8cd650982140a6bcc5f51ba101de69087270e5601da28fd1bf078511d62fc85a90ab2068430c86b70a3e460c874933111de23c423a88511c6640c41cc879526261d746bc52778b5245062fd872d2402450483c51838b66460a909c73d071d46562129093a32a07f2030c5a90d42227c3a580610e5e424c9da51f381c2114c47e4b9d97722e742298ba89b33439458a41f183e236628d7c3a503ce41b237bc3a50ded44d693b84fe800b0e9400250e1812a06340e740058e120012836c3f7034244d25c0c54b05f125a63008968800b00145e0496981ca07f2471c5fb0e5a41e2002d11310ae25a40d88005170206444718bb49703215c4b481b1000a238c5da83a5000a25a442b8ae10b7a06841fb90e10846171c2e988631a521ddc39290bf07c22e948738b7095c34f045c04857a78216bc9d688b910d622cc45e88af10a2415c1d283f70342215c9dc8ffb073a1d34213820b0e4e078c02e869f05020da4836826a92d3444c0028969262a2b846e2c3f7075e0ef499591ae92d300144b48dc523e525a69f185af275a22bc82b88b3075e1b6c95289689b8b0ebc36d80051701118e39d84630af125a60cd90eb01f20ebc9ad85b70c3225a41fb93569b7b47545bf4975915e22c469493a0800b4f04002911317050bd69739078800b0bd40d880052226238e39685fb0b52156430c83a507ee0684900914d23da23bc223803d20ae214444d8ffb04164d8c909469391c637145434005a69a0bd42e080050836157417c82010c0a064434985470f62191c192876d09e613ac2f69113032215c4392838303a606a46de8975074a4a52349c2f503220be430285c1064a15c4349846b0706073a2ccc1e70b314f761a28424a75317ec3968e20a46716a423ec72d24010bd617a91130e7e11f45958ae30336186439f8b9b24662eda960c7f723d3037c0fe447da3d2444c17c854b0e7e134423e51e985f214f42a585230e7e444c56e8ad92752292a6dec1f32166452c232904d27d50bd69ee91130c322b6c1d7819b0b6e4fbc5d185fb0e5a4b046de91e914da0bd45cc53dda7ba444c9f793f2a7ef1b141dd8da11e994fd61968816a7e716dc0cd83af0bfe18645db872d1b7a353c5388b9b05eb16fc2a682f4a14342840c2489588a6225487753f1a5fe03c29f7c6050b72066c1d783f7261246ba9f6c461209a4bfc9f5d36500a94fa61f08b72a7c74f0456a53dda2262b8a9edc5a90e5a4b729eac3f70845421e8438206a1df149487753d1898648fc27150338bf640ca9e7c7b126414f2e480890b1aca4b1e44b84c1258d4f162fd9078a787336435b8c2ca11f0ebc84753c1874a42f29dec53d0c794eee2a682f8a75f118c3e15247a48e22ca42bc1a110ad132626482d90dd1215e1cc8857215e206c9d752958b660fdc94a53b9a40223bc47c9057215e4ebe7fd85c70c514eb62fa8628a61f16bc98752b183424ac29d4c0ff0b660fdc0d093610415))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2e7c38f9305023de295cceff1d72159c77a529d80de4a722f9c5f30a6a18aa958c6150be64a0269fc60d0ec21e3a28dc10f1a7e089c2ec85dd0a36167410a52a7915e38cc5e788b3033e0fe41965293834e088c10d402d805a19c426f928d89261152944cf5308763cba899d1331c61421e1fb81a103ba421a8b2d16503d6284a81cd26120724dd293cc5f70c5149be07a9116a4d305f44884d598f5235626e3c3f71b8d34fe1138d3e9a7b169c69e4d878272361a6afc5c31abd491e1d59308a1ff16d487f523f8aba4dea914c5b324dd09461d58250a44314b49b050618b5641828f3c53719b5458e92987a4a00b38cc6ed4db588264a1228ec71b0a390b5e2d883a32009033616b80cc84171fec87590571166082a312cdb51961082e31285c722c50826443905701fe082c104858123cd43861db90e0a3eb0e941fb8426a37b157c9654e399c7237028a4c3450265447e88f88aea28b451465845018a0a14042638554a28b14dc5574aab956215d4555451d822214fc263851c905720ac3bc513b8fea21d2038c26d00e144c61a28347182d438605090369fef01cc0ea461d8c3a45226e9c4650ae5361629b8dd5225133160ba914486b701cc1ad453b8e36131c29d85189987104c389477d8a56491c9cc44759fee16cc2448475273a152403b86190aea361404d8cc31996309c0d085590d6e0ea4998847108e6331429f84c70ef936162448475273a152466884891fee16cc2a48d8503ba17dc31488b111661fdc45e91310b6613340e7839f27e61d32445c3b721c111d62a48cbd111601dc30484890b8218f42a2854902aa3fdc2d9913b199a335c5028a01198e100c0d0847308ea3504614888f1ba613328c6c6b708e622460ba88909fef152403b888b0c123fda89dc0770aea12227fbd0411961330e311888a996f16746c58051096d11d61d4847495a3162c934488b9b0a2b442a4888b19a106960d2818703a1222e2a485af0bee18a4457879fa0ae498463c4489891215245914489a2761e7c2a582f900ee4c843d4860f208236140ee8549111633342fe817d19ae100c2ac85b7033618642444caf82fa15b23cfc5490f3e2c8a445ccb5239632ba3cfd18d1b0a01dc1f1879f033615247fb481987564c246b3479f8b6e066c03b8609208207742a486190ec21ea48638975040219046c9858b07de15143cf91630e16205440b8819103a40c4875888b198632b465b910188e6160a661c5b7220243bc661817d1a7946362a4913b1645451e7f980f6a27736142a48cd115a215248c683fd18f144068ec8caea11f15c42bc85bb20e53fde66b915118f13d5623285789b6b14ac6634d858a922e4a6a7c0310cfa0e122f8cdf91a9e108a2a4d1130a92440403b8d850be236d42d98bbd178618249ce85c107f62e9c31e854503422ebc2398d41111e15d42668dd3176d36d60aa8bbc8be30e942a48d85013644042d980770aea0edc2668bb71c0a05d47fc85f1116222cc81888bd2332124c3a64daf85e23cda6c2c077074a0f8c5718bb38db62e0a5b4d2cf073915268898b67220216cc35b8daf220212143628b69075a1adc2a485b300ee3db46c287b70c12170431e854507ee36d42d9861925622eca6dbd28910d10fce1f983fb170d2da65b491010b661adc6d7d001251a46025b4d10116d21adc24286c507ee104c7aa4b698a9201dc0aa857517062ef495c8bb68a932da457e8b6900ee15241f183ad168e43945894b69a20215246d78b6903ba367c61e4dafa20201dc2a49147010236ac1f18ca89b3f0ebc0cd85b30c3236bc1fd900d11de1fec8b185cb0e9a03e48de881696d315248808ff71b6e2da22a4d1010b66121403b85490f5225d4362820107de367c0ee8f6d0d6e30cc57e817d211d367e3d484850d8a367c7b645498a922b461f180768a930e9456890d10a922d02568cad1220212149fb4b0f961e2c32568c3ad075e2b42880d113220201dc3049041173507c60c381f09b6b06846b392b51b6a22f41ce8281230144068899315177942de0d083f7041538f62e1818f27d936b689885709af317146fc4d4f90c61fdc8bb4d23832e45424fbc739219525d6863858b1b491a8e39290ca8a931b6c650448b8bfa44640be90a280ef001466a8005091601dc9ce8cd1091601dc9ce87b913ee077435185a90e5a17ec0028ff91a4622c422887f7206234a485b913b02ea133411f86eb0a0215244ba4d438eb24a9a615c91322011a8e0028077199a122c9ce80050d4632c43dc80051afa4fe24bad3f919611a8e0c893528917001465e8c2b0d46001430c85ff00ee35e42ac872d0b5225d498784530ad206844478d4f24f2226c1cf92c308e61234245809b21c2331c23485451c7925d639685ff013a15342d485590b8218640d092211a861acc4ba4d79985600146664d43813a1d2c3a3839f0d6644b42ce932c80ef01dc6bc4c2b8d460be42a68005185616cc6584c2b800a01dc3518b2305f215142a685230c0a16e46be819120fe41340e7839f196218142dc8cc7185211cc35b8d428d4700143518cd092eb49e44778451113611c425b46a3800a32f461587b90b5e00145c993ad1b2625d46d68f750d463dcc37991c998f241ee1f08c4c9b5b00143968ccc9af30014591468f80d609c2346c68f0d1a42c2615c7b91b2627dc0028cd1197a) (ReplayFast.packedGroup 6 0x2540ea50b9a2ea238284dc1a7043e390ca038088a12f0dbc1c74125a71e18aa056c0fb024a02b410e477d834e088c3be508b83ba03842949264a0df1c6c3d146e181360752267c6e1099d41b60868d5a9b8743ac6e146e98dd61ba281ec0e31cd140d6279936c8cdf069c3374f7f8cea4a322f3c417023a1e9c2f385eb0a42167410e4d558bf635527b7c3b7014240d271fce3f09353d96125824907b53c1e36282bb057a073a106c1a107fa16cc07f81e724420832765c00517b101de4cb807712753b160028bca9d67001453f4eb18d2631346148343155d3aa61f88be49d4b06a481e4d9185d23dfa6c7d09f24a935de2ac8d270b0720442c14d758b72491a6b7c72d23a235b68b490329ac703d43078ff29ac3087c8ae41cb844601b20e2c1cb038a1682203c229080d357e3798c5e9a63181c9de477ba35a1dea42ec5f7256d07663ac81d8907f16bc812483d9b6e10923efc7530f030e9486f431fa0ba0c7a3bed19d27451b4e3a984a48d4f031c3d3466f8446170433792928d3321ac2d6466f8086085a29cc5390b5b0e948864539a62621a227dc75910b912c62d791a08957067c8fe44a58746437a250c3af1bf111be95d87a688af0ebc872430b8fee25a2155c5ad08e61df2121c605209a41fa0c0c52726e64ac44574159842e43d410e4143888e4aba035c4d909221152005c2ab00d6002c0a193e70d8a357c21983ba82870dc4783406d8b82190a005c2ab028601ac1bf800b1d723aec03690d71d9101b618a8ea51ac2358c3558457055a4f9c6fb830b062e015c75e8ecb02b20b9c76281290a1620f2005c2ab028601ac1bf806d0d5641bc00541658a1614e2005c165062a1aac0b582430016363c77f8eb51b22115c27d803b0cfa3d7c22381591eca13641568e0d00b2124422a886f0f7602d41858f2882b31294362400b82ca1c7c18a816b06260c2c0ac81811ae235cc355845709f63c7c01d816b27ce0024006801700ae002c72c846f0ee23cac21f87b90b820eea237c83f09a21364790815301e1115e2c680088607054c07a4181a2761b3c173881f20e211bc16780b51d6105667538ef31dd61b3c0ac4165a7ca0c540b586870d0a3dc4759871f06260c2c18b8f571e4a3dbc3698159816a0efc168909b06d101b6155806b00da3c4418186852172197438087851e2d01b603683831e2901b6155806b02860dfc774803b00da3c4c33e843302d6090c1cf871f02b2207c4128829100a1fd41b483bb03620604a0a81e10ace3c2c34486cb1ada35bc36286bf09421a640d3908b133241b4502415986fe3ba401d806d1e2610cc89d88c31e060b741788e570d8a0d84187815309563aa4786850b08ea300c88383ba80db1a940ac406b86fe01aa004c00904e201b42d0406b9e0a1aac155806b04e20eec6af86c480d73afc776803b1e0a1aac6bb8d7502860aac00482ad04e2003400b805700d601b42d084fb1e660f9c1c183711e723cb40b5800b1cb603bc25881648287050c15682ab0b16167c0e883bb08664dba0a1c2ab1d763c140a18dfd005e1a9c85c8f110b36162c36286bf090a19bc34586890d0e3ba478584b71e2a159c22b9091104e230c16e82f11cae054c219836082b342e478886c50d7e1214337868b0d121a1c7748f0b1e2a159c22b9091104e44ec1888f0282870aac3538f0521723c4475d940d1e16050c18e83111d521b1435f8f0309661a2c34386cf1e1a3ba478a84d905ce405c84b8d3082870aac78286a7281a3c2c01e814321723c4433d8f13282e1b1435f836109661a1c16e8f0d1e2a136480b87812799050e353940d1e1642e47888121028605340ac8ea91cae3c3405884db0cf61b1435f84850d161154774887905e21f7c0735417887e3c5a832d06504b10aae15d82ab1e095036257940ca2770b9c461467f9c9623a472e423d81de02f410a40d9802e003c05340a3802e003c051400b8ace08f433f8447282e096406c800b0f8a21e43fa901701ca061206cc0d501b244ec0c254178ace111c40f8825104e1eec3fa9091030a035c80b541582d6060a258c4b10d894026340803b070920f605a90090fcf040c3f3883ca82709dc1c25355882e1c6c08e9354a8230e8c88650ab874642aaa07c2272649503634486c2a81715342df863aa81308b49d1511d8b6a447298dc40b2635284e0d381d71426501e0a281eb0429501611793a2a7a3180486587c302ea11449e881f68a37151428d5403839e11ac17c4305860a0b32474c16b0ace1c7c0c188e90e6150060c1913ba276116241fc5670e3e20fa0c0c16b03014ffe0b781f4a6971afc9a553fd8d7e13729fdc6010c0633c29fcc5d30ef14fde2d79206a22b08ac04e9114a7df089c82053ed8be64e3e9c781329047208c8655345882a07bc91b8fff0b3e4d12061cf471e3a0efc79e404383ae074c031804301853f3e20584429f973f2c3a28fce9a2b038c68a5327834e08849934dcd8b7a063c6e65399834e4cd20b3c0eb02cd4dee0f381a107fa08329b0c5ff01c247fc97e53578ce21a7c24a86b8a693452c8655331818e4aea24ec38707020b020dac5b50b0206d424e51598b7a4562996c5bb27d91b9637282daa3cf14bc8f3462d8b5e18b2987c5b7075e1d2a351c6030fee34a48dd86a320f14c364038901261346ec8e886a382ea1a8a967c7ab0401)) (q (ReplayFast.packedGroup 6 0xab61c48f290ace0ab2256d0671e3e19ec12a83059e52159c86182ad86ee0dfc78d87c71e390aa60798dff00763bac37582dd28323c64a0b82a9060a419c7918f1f070e0dfc24982991d7a3c740e781b715f10aa601d8eeb07123ca41bb837f1e363c741c982a59e060a8ca10429386ee3c6a079c03b01e63baa126c139250d03ce16e83891e520adc791837f24d502ee0a6805781b203ba01dc2dd05da0b9c1788f191cb20a4c6ff814d007600fe21982b906c100ee17682e71e320bc472c82931bfe05340208d730dd61e3412682dd1746015c01f803b0e0e3af41c5837901ea03bc78d8017003e02ec22d84ad032a070c05083931b463c0a05dc0d9054e3da202bc24d17460bb41738f1905e239641498dff029a010433e82dd01de015c79182bd01b212bc848882728260ab478140578dd60b9c02b8ebd0716237c12687451745015e1268ba305ce0a4c6ff82f11cb20bb478c867d0dd60b740ba82a9103e20a484688ad01e61a441488057090a0a9202bc057054e3c0c34f814d008203bc05d93b71d55015e0a68041014e015c03393b31e0503ce33e82e705da3c641788e59052637fc1268ba30552209c848814d0dd60af40798f07095f0b9c1498dff0cfa09343758485095e12cc6b88f2109b21152079c04105ba02ac0518485095e03cc6b884d108a90aa61c2941305223c0c1568f228527093434a8ba3051e1bac1498d7100620b9c1788e5905da3c6433e8d4f104e42440358f2102a6382c22a8f7f090a3c8c7ae8ebd06f23c6c36282a91ed30e4c7814f5da02e3ca4343837b1e360e4c7818f278552440a705c2dd0f7b134407a46958dd609341498d7105ce19f4176838307020dc446f86951eba3c6c80485670e3e209441387bd21221cc43799016854b1ae434f869b1e060c5c79342938dd60bb417382931c1606c478c8f690d2a06dc78e84330706237c804881f211a0eec15d82a50d2208e4781511182d6347a7b4c2e70526382c126838107562e8a149c273052609e47918f030d124f92705c2e705e239641768f190cfa013401882dd1c160e127aec293051e09e4791800b1e39382e41387d91c16020c090804d01ea4a1c2798eab02523c82705c0591d560c9e05d83269b3713441814d718e0e3bd25d1cef105ce3c7246fcf2905ce3dc23c6cd7105ce3622383cf5d05ce3c7a34ad37f1d791a4679182e71ed100e616e803917460b943c640398d2a1c1c16e86911b360adc158838920ce0e1c1bb837f24220ba47948f1f1d7a3c6c78e856700721f1c46f4d9b9c160ba46ff46918d2a1c1c16e86910bc6507470745e3808a178a5d1ceeb05ba0ba46cd469585ba1a545d182e905ca366e77d941d1e012e8e34a82dd1dd61e361788f25283a3caa34ac2dd0e0e1a546cd878d22220e245d18f5f1eb60dfc3a28f4897471a543c6838705ba2e8ca0f4d9b8566366aa0fcecf283b1e143824ba380e62e8c1bf81cf1ea206dc5985271a11a08e2598cb3101c603945254b3194ae037c56d46958f1a44440398389070e0dfc0e7927105d23dc434a8f5d1d92159c56180e3166149c603981cf1e4a3af47948f1d1e3e06dc26f85671661474e0718ac28f1b0e241c3870705ba1e348e9837f24220ba4a128f28a4d71d1478e52119ee249c47b451d385661b1483392108f1b1e348474f6d9eea3db43a28f528f1b1834382470785ba5074a0f907528461a44935838700a601148e982e11d7a3c7c6ff812b07123ca42b38ac326ce15dc3c685bb0e0e197412e837f0d865096a108f1ca3a7507c83a942323a60e2473551d3a83e41d4a11926b00a6507439291d2a847508c72c82df1ca9508e17582e11dd549ae16e941d20ea507c1c483872846474c839926b20d61c128e9c3871cd6398c725856705ba50948e98578a84b0b7456183450e0a0fa46665423a0ea0b84a0e94230f0a3caaa11c2dd0e0950863a28f22a0eb507ca0e82dd1e3241d48e9c78d0e0941d672d82e51dda0e2434883871d7e508c1bb837f1e5a3cbca10907523a641caa10cf391d7e00d479985792841508e79c936700a63ccc5d1c5671586037c0718ba2a843159c3e38ac301c6405aa0fc2dd01e9507616e941901ea505aa0dc16b0e3e4272a0cd41905de0ba478c54199e4a0b8479b54179cb639a41718e58a81b08b423a540791c222cc87585b721554f9e21193bd90ca43ac8554f6f911600a208ac1a711160edc7b781d703a61544046818702294eae0ba8d6ea7430e949d09300a71f419c2bb5373a08e48029b7c19f248d4b562fb81e101be4eaa968c5bf0a824b4428c407980f24b5295bd2b71a794d9e02993669e6310ec798533f847608dc0d3921ea6730fdc1d19338a10b0fec8029084a65b11cc29685129bb3130c6ec51c58e5a4712092c5f701be0d14092531382fa4662244c2350911447e88f849aa5771cb490152b7911e221c87752b18c060784451930ca55f043408292ff209a0572353d109082a1db42cf86a70431139e4068811110624343bc823f0b9e139a94cc9690ba64a0a657c5fd195d4a362288498a4cb1c6c8b1d33f22c548760c9932ca43305d40fb401980324872908c5bb0aed47f611490a4a35b14b490851a18c02038492b41b5a43205d40dc81bb0e8a06d289fd13f1c2d46760d38411243d45d69c586b0a27716cc3969298a1eb0fbc1ac8442a1af) (ReplayFast.packedGroup 6 0x19c003837f006619ec3678eed1caa3be421982bb010a3bdc26c849100d621bc8349071111a0d84090813d1d4e02d40b282d11dfa0c6c77983bf06e23bba042c15306c1001e033807300ae00b401d80a317463be404281cf1d720ba472a82e31dda00cc33d844705ba001c1bd86871dde05ac05d886f00d63bdc0a980f509a211542428f2704d502ee05d8ea7062a09aa003c2e91caa0b8c776845105ba4ae4061845125723ae40db82e91caa0b8c776803305ba21d443c87f50fb6060c0038b3f01b2071a057c29f07d9021601d80a3174600b4033837905ba0b8c77682e91caa01241938ea700b202bc6b58d691dde05a407a80ef0182021427a82671fe509ae1c98ee884cf0e44779842d07920fb40e1c77f1e01021602c80330cf611443758ef709fa1244094806b0c1621e40ca87db036202120b4c0330cf604840a98ef7092201ac43c87db010a0ec404340d98242054c04284911ded030e019867b00d611646cd8ef68177090405a80590f7502be019867b088e090400f816901de04f40a98ea71dee02d402c92db00d5028e033805701460e1c1c48f6b1e9a00cc76381b7015e0ddc7a040af8ace19ec05740a380ce00cc33d802d05d20b8c1c380bb1cbe392c0db838906ee39ac72e85670cfe05ac05140bb85ba0e1c019867b059a0e2415983771e5e3afc79c8f2d036e159c057c16b11d2028e379940080cf015c01682e905c600ec16e805d00ce028c7008de908823822051c2dd056e3cd47338f4d071205347b5838706ee3b1c0e18f4080cf00ec6fd803b00ae3be416e802d05c63bb41748e55057a053414f836080bb0dfc7768e551bf610cc15c831880af19ec223802d05d21b3c171803b05ba028c2428493091e0174033837f1dda39546fd80c30572010402b405d84820e1c7768e551bf6030c02480ef250e03647538273054e017434f826b105a229c1c58eff0e3e0de477740678146124c242802d05d20b8c01d80af1d7237dc7618e4b1d7e0ac4022814d014e0ddc0338ec107263aea057c0a3091e124c2428447005a0ba4171803b007a02ec7768e551746030c0578eef06f60932057c2dd02d637ec020824101de4a1c05780d91d4e09cc153805d0d3e1f24418905884ab0e4c153424d8e8a3bfa0e3c5790c1603d205dc0a30926121401682e905c60b741c481c71e72383405d8e6a838f028c2498485005a0ba417182dd0e8a38147978e5f01770ac402280ba8387159c01e867b05ba1f1c3de8458818705340a98e06814700b4171803b01463bb41c4837f06f9028e126802d04820b7405182af00960954133838706ee0dfc32980c30552070c05a93d9054a01740e38f4307263d420e3c67b088e0ad401e829310de1d143dd816b1e79030e051824d055e0dfc12a82a101460934157837f04aa030c0e382a48187093405182af04aa0ddc1bf831301863d647a183911ea1030e12680a3055e09541c3837706fe0c0c33d87450526030c79e886f100a4442181cecd056b1d1476142af805a028c174838906fe39ac3a28e5e854b0c1478441c39d6a1d1475740a3805a0ba401d82dd1caa028c77481c3055e0c5c77e82a509b20c0c77b42a58cf60a9422a42af806637ec0a680f4838700ec126802d05d239540518ee91ad635a433d84d1062e3bf41528455005600cc01e8dfb1d720534033830d014e070c2e18da2854b1a6c367886f212222ec46a870d0dea3c043c8877107950a7e21d8f00814700ec0518dfb038f0a1c07940a3853e1a7c01d802d05d2395412686b30cf60b740a68041054a3bc41548ea701ea03bc26880a3055e071c75c42af80ba02d4134844704821154437908d0f7641640b5837127290a961748e5500821a7c16e8285054a41649438ea6853f00ec01682e91caa093416e802b006600f46fd8eb9029a03bc05181c705690936016803b049a00cc01e829f055e37ec75c82b9056b2e8c3a2838b1dfd0abe14f82af05620e24150ce050e8a383214fc2e31dda38041c482b506f9093601682e30076093434f829f049a1a7c15682a0860b1d1478a42a18076093434f869b0609093601682e300760a84126829f05420934156803b0542093475384ad862a3ba2150c273054a19ec01682e900760b7482c84ad1192232c43887d908aa134415082a700b2021c09084af053a03d472a44af81ea395a150c273005a0b8c01d8eed1e0a41d4150812127923802256c2730cf61ae214fceed1e0a0a7c1c4837d9e5e1d1479c43059dd20c5c77e42ad855e0a74784874507123c52153c2a71bfa0a746fd42a7854e0ac477442a58cf64e9a126c27301e600b417482e300760b74152824d0562395475382a980820534943424d85ba3bb472d8ead008a0932152c2dd1bf638046f48df300960c9a079c69f092619ec027d3a7047100b60798f1f0cf600b4242803b009e3baa149c03d2185013e0278387007a3af2079c2931e3a00ec77580f307123ca2149c03b06fe3baa079c03b1dd60b7483382a500763bac1c98292805b00ec77582a9005a0acc14e82af1e463c0c78e80f306fa0e4c78d40f38e8a3ca2027c38707120c1475e402d81e637fc01d8eeb05ba419c78f8033005a3c8c34582cd04ce3964027838909be3af479482ad202d00b601d8eeb070e03cc6ff803b1dd60b748338f1f092600cc1548ebd095a396401690671e3e))) (q (q (ReplayFast.packedGroup 6 0xfb2154cc4d18d6055400242a79aaa2b0a152c72522b10a8e9dd873f0b821534992917d013a10fc0eb8cb7039d0a868af860927763b2c6238c5f18d24eac883429f834e043410a429d834e466a14dc75f0f01048e0918c5085271524626404980921c8c0ca41c7875e453a091cb730e7e048c6268c55160a0ebc0e38c5f0c0a0be49dd8d530a4603d45498c5b01c2397c1c193d0838f048c6268b05075e1cfc62a85bf229e31a430490c7208231ac07a8a9321ca0384623800b17b20fe42088e6082971cbc394920e824731445b985bf214a31a43018b050e7e31540918c4918d6052c2a0851b1aa60be454985d918be21f4070851922721c2c91e414b989231ac2df90a518d21d4c30b873f18aa1c1462d84c30526052c3fe81c685271cfc62a85dd03b607bc8208c4701ea2a4c0709117226e34cc9588d5e838f102c62a933b042e03d454981970756038469a8e5f02d30ecc60b414b88164d0439f8c550986312463585bf214a31a430187530c2e270c4df87f7110240c489c8c5f277603d454980e1234234cc97e84511142311c19281db080e064c939412396e62c142df90a50e7e052c0918bdd04d61eac0e341238b7e429439f81dd0526048c0e387ab0e0a31646fa8a970a9a4eec7b18c6302fa40b43968ec909b61f3c7b84123852616fc852873f02461eac3828c591bea05a2091c73f024203d414982011cda03840918c52852716fc8528c68838f4c94549414b829616fc852829314ee2f6c9dd8bd5038e453a149c1dd201616fc8528a9522464eec3fd91d918c1052e3c885bf214a1cfc09080f504d607746e4814b236a315c0708403080a3982135c12101ea2f6c17e8bd30e0a35447344267a442227c2e692a884ab03fc29684730336492c88e4087810e48340e7424d8c0e5012120c72d1129013e2a2804e838f0eac57441bb837642da0e1c60101c207744098ffa83770684910417191ce4a720b7c47318b505a6090926e82cb07741654153a04e4c7a051c1dd234e028c40a414d9e1e0a44774413da13e06ea081ce291c3e09d470a4101844a110a061c3a301850366239819f1aed030e0cf80c19a4e427c88c40bb8e7234fa05acdc3223902be7d2828d1f3d001e003800b18bd028e3fb931e810f014423440858b62067c8c44083843608642cf85eb265101ae011802703ea46f2033c0fb24c901761189336809f08b4036403f8bfa49a201dcb731526315462d802d8c02422a005cb0526722dca003cbd9082e31aa000c03b005a0ba40278e55000e3bd4026800b17460b8c77686cf05ba00fc77b805d0242053409e8dfb1d4e016405a829f00020ef41f6877100ce3be4338808300d603dc26886f5119e1f8423a810081073be43c5824c80d735ac6b4808280cf1b3c01f8ef7024205346fd813d1d4e02d40268001077a0fb40338d6b1ad21a2470e806b01ee020e0e18ff280d701343448e1d029a37ec09e8ea700b20ef405a81211ad635a426884ed01d201ac3ed87e902060404284850b04063bf4352808280d71dc41de80b500b235ac6b486cf00d63bf435280850faa1f8c08181010a12080c041c08727fe3ae40db802f0105021e2f6876120750216367877100d63bf41a483bd016a01646b58d6904820214780877f0f0617b4043802f1d720de477783bf06363bca043ceff00b2021c75c837927fe05bc77782030e3e040439887e50aca1f5c9e38194810f01640ba81b7071e020c0b887d303ea1f841018100810b192c33c8eff06f60e2c7778eb902d600bc3df406b90be235c285806a80cf1dc402c804d089635ac6b4829b0506019c77c8ee91dfa1a2435582470a1638743b181031fe61f8c3f480f71182217c268806b8e1e191437a4001816a0164367806b1dfe028c0578efd00ce00043e9907105a1019e1418066800300040418087036e021475c8ee906f20e4c7774001800200bc75c83791a3e3bba057c0b50a161f9c16840a3816a1b3c426883b05a1021624284951df21a24793406b816a0164120837b07163bbc75c816b005e01ac41c82d080d7212c3e0864f06d1017601d802d05d2013c72a80071dea01340058ba305c63bb46b58d6905ba03d407784f71fe601740e180ae80bb0f3c1e48eef07223bca027c00b000e00b417482e3009e3ccc7318f4905ba0e247af84410e8a3d6a027c00b005a0b8c01d82dd20ce0e241bb804f1e5e3ce479687451e6a0a8c1c98f0480af1d1479a404f85ba0ddc83382e9053a013c02b803f1cbe39741c98e5680af3d2c79f83931e19013e16e9067053a0acc1bb804f1e823d341c98f0e809f0b7483386970bc60ddc1568273009e381412a8e02809f02149ab403f82a6013a005c007005a0ba4171803b05ba0dfc0058eed1caa3bd402e803f1dee013e27980f4807f0174027803f1bf5013e338849500ae3a9c03583151dd2013c18e8efc809f1a6c0274085a4e2231a035c2870959015e03980fb016a0164094805680bb19c4090814d027a054c6fd8ea71dee02d402c805780ba3bf4285900700ae040a02ecdfb1d4e125402e8067862e3ba202ec69f050e1ae4419905880171b3c02e837f1dda395477c84330576021477b838106e2002c777805b06c2048409e8ea7016a019c77e831b072e3bca033c6a10a16040c387805790be1fa2019c04d218a489a003c02d05d20b8c01d82dd00ae) (ReplayFast.packedGroup 6 0x187c1118a430e7e1d640788a208ec74f143b189068ecb4dcc2144763917a4802391c98b14621c3c3918a3908960c943e181750e4a1ab45214723892216ec225860d0e7242c2390c8630b591c3e503870d8d4a262a356c6032376204448690788923262c50384910d591bd620b93328d5b1a9451c4599843e4cca248ca07092216622b5c44b0e721f0a248d12b077a285c2d984910c3e12545219141146112464c581e10b660054013895d075e1c3451881950bfa05f437a856b23561ab45108491092624fc2a58ee68e1b112c3484699a226262a2ccca07144e291c5e78457122e257440d8699133650342cc4699948e115c4ae861b0d311c1e0d3865e8b33166449f46fd87ea3552035c76100d51bd630084530ad51ab61d7807d10fd1a9615a88e08d434bec43246478c16191a34cc1a70d2f170432f4695844e2e02348c32507161f0a33fc725067919de3bb8d290ec9187e30f86090ec21ea48cb806a8c9f112c00a844f0046181c80a85470f6213fc27e86fd01dd192e0f085f721c6191606f91848bc7079c7e44083881e0894086808288ab11547c48f8305c239d22ecc3590ced15f62058d188acf066c2be40e78eb2180c97e91bb0ef200d405980e70fba4f5a078c1210c2a13442618601263e038407888071a66228a28cc519131501860cf80608a93020471a45198746030228ac5b7277a16b2285c1dd0a13428c8c544f78ece12ba27ac17d215513b6980872d1a8623c2257c62103de46f2256c5af257512563028646891f1c94154c5bd05511166487880688ab115417582e51f59115674382df1cfd11067398e7d05ce3a4221fc1fd0262101e0ed9242880b4bfc94343cf8c1a42c21e5c6070c750f260a880f486170c2c45843bf8c1218ea1c9c807263d0df67428e7305be39f21a4c1e10b6a114c070817d11f90c9e1d591c4863347e43969224862f064489e431588160c0e1128621021a41b499d933506b20a842f281ed0b1a167c004865d0d5a0b6c19c42a1844a0434836933b06b20ccc19d81ed22e103661ac8249048e04342058332800f31a4003806d01b22dca0b7c2271ab103661138d590a36089c091816f0b8216e42d1858d0076036499a8c4c81b3311c06c875f094a2c1206ccc5d18c62c1c30a80d882df429462690c721e231ac30b8c4718b631540f08bcf0ebe130c48984a513022c142ba8c5e8247089c836406d800e31a45b9806d024605bc8fe858d21f905be036812321b631340368123152600ec2d983a5054207bc3b386090c36104443982190b1a164c31e85ed160a31ac28a816f00150a8620a89748247048c1f481c3874a3132091c06d0076070c3d68d17160a067c09141c380da313430481c3151a0a848728a4f02aa2a5a0e1cc47189a078488690e510c61fdc98f81c30f5231aa0e1d197060501b61148223189a0e9403681c307c6311c0f0910d10c61fdc98f8303960a443443290eb117a218c3fb819f1a4e3ff492a935b0e4a05d48658c4e838708a46268223074a182452781c30543067c886886310ca1fdc6938d751521070e1f18a8c80db08a462687a900d901fe0cf845707f205a447a406d98d60e9487291b280c34a44723400b87f2067c88e8d410ff5001e63480070016345c118831480172f640038c69001604841198c4d07ee068430c81c30f5227044de8b7318d60e9403f81dd2002448c6b3806d21824034139881d11de15d439085cb0eba246462f80610f2d070e62681a10b82070c68d901516e6314462d90010aea317c2d392208387313462a81c316e5002e0038bd900160a84569822d14cd002e5ec819b036231a4626860900162dcc62f90010b720c0a0b4c32d10c9001e634800717b200ec23a87ad1a2e06845828123875643ec0b48f52800f31a40038bd91a2e31348898b72800f31a41f4803b189a001c5ec8c6b15262c140cd91230746048a003cc4d0f221ea44ba8201000d0c561f4823286270ebc2f8430d84ee3efa182c19b1b7d0c0e923881685a3491c45942cd882a07bc9c48158857b067c69091d71a390aee22891a0857307c41db9273031a435a15ac69911710ac6375924482a7054c2f942af81c217cc81381f6855306442bb42a1a226313214ec3a50e990a4e028904484d7066c40c41238ff6447208ac1a7043e4372036c1a1256a0e7201dc12318a200ec5b9873f054603d468b8705022a2a4c1358c5918ae1eac62492cf260e01b45e98c530bb6150462d80ff1d6e10343d1872d063a3dd41c1844284d703847368e690f5637d4636411585462a4c39f82a301ea345c08a826b0a1a0a4c62a860101c2130c699861718d2311c3a981e125be4bf2149c73f1a2e09ac0d3829301c239b462d8d530bba10c410b42938e7e315208acd17054100ee628873f0246045414e8b7305260a843048d5300750a860ee900b18d10a4e149829d96e61cfc14e80f515260a8403f82a901c23152154cc4d076e0e9472f42a18e7e0a7454980f518aa1e4407087b11cd90a768af8609056a2f6208acc5102460aa408a915f0bba0a845a6829d16e90a861548c4d17b2436c150411582463144154873f0b820abc30490c70c7a2dd44e489c717ba045403f42af98a2048c549873f05520abc07a82b117ba0ad686d83ec85631cfc3828b7301c239a415882ad17b50ac61568d50855f31645e982ada2ba)) (q (ReplayFast.packedGroup 6 0x226a1c6d0b1071a15ca1e3c3dd078d123e0be9202878f01ac4a583c7088b275c391806b13ae3fe445990eb129616bc25543c7929616bc22585bb12d6126c45988bd21d61dd2157c6b322f1009e013899a815b069c2cc4027804e028603589e6804f188401380a1015a283c157894d038a282c0f785af0c46112c4b9849b107e22cc1f788bd21d605642c68774815b188c01380a103de02b44c788e1117221ac1e38961075e108c1f784450b1a0562222c98f11c2258445990eb117a16bc2258774815b02840e280270c4202b42dd8707088a22bc9ba88e1131911167198e31131a257c95388e0878f188415740ad8142009c31080ad055f069c2de865e815b02840e280ad14321b4c4a741c58c1a13da056ca270a564e5c45784730b5e188c0f7841102b2065c1fc8d40814302b405084af0ea213dc3c089f92592282a056c0a1095e1d4427b802714921bd489440a1855e17bc01381ef0c46289c0e2861109a202b41e380a10fbe2632050c58d01421f7c51940a191c222c469481ef0c46111420883e102b20454050821c888b1cb470b43c7944e07bc01385ef038a188c30884d1015a27e4505875325910716157858d03de188c513844f0abe28740e289f313f210441f28159022a31342e189331a2a27c20e2c44f0abe287415785ef004e289c1e381c5215a25e20e2ca270a4e113c2af8a1d0b1a162c0f786230c4211341d283f9082243740ac81c5043e170c2a78fd2878f113c2af8a1d0ee216bc222891b146a288c4c784c30a4e379c45788b11166221c44088bd21d60e9490091d90e9a1ca44b085c3078e286c27184e121de039484c42af804e16bc3108a27055e123c51a8a231bce22cc875898f0cbe069c8ec8960891f0abc0138a270b5e1884247851312f2379c32f81a7254e2522289d0ad091f16bc31089f312e627e46f388b321d6197c0d391d9129902b633486590e7a188c3d98a0f123628d452486f5131e05240d38f75015a087c4a342af889e157c50e80270c42197c0d38a0712ba28c452181c7131505265078a351492263c0e38960814303ec0a440278eda12bc2f785af089618a445788b3110e22f487582af004e144c4b987752402123c4a440278eda12bc2f785af0c520abc45988bd014200540138023003a25cc4c6923312f90abe2cb876d095e17bc2d78629117221ac0508623144e1e343e986470a4e0aba323c7d513e627e4323894c8fab0e941f082cd1ac21f546e08ac30c8e24d23eac9b70c8e26d23e9c0a1082a07bc5138a0b12be069c6b0821d01f60f840a442af8eda12bc2f785af0c5222bc443862301421344308851311621e344408a27055e25346b089331bb241ea157c76d095e188c26886110bde16bc31488b3117a22c469487f70896480494c87250aee05d415783e1059a3584491478d8142188c0d882cc8eeb3ff481784aa8a271db4257860b082a07bc2c5858d0b76433c10e870b01f6144a2cbc76d095e17bc2d78629116643ac8ec876d095e17bc2d7862911721fbc45988bd014210540f78623144e165c4a68a0b034e358495d9301043a24cc0ba839f01f60f846c0852f189a162c06f81d500e604c22cbc76d095e17bc2d78629116622f4050859708fa257a2cbc76d095e02842f785af0c5222cc45e841503de289c0d38d61043a03ec1f09233029327144a181418a5e0492050c44f0abe2874510876d095e183420a85af144e379c45990eb0142487c0d3895d146247644c540a1944e16bc6f388af110e149c227855f143a188c07d89050a221c2c867858b0b3e442450b844b089a02840a48141096d02862a980a10475144e51385970a22144c2398a1089ff1dd43c684fe8f9f08c499245d78c36113c2af86090bad1efe0cf83a30c2a15642d591190ff638cc44d8e3108e627443df8a188f8f0e8c3ff90aa8f7f182427b47bda67e356a315c9650a1a25ca056c5a50a5e18ac45c886b116234a481888af110e15a46928777047e00f42e985cf0eae1d5433d846d015a4e6c287847702851eee0ba8ff68e4705f44b5469987de4a7a27fc44b089e152c30384fe85630fbc211406b80d6262a078c5f722b502862e1844b089a12d425b80a111b101ae07883e9144e03c403581e114861d6434c8a2105621eec52146998b5e112c6f3872311610ac64ae88f70562182c34c47bb8c8e46fc51842b189360ac445846ad8b5e2172035ca3901e219a432c898b00d6345c52184950d321cf48e889011c66391c3dd8a4680d7262c07883bd002a009c4ae86ad148615ac3d6806b14620654523817d22a6266c20583ff1dc91ab64c5844b27c228c419287c302ea1c94356406b8c12186c624806a8f7708bc98b478d81da1c02158c6030896113c3fb8d2903fa0ac43bc478b85c207fa391cd290fee17dc0f0875925fa06043bc84df1bbe10f46c1470f881e3462386c44b12a2253c4af89530a4a1cb42298fee8deb28d43968a488d3328c43968a428d07176c3d3464f8e5a19da248c347217103c6503870d092203c43418a388c3f087c0d386f48a33087c0d3912c81e312445038a270896113438787231316078407889370b7e187c28c891f075e349c8d5880b22f201cc918461f8c2a251c327875f179e43b449a4519877a187c93b894281e328e44c583a521ca291c34c899b01e225740cf851881e307841de80150046) (q (ReplayFast.packedGroup 6 0x1361c4938e80970bb41778e54808f182c6e9400387ce01341398003086610ac011801d05b6195432e837f008e01049fe404787ce000c215802308660b6c371833b023a1b74331865d0caa0a8400e86e5086e0134124804b008e3ba47d48fa305da0a32023c437005610cc1398f0104f209d479b867d1d163b8471782f1008e02ac4618fc7090a209c26f92ac80970054006842b086609cc31081a71a32158c04b85e509ba120c0e6835480070f9c001840b0541000e001804d013202bc025827307ce3f3c2188023003a0b6c32a865d0dba158c07a80bf1dd23c141448f08817f02fc776827d1de102fe01580af04e609e413a827702063f047428047015619f41788fbb090a12cc12c8d970e2d0266001804b009a0f9c82f843b085a0c449a0802305b60a841878663264e06bc1b785571e2e154c05f8099074e3d1c1cb8f3c817f3f7c13b8ef68007012c026827307ce417c833840b0542008c00e82db008a099432e86e3017e10ec18781af0436155c2c6859d0aa612dc35f904f00063e9c14182871fb502fe32e80be809701341f3804b0bba183c305840b2682008c00e821905b60c3c32a865d0cc60dbc9098045017f42d405f81ad20260a5c14a8e22835b02fc70f8f9f05323e9205fc0bf035a09fc1408e34835b02fc71482871f7d02fe13e8285050638b2057c0af017e4b2c13e82851f1502be0d680af05120a447d041ad9ef23ddc14b8f7a817f09d413d830c80970f9c025840b003b09249a08023028e007408c84be8097012c026827307ce417c00786e505b6102c32a865d0dba1b8c0d6850508be419c023821304360c3c36084dc80970f9c026827320be02fc12786e50caa1974371840b054203bc020804b035a084c10d830f27f9084e2058213067610ec1ca8f091c6e09e47cb4395872a09dc1478e24872b3df41418e1a835b18842f68593042d031636e83cc81334ddc5a040238492003c01180c5097d01361f3840b035a0c3c06293410232051c16d8655009a19741d9825d01324482026c3e7035a031416d86dd08164d0408c8147061e0e54026844304020e7c1f483b518662bf45b3904b11b5013632e86550d7e01321cac3e7035a153c2af40f385fe425a029c5291bb1013621b8c170ae601347988f05072a3cba026c2ed05de013477c804b1ccd013617782ed00a63ba472a804d008237ec0798ef480a7014c022804b1cc6395c0798de88ae73d5c78883951e9d157e60b810d023a2a1c61b93b10abd153e1f381ad018a0b6c331865d0caa102c9a08119028e047401386e5061e0ca41248621034e346404b85e509060d542c587a70a9e0fa43d74563834e025c361454f876a110a1aac1d30b4210dc3898742812f170c04b81d0835b102c9a083e720be188410c821b0bba17942f581ed2656158c2ce81ad2706195432e8521028e0cec1ac843b06aa06bc2a780f5009a010427e934b0aa9157e5b38c3715fa192c610454fa0be1674290854f0aa62a1c5b38c37185a4ec4732454f8a06155422fc45f0a090d2e0a28a72851b106c7898f051d76395c7748f1111861b2c33e88291042235c42086f90696134426f828d05163c2c787934f1bf914ae5fa85138e5a2fba27fd1090b3e433a237c71b0bcd111620b871b023a458c2f3879b08dd107638d81a7082e04742f3821d0b3647da1e3c2270a963532193c34121710c2e1db86e081431ee43d14027804e262c0509113140d02861ee80a0860f1c9439682a915850b463a985308423199432c84fe838b0c2c6f341498c1219041df85c1046504ce1d7906080d7162c887402780d6279c01381330292266c108898312aa0714514817d089e157c50e8a1f0b6e12ac3fe87f707ca10744dd42119336009c099814907ba255451d89ff0da60b3451f414987ba281c4cd81ef0bae084420d806b02660b440cb8148842301ac4cd813305a208442cf81ef0bae199432c84150eda4a1410c84af0c0e1bfc1f08329119a0f6c1b883a51e9d08462cf819703de175c1148211064e05243b692370c6612ba0a4c14912be1f7c4b0414988960ebc52183c7060e05221e3c3f91c620cb448a4327845207bc2eb844b129a282c4b983ab16da27e4183c325198a1f0a168c99b03de175c0998015089a19641688c49082a1db4884921f095e1814303862f0c6618c47ff83e10652497c46683db06e20c1c6c58073064e253450589f924b225ca193c3a51fc50c1e33486590e7a266c1138133144e0c1c386904f075e3f72168c99b03de175c09986210cbe168c2df85b905a20c1c87e8873129a282c4fc8a0f07de0c9a183c227045224cc4a68a0b13f227c492d897285a3266c310865f0b7216fc0f785d7026601ac51382d1044e18dc31a830712be28cc52487bf13190c1e099841b133607bc2eb8a27029210441e38307142a25dc0e3894e878f0fe47f543078a5a24fa168d0dd133504ce4cd8621034e0b4434b899b0142436c01382d1147e266c050850d13fe069c513844f0abe087c4c18937060e28ec50e8a1f0a52038420883e5243e26ec07d834502661fb443388f4860f009c4cd80a10a1a27fc16887df147d0b464cd80a1004e10541838a38804f266c013806b05a214344f342d180d6289c1e383dd129627442958445033e4da4495933b266a25ac2ee858d05a2438a222c06b07ba11144a544e3833e) (ReplayFast.packedGroup 6 0x9fe3ad827f10923522144c3f90b62108c14484a48583037c0fb406980d2109c144c5c51b6d099e17a9260847344242cf923883db1db4054416d81fe066c30c85b50a5a11cc085c267203902a60f78621082a48e42868ffe80df1b6c9fa40699c560e8c364405183c21d64298400984624eec2dc86050d8605c41ac82312776181403782010d8623ac2dc8009209a4bfc0ae8051086e0f9c362870506420b9c60b9193047238b471a82891c31014630285b90012413411892ff02ba4eec03786c505f2151436188eb0402157430d843707ce1c1422382e701960f74008800f0dca04349c8400984624eec361907f0716432c0c585b900d208c417c8545259e181436193bb0cbe194c32a871d0cb6195c858805100de09e42ae861b0e860024085833702ba0cec0658395049d01a611882f90a8a4b3c30286c32776197c32985b90cae42c4865806f015201a43a1903e80df181411892cf04f20be42a286c30b724eec2ae861b06be0ecc89381710d220e34865865f0316195c2b786f901160d7c160806f02da07b499d438d82e21cec2358dd682e341cc1c6406f82e201bc3a143d187a60f4406585ec8ccb170411181a703a11876303861c89e70c942799020888319947d9844105ca3e523e4c55d25fe451a1dcc22b077249b23e2ce4f1bd606dc74242958f8a3e5c7c782951c351f163e28e37051238ba3e2c28f25451efe5878b0a8e4718548f1401f803e004407b47198f7e3b4a2f0d02b26f115e62f085788cd349cc25f45df800219a41d38d891ac64b622bcc5df1f0d0c0e181810d21e50f6638c8722874f00041ec83a71e6d0f660008f24874f0b7c77d404b874e012c77d82eb1cd10e9e7768daf1cb508f6020809904790b9e1d382e685c718342bc42e185c60b841748ede85c7393c1718e5087af0f641eb479b880200fa34bc79b1f1d0b9e34b82e705e23642173ce7105ce39ea391c7231f1117862f08f8105c63e523dfc70d05c63b523dac01f002203ba3cdcfb105ca3a2a3c6d005100d1bd637a8e868ed34a2c0fe47239f8a0b9c7d6451f83ce147c93047198e323e6416f8fb68e330b8c9a342ed9f723f5c1768f908e2f0b9c76f45df8bbe3eaa386cedb1dae0bb476847079dba3b8c1718ed88df30ecc16346f59d2e0bb473a4285867e3e7417682eb1d4109ee1ff831884ef1c643a08db4829b09dc0a68f0884ef09ec7a682771df109ee13d82851de101ae03591048dcf06440e746e192ce248407089a28cf308ac04881ce847308e414782951f1508e67df828b1f2502de33c882e809b2f2c0268c2080bf1e241d58d2102ee347402c87c50f922134418911104720e6a026d03916ca444c6138603134a26a41fe805f186202dc4888afb0322084c3929261009a20541b1885b03b102de4d489a500be30c48898c270c060ff40f38759034205d410987250e4e1cac05b88ef0ff6201c480877924c2205440b885b10aa07641e1836306ca1b3c0268afb07563474690817b25fa0e74059805b09f71a7c8ed40b7a0ae21646f281d915f60d8c026c3b50b7a013202fc60307fa079c3ac81a10c3215642d4872d1ade474433b84fb02fe05e4480890b06ce415c42c8d651136225c9bd83c30daa02dc02f869d0ad219d48ed404d871e0f9c02646df8df2235c3fc46dd82fa40a488c46d787724e040e746cb8bee47a49ee812503b61b2a366c7570d9a1de2365c0fb23bd1b0e1188b808d831db41ed4697874e3e347d782e51d111a2e2fd8753075e2022344c0e1101e2214915931e8d0f424c20f467d874a45ea334d419282d191e32386691f060ba473a466985e20b9c73f46479d2e3e641728fb687430e84323466588820ba41788f808a1b164499840c7818e087215cc3b721ad070e2868c4d0822167c90f858b03de1114013876d1eca070c9ba88b910d610a415c9130838714340e1465f8f8642548654659a05634f2328c437086a3cea323c3ab074a2bda31ac0011cd23c941728efa85671a2c15986be8c5f1cec2b845e78ed21dac83e87ca8bcb14dc6ea45d79fb210f47a345a183c2180c9c591d08b3b091c12483348b33372c8e845978ec21ee22c3c71b25a116060f393ea8ae71eaca02456f8d121a1c8584563a442178a2afc5b107460fc49be455784464e8a2a7c08903a113760d38223042d136e30187510bb61fdc69481fb0dbe1dda26cd40b046512ce6a88bd28957026c1ab82c6891f14f4263922d238d120e208927488bf19f483286f8888f0b040578c1680e301c4014442d9096444218fc69b063d10ae2c2858687b34a542b782e11f650f5e94a8fc0874f0e9c17582ef05c23e121d3c3a71cee0b7c74043a785c60bb47374397872e3fc426d8ea0872f136426f8e9c8293052411b439587b20f5a1bec37d072a3e1c1708f80872b0bac1728faa86df1cb496643558eda330a186c22526e10a8629a936084e717ec13942978b4a123a046c5b70955014e2ff805280e3023403842918b564c4a121c5b904850a3636b90ba827f04fc81a42838b5632ba13ec5f727f500163b8800484f31ed401340cb81961b9a13ac5810ca1036e22380da84e716a48a641c9858207241614213a5d249820e6c53527d906b630081ad0ba2173c0de931e835b180407084e52482220c2e989090ef1040e98f81f70ba605d441140bf83ba47a204cc041250d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c237811d0b3e086a3e5c7850f7100962c5858d00491e963e590ce8b2f1e942cb87a68fab10547ff47d3a4721f2e20a859f243d1e3e20a81ef07b500963d085eb042d004e1258013004a09140ca838e8b9b173457947678e36009c83e4743a0023aa210ac5dd04291cc60268bcc8e3b0f844c846f981862a8a372d00114991b7e9da8ca08d93325c64292b719190dce08783728797152c1e545cd81862f9a2cac3a327cd154e4808778898b155c2ee84dc88bf18542db92550a5a11cc3fd888726be138a22ed2f90fee1c82098c3af077a067c098435f8c0616dc92a84730ff61ff427187f70b9a47a2098c3f9015305a4211402b82c63334054813106be301c86c8c9d00560a6c684402b82c63334054813106be301c86c8c9d03c2088c0d385c1146228b430f8417083a431c561866f024a33e4683802b0c2a180c3ac85ad07e221844318d7f11461fdc694837f098a130c8f4877908be3bca1afc16322263332098c163199a02a4681835f0bee238426888af116222e444388810fde1b24603845d1a1212c464e8115233a2b0c07d811d0a6a03840988cf90aa6408c0398905242e114466f84710b29117605481631a060d7c3648c07034e333447088b910d622c43fb84d10bee187c561853501c21b2c97c8c5f193a0f943dc845c8d9333348688d0289ef026c11685c1076e499a1b6c4150f790bd69eb87f3282902a627b84b9167e0db417a80a91a12115c64e83f9033e1dc409183e502d22b0c9ee8006815313dc25c8b3f146228b41b682f50ec21ea43648c9d082a1c4c39b80a88d93067c1d7877101f30fc42d6886110ca214445e90eb073a0e647fe8d2101f2157e1b386730d9113de25c8b3f00de301a26cc4d9260d02a60f7876708223d9430484f70f5202a41aa86fb0f1d01be0ee83a3033e3fec1fb806e85eb12e41b68b3f1a06157c17a46c98e6249c447246c3823a406233ec5dd02b1184611391090b1a43c21b6cb3f0972341c8898c070c22444c6038a2b145e13ec64e81ef0da634240918445158633e41b68ced0a5206b41f08d5e86db28ac51784fb193a444c603812315861b4c68483af0d86337c2df854706da43ac4328dc107c2317a1b6ca31145a0ebc2db8d1d00e60f8462f8dc1068a219433e88bd0d660db490046c3a226301c5158a2f09f632740f786d31a12111467c8615033e180c1d785b7223a11cc3fd87fd09c61fdc1f085cd23d2317a27dc19f0c060ebc0f08759221a0fc428a885310c2218c432817b02ee0d9c42888590fee34a445e90eb073a0f0c97e91d10ef2348468e805b01661cac36784fa8c23341c3698d0902c61ee4681835f0abe134464e845d8c2207b21b6c72506da117233cc4130a8a1c6c6a3859b250912e60b18ccc88bb12f425c859b08ba41f46da4653840608cc0024623853246022bec18d0cf10ee60ba83b88ae71e3497e456391ba376a290c5db0a1b103483742a387ce0a8a168c1dd05a1109e6af8d06872740141c943d382ea403a1e3cd290fee4a620b1c3dd02c60fa468341f383c225a20b1cbb703e633b41e3816319390f1e0f08c9c82c71d642988162871b102c0d741f387ba32740f983c70c0e0f4c9ce85c1045e2b0c31e8a2d1462342429e8cf911da301c0d3838d0afa0ed402143d3878e2edc59f81f31a123724603842708621eb4683860307ce317c1ca83d2884f0f1c2138bb7167e07cc6848dc9180e1cfc66f86070c7e4c842c68ac300fa383c1f38c5f047a129606f8e6c884f0f1c11484272536301a213c1f31a110f4e5618459064107ce1e3860718921eac2b981f3202a181c31f86412642168c29e8ac3167e301c66f8cf90336158a0f9cc4907d208c45618bb7180e341c30183e718be02fc0f98806878f13441af8d02872b04341e3438d88164a4a09bc1f70fd604da1afc059176d0d6e9ba833ba04e0c82092d34124e6086a02cc059024a1a94666433781be0d148ca420b87860f0436786df282904960928059041617dc1f393991586238445887f70642317a105c05911c222bc0f9d0570415049602c812503e6157c66641f3824a07cc02c412580b22cfc0928ac30bee126c45887f70642058e1f38c5e824b33b402c8b3f093622c43fb88af20ae049420681e10bee058c105d261180d049659f849b116643ac45e88b10fee16c40f085f7041604940b18ac30642416c6318d21010a3474359835b1869058e1ac8225021a03641f381fd019e0c0c0b181050a7e009a190c1e123d1082e205812483e71a9458f41258bee18a445790571c6649849a1405980b22eda083d31516ad016602c8c9c81d3069c12b8f6e819b03a426581f3020e033202cc05907ba082c3118c0721b60454208933f158603ec08e8337199a0f8c09283e118d20c840e18d80866f14bc67c432198d21f7c63142c5868a4e32105c3dd21a233320f2c521004d0616263871b24a636d202cc2f5167e0c8464e85b10c4601640c28bb9171e4eb44578e331c620b345dd418580b2188c0c281e5059a34220f2c49b115e38cc7188ccc83c70b141bf82c2830b01643118ccf05120b346854059833e16c419b897b12fe2ee45c78b57275a0e8c1fb820b115e462c0df90e920ae00bc0f181e5216e061402c91a8866f301c24d88af20ae4004666432187ba3272034c3f9074616c403442f587c63272144c3a30511) (ReplayFast.packedGroup 6 0x18142dc861b0aba069c3328dcd062e12a41db80a700363a94031879d097d0086005808f00420014578825117c9008604781210016080417c86050b72106c3d886e908de1544242921d0fae196c01082450492199c37f93f10c6a00ec18483510cc2196c35f8245048e048420d8959075e0eec0a686e11cbd1ba62dc80470fae256412889e2811f002c100841b0dd2125486c808f0f611ba600580050402106c3d8836b15e20ebc20d800b04021ec41b586050b724dbc4328dc107c23b2a1b5c6050c3615741b586a68d7b4d4c1c5845a8d4718142dc936f102e40022b7c3f9074a35e440c452981c214a2273c6f309cd13266cc8b4887ab249c128891c8017002c11184c907aa002c11191130fbe30421eac00b04460f54264d113181d0f560058223045a12548898a7f011e06b60d68be4811f18148ac87250322444c4cb811b0b66023c5fc411b874a480447d886b1b820f845ec40cb8c061ac48e88be8811f4d4c20986051c7a064419291590e661cec0f8876d0b72040c3b384a9011e046c85980ca820720ec2cf838303a9002e005810307aa2d145a387c116250f560058103075e0f5468990e5194d0f5612883d4893b15bc35443d58da632a2081c00b02062d141e8c1ad1625040e005810306bf329c128c605042316e4108410380160d7c30285b90c0609449b788651016241c2d68c8b01c2040a128c5b7075e002c20d835f024208cc30285b9095e067c9b7825110ca16b421189e713c6320c1f785e700fa447431c833d10024d543929043192a1f0c239852d25190d7e24e800b07aa002c1e8835f23aa26644ca84fa893b2974113911315e10f561138aa1159224f449c84fa87a3303c8ea8ca682e34dbc0b8435fa2262f92108c3d1282106b6351872082e3241c4059308801705c4108800b168a04c4689400b8016106c3d883d52042148c3698cf5035a0f846fa400b88361ec42dc90151a360d7c5a28cfd1a2633941d785b708e6002a1afc41b0f620d7c1eac7df168d0d7e2dc8d1b202a1b4c67f8ce70c2a0d7c1f08c6a87a34dbc4324171842205c4564821102e229743698aca82e3106c3d890210c0a16e430d855d044e0f2ca05854502b605440b883e10e0a0f5400383d105cd0f5630285b902e20f84382841b0f6212740ee83d519ea31ac6fa84e6893b2ff45ec8d51050a3f32108c41b042208cc1b588528423089c1d2849d044e084488982d995e2444c1d286050b7216dc9b78865101610a421183ef0c061db42dc8679004e032c0ed85e9106207f4392873b0e664b7416c82ef0e3908461d28211093b09dc3848af284ef18142dc936f102e400460742118422444c57885b9074a18149b7886508520cfc12885b72226180c2578277019a1af44cb8bf902122f2c26490cb269209b424e44c98e4a1ccc26442d984ee1db483e866d05b21ba496e44c984ee1db483e866d09921bac96e486f840217b630285b90aba186c3b080bb0e6a0fac381925f0db2083c3d143db882e179a065c6050aba186c2f680cb09960f6a42fc7a920421ce405d84f10f85214e0f786050aba186c3b684450bda032c3c784cb86f20dec86544af8e764eba1b5c41103de18143b684af1eca10440f786050b72157430d876d0bda011c26591fb24ea062c1b54313862627da426c61f0f611a9e0f786a686d70dac8f0484b821a0ccc957484987022122023c193008d21261c190ca906f0d4c0b045298b4214a441b43d58c0607741fd8e450ea61c94865817507a920a61fd85f0904705d44fb44e78c06039427389688a9f180c3fb8d292432208a1bac7390f8627dc0c986090f5202ec26c92a08313087c0d38e43031216f40c89159089e0dd48f0444f834e087c721854e889b174c8494113822620a493941e5889a113c0f24713882e355a2f3c5e70e251f6e3f2859f0fb52106086841706ae08642ee92ae8a1318042844481890242cc30e483f845a48520a9cac302a601620c7c18f008d20ee3b38db4906f1c949e847c18d461f02419c30101e915de0f784110aed17ce0708ff50be515de7b2927484ff11842bb4069893622cc87588af1c6621442d883f90746067c0349407073a38ac88f8399037e05dc13f48318bba076c6d6431382ea0fe4189429f843e0a7a199c24704920cca414d14b008d1fa62fe87e88f771144414412f8f7604ba40cc121000e0d1440c482f876e026c933482d8c2a4a02414c4c109f9209e39288be902705f432c47c1922638c2212c3f9232a204c21246598cb207da23dc7c120ba068c23d889e8283298459e8141160d2086090817d09ea427c16046f98df2297a247c607091d01b619b806c903714f48f8458f8b1e406240cc3f900da109419b881390c2174c87c480f87f213d41d18dc28fcf0fe43f342c1858201b2404c11d23391ffe39189128ff332ac0618b488fe7030c5a347eb848e091415f47e9906e34f22b6d3110ad904ce67b8b49026633a227ac5ab09e904ce0cf81328fcf05f42d585948fcb07bc20881588b4f0ddc17344dd8b4e47ca09ac2230b82105c26e85dd0c7a148c94980fb083a009c3eb866f031a0e7c332842900e604d4433473784464572185c58b0b3e0c2a37dc7370df645b23f1c58b05711f8610f926c8573063415c47dd8a7a471a3edc3e31b011f662fe9119118a0a423ebc41708de4d04013866888df)) (q (ReplayFast.packedGroup 6 0x3502031c3a500160304092813321b2106c3c881350bfa124c03180c1024a04cc20d879108662b22031d0e5191a23d40318780826b0a6c64f4133824a0304005802b02662bcc4ce89a101b705f41d785fd23d6115c2d483f9101e47640cf82a30ff61f446a087d9122a214447d8e2b0f2e0e743a6875d0d360a0406d4133824a04cc091800b005603043f382270a36002c01580c10f22106c59d8b1503c21d7c5e789130e464f3c59a4133874a002c0158125018204cc3c887e7099104ce005802b01821f9c09280c114be0f842b741258fbe0302074c5a90e5a15b206dc4870295030688980c101d2106c0998c0f0c3e10ca060d113024a03a418985cd01b604d409280e90626146c1138417021a0e5410c821b1a9a17ac0cb859f0a9a1e9c3858b4502fa0ebc06086c881b7049407480db0df20c4a09ac12501d21fe41894125a22603a409290d9181d0496889812501d20c4c2ac8133024619e457983a5180a067c27a86150fb21fec3e88451017e23ec23884731b4e2fec35985bf0a9a12d2099c0e901b62b22092c41b0f6203a406d8313159a304c113940f264204ca074d1130626036c0cc81350e5a17f42d480e9273a187c1d281ad240209cc47887f71a521ddc2e985fd17fa137c0fe40e994fe1cb42d484170e6e107494981190ec61704111910b0bba18f42f4802726824a4c0d38927024a0e940d680e9031a025c13986eb0cca15442288d870a0904d60cc8313038e036c0058a5d15e2105c1138123021a0e546a6854d0269066618980db0332106c0ce8375086649dc5f44433853e1ec42ee940886eb06740918c10833b2a0c86c83a509da2a920ccc313038e036c53084330246116a09ac3a504e613b43df411b874a412206dd1130626066408d819d181e036c1a38417026a10741119293004e4d0408c8c3b148203a209ac375194d036e06d8a410269036e06d837581862d1206dcb1513d2036a0cecc0f033a0d141f08006833b1cdc1d2842910ca43ac8ec8b4482370664189811b06ea067493b8be482370c4c0cc8375033a1cb42d4811a833b088c0d387370b8206741a383a509da278c61082b90fad067639685a903390dd61ba81c724ee2c4a1bac5a90e5a071c0ce834507c22c120cec3a50ec9066620d8199033a304c1ba80e119ea124e30387b10aad0dd618985fd21b21174655419d83320c4c20d872d0f6230442e081a7044646947ba41998626344c1ba845a81b70ebc0be85fd0b5245ac2148199033a218c43291eb0fee40c487591790e5e07dc14881b90926036a22dc1c724ee2c5a219caf5038e304a1bac5a90e5a071c1d2920111f621ac6e083e1160d085610a85568627002c01541259256249c09242c1959629fc3d4855685631ea460842af86c20b9a005c00b0aea15f4157831300150abe2be800b13ee05d420d82c1055e0dd425f42af858215f41d7800b13ee064c0ba856b09c6291467a860107c632a485487f710c60abc565822705620412157c57d001627dc0ba82c109c633d430083e3195242a4406888303c20ebc43f8073101618142dc87392162114403e91a1086633fc2a082af1bdd0b062be83af0016217c2e58ca905821a5436d8c108583002c42f873908b6339c2be83af13ee05d43b88acb00fa06e43fe87f707d60b022e5c3e3001515f61d2841b001627dc0ba857d15e20dd44148b4686eb217c1ba457d8016138c5a383e30a130a6c58944e38f52217c437416987f223d40cf8168897f16dc1d78c1119ea0774284444d87ca15ba219cce721ca320a1eaca6121ca29421e8c423208e4c3a1d0c21f105d0dae33893cc86bf10cc328432d88360e8209dc13b250d0bee3b6878e82730ed42be406b8f5201aa04cc1390131031617d80c4852317f414842bd82c62e3a0c7c5bd031d0a8e0cf832c84ef16dc15e41b58b6606d2121c5b70ee906b62fd93da829b087c50940bf8b6e138a03bc5252275008630180be803708c4151400b8016106c00d802108ea303c03b801b029a008203bc01b00ee106c005802108ea06b4579825117cd008600d802100163aca00dc00b0402106c121884d0016090c24a841b0402006c3d84243874a090c13b807706bd09de5a282438016090c03b83d105f2151401386050b724dbc432842908460cfc1f7884a848701dc010800b0402106c3d882f90c0a16e41ea846f0fae011c053d21d0aa101de1d2841b00ee029c121827705b3503460742778042002c3028a8122b2064484383f7200206843928817117a21549008749073a16cc1408ab71aba2a22121c077014e002c20d824308ea09dc579424380422a043518a5e829b20fc00593bb0042180c16c80050c0a16e46018bf90c2a11cc2d98d7d22b2064476286c70e4a090c0e891870cee065c47c85cb113901de005836b27760084053814d05b2106c10087b10c0a16e403b915903221cec399824302050dae0058021014e0daa16cc005273a29fa0a6c41b0016080417c8021000a029c3d8814d05b2002c010836b800a29fa0a6c0050a9629fa053c00b083608041b587b08043029c01084950836002c10087b10242006a010c44d029a00841af444d8836002c10087b106d6029e88980a6829b00845a240a78042303a047d15907060c5a031c0e108990086090800b0402106c002808f004212543d881ad00370644192820105f2) (ReplayFast.packedGroup 6 0x47409785c319b9044e031819d0226187c0058ac48227018c05c819d022615d401585fd02660d1406f800b074a32840f083f10d0d04ce1f1811385ba044c20d800b07da046620e8027034e07c43b68d810fc615da089c2dd08360e941f6841d004e105c30f82dd034e1884005841b03de07c43b68d811eca15dc2c887b906c2179c9a282650d820dc40c44071853e07ac086821f034e390c1d0888b0b1201c205cc0630172044c08c86a507d6311a08cc1130232105c20e861f11c222cc45e88b11a5222043fb88af110e17dc2d781a7074a1a94900874d0e4a19cc0998a9d12522494551872d060e1c9c56184510b7a064441890bf043a2a6c07d852721921444376831e8267107420b813311c222cc45e85af074a1d3435986a511721fbc43588b10fee10a4248833f02824c0465341418bee069c6488c4300b2307429780e104b60edc978843e8267238445988bd0b5e480439286a50bee069c2de8191055242fc22884910be6321c60d88b721c201cc1558c7e8233044c3528ca88227044c1f1876d1012009c08a88e1116622f42d781a70016106c6c0858b03e20f842bb8c690572070c60b83ad230e460c9808307151e1184561411387c6045408c811307c22a5a08cc3e1138d044e08988e1116622f41d2802b2602344a089c1ef034e202401381f10906467408c80fb0b7a044c15c8cf501c207341a38c3c8173068c10580630c3e002c56280b907d604ca05cc0b90b5a09d205cc063082e107430f886110c6219442c87f71a5222f40a583a501720edc005841b07e21ee47ec40b9801602e44718d0c8173078498f8063001602e40a08d0481730fc40f0931f0171050661c814119e1052e43291b1117a002c0d38c9319460e949808c9b0322052c60f88b721c201cc64085b30a5a11cc3a584990e4a1144154414b90ce1fb443288bd10c61fdc0058347230632049a98c890296101c98f427580163282139c7250299082e03181a30016329451f8a3d18ce069c1058ac7043e390c14f810d06a607ac044815d019e03b467a860108b9082e0058c6707d6002c0f085ad10c61fdc98f8d2910c221641f883a5017234420d1c3e1026506760058d0e825f037c09781f683130b741be857909de03d208dc00b13b6062408d8c9a833303d4305923e830f16a4210886310ca40c445e874d0d6630dc2d49183146e33842e19107013a05d40c68187233211fc931411b8b52002c651872d023505be3528aa482ab182c015414d8c1645620a5ca9f192645cc64441418b7a06449a990bf19c61c9491441338016319205cc1e10c061d6427680b880c7018c20d800b026608d423a8af0826704cc856814a826704cc005841b0fb62d1a031c063215a002c0a68b0314b6037c1a283a521be171421240638282018c47088af1172415c43586e5029a0e948008dc115d1018e0a6800b1606296c0318aee828305340a585f711c222c43fb8141160a29741908b1282831884005841b047605346ad80fb023a0504166876d047213fc3c2831d0652177c5824141828205361f081338266052e0058b408267238445c886b0b5a2c4a092c19301b7182c7aa40b9a3764bf48e88779006a1cac105406d8bfa18046764063868a421a005d113026602e403186090016036c2e0812500562f940f0875f179e244c036939d045a2ff431e8723265d01b609980b9024a2f941fa800b005617f40318a7f07d601b206dc00b005604cc05c8af1026602e44ca899901b502e60a580b9273a018c13c851b0c124fbc0aa800b0056088c2e0863d029a05bc6418cdb19b207843af87ff179d05361cf83ad24ce053404d89aa82df052c05c939d00c609e428d860927de0554005802b0b52088c2e0863d0a4602b427b829f07de076c0f5816f0ebe2f3c8d1891327861adc3918c2e82df278c64a8c8b1842463422740b982aa002c031814b005617f42d485590446069c2e086170c120e940b78aa103c21d7c5e783f52346244c48a89190fee216c45088bd10d60f041e186d501721d2c21083670e5e066455a8d530e7e2afc3918ab8833324e449e86b70d6a2a1c82e83b71072074c16781750f1505be031877107d615ba0aad0d90297052c0aa8457001600ac4f089e501b50556284814b8246052c00587e70055052e3c8814b02aa0e941ea406d80c61dc4003806d1b624f720aac00b0056256c4ab80c0829729740318771089904ce03186090266052ca0482b1273a018c116815519ea002c015822d02aa09e430485c10c7a1514291915f148a339c67f83a1213611cc61e86650d6e22420a5c16f0296002c01580c315e105be0a5806307c62f920a5c0630266052c0b7800b0fe600aa0a5c133044e018c6ac8ca9024604ca09ac17d0fd104ce0318609024a04cc09a82c10296018c09981250f5204d48cb8be4826b002c01581350332030c52e4199826a002c01580630ec21ea45288a79124e24ac0be84f50ffa1fdc1f581f71a6e1bec1ed4135826a052e0f0800b005617f4031877107e20fac0364135801600ac58980630ee20fac41041339596002c031802b0bfa04943b88ca903c204cc1f8806c82670fac031412587c6018e889812500c6303a060c3a521ca0fe42fe85a911ea1e042f8886110c621942e9875d0eb605fc0bc88511c661fdc45e879703fa1d2c3a6869b01a21cbc8ed82750346))) (q (q (ReplayFast.packedGroup 6 0x1d7c72381e1122602060be85fd0fee45fc04042b18e321c3416f871685574f7c5f642a38bfa40cc44c88931022241c0ff85d325d50a7e6b78c4a853305d4003860301d231aa14bc7b5092d0a1e2ac82910f761752140c72d163d09de2d0872d00164a6c5f742758b8207aa132cc750e5a31ea105c60322e907e619285b90c0a500a0f5c1a71205078e0058a7b01c22fb20efc3ab1d2907361108c0a838f223c44c8e33102207e43ca41c3810e4bda0d5cb450de62cca0d1d16906dd06763048d1b0f0a1f720c4d13f0041061e66a86f3197905de6588453197905be00580df01ca2aa20a5c6f31d41050637984e8825f1abc904411b833607749858910823312046634113a81a2aba07cc00b155d032e0058b22818f35bc65440c3959a35bc55240b9a00a4c32040c5fd0ab240c4450829109824a3a03dc07b150a0204553407b80fa01ec61240959c8e4dbc48a407f80162fca03ac00b19ad01a66b680ca80c7102c98d811d26b1016e30188be8017444c005807f00c60ebc71f88e1115e415c03483e30e85002e03f841b00b602541f68063075e238445988bd116201d4034800b083636042c5930f0e4a303ca0383c7028205d485f8bfc812b01fc03183af11c222e44358429116643ac45e88af10a201d4034805b0b6e002c20d8c69038e067c35294070f12369c68e802b17a205d439286231b02162c85f824317a6025422885f3022501fe0058069181501d603f8063075e38fc03a806907c6371a03fc00b00c601a403f8c0c80eb002c03181b1083601a411a805b075e1ecc7a9838307020fb41b8837f1eea3b3c1de8f451e0205ec8888681100a207c12c9009064e302a034c11900d2030c47088b321d622f4457888700ea184c06380630362002c20d86a5280e369c8ec8d1d02ea00ac83580b90e161c6c9da8c83192a12342e4827680d3030c06380630d4a01a465440c38232031c3b88063075e067c13a80c301f10466063805b09f1031e1f1841b00c606c400587e50b3e065c2c683af1b02031c47092ef116222cc015811905124dbc689860b078e33d208cc05b00c60a24635411384d20d341cd842d1085031e20d800b00c606c43f2859f1b020ef4054800b07f2343a04ac0730d660cfc14c81e3182d01be31080c680b701bc352809500b502ce0d581eb02b1016e02d806e812b1dc403780630b6e0ebc0cf80c30b5a0fc41e8886110ca214445e90eb07320e7414e855f1a39016e03185b7075e06c4005841b033e14542d683f102ee05ec430886507a2214445e90eb073a4d8c14e8d1d04d20a1c02d86b300e6025412d82c30f720c04179835d0476364c6ca8f011cda3cac05f90090166112490d409580c6002c4d484fb187101d603187250e720a5c015406f87d601d416e80630b6e0ebc0d8800b0836067c037811311c2501c3c488af116622e40bd8851117a43ac151886b053a34741f786b300e60f8404a823508520cfc311873104b60b0c134839b2222201440f82530f723c0204ac06303620ebc0cf92ef00561e2439288e11166002c20d87b9012a1e842c5859f0cfa4dba04ac0630362002c20d85db0bd602540ac411380160f8465040b9882e02e40ac858d0b3e1a0c2b840b98bba17ac70885708153067c1d780a8812b018c1d7858d032e0f4c2b8407587d60b7403185b7075e067c04a88e1280e1e2403488af116622e40bb817b10a222f4875886b26c6369c68e86b300e60f844f68429067e188c611825b058609a41cd9111109e201403a9082812b018c00583e119461b4c652407591c222c43fb85f700c604ac03a81df03f9018e05c86a5017223844579057200202545f283e3017243441d2841b0016044c6c0841b0016018c04a811902360f841db80b911c222e443588b3117a16bc214874d0d6604bc1a2814115020c2c1c384aa8283238445988bd116234a43fb929926020162097cc6926022f5208dc59f076e064418b830b046d044e1d28063012a044c1f080b911c222cc45e88b11a521fdc2d783f90236304c5ee9299260230043058c088233046409741338e4a1cb48ac802a825f0f8405c809517960c9c5ec411ba4020fe43928c1322b24c046044119a1a202e2089d11b017103de3b383388183193419040b9801602541d287091815025604a90ad012a018c1d280b905ba0304089810d043e069c72183b701360e841ab888b0fd605742c4807101ee0dcc013411381820a7c2ee80ad07de045405c800b022615d408c8bcf123221ac2108341186d046605683ef022a087c0d38e430016307c64d83410bfa061a089d0e50016277c60f8341023503061d283f90172002c6fc85d30b8a0cdc56240b981720e9400590e5022a328205cc3a50346002c1fc90e51bf22a7c4ec89dd0ea6030465185751935025603180b902260254097861f02320f8c3528aa0823304cc097861f0016106c08c88e1116622f445885af0d4a48045518725078e1cb454d814d158504ce30f88e1117221ac16e83a50d2610a2097c8e1117221ac162409591c222c43fb83270bee04bc0998095043e0a7c8b384cc812b0edc47088b910d622cc45e85af034e251c4a2816f074a07bc20881f10e9a10a493a86b3067e025496b4133951602b4352901e825f238445c87ef10d622c43fb85f7034e1b2c1a291e927ba14bc29b842903b60fbc1cf821d01f6) (ReplayFast.packedGroup 6 0x1cb41bf8b23076e30a479c8e0d05163bfa024c00301fa2e4c00180fd009200345578e0500fa32c439f8cbd01c220cc72f404980061dc43d880fd0c3601248f7802b0b722abc0348f2f1c0a31e4095876d07c2066472f4127858e0afc25386ab20a901a617c8f2f1c0a04ac09385a11cbe3abc392813f0f85012607e800d9646073c373817523da00aa001c43107d20f741f3843d087610dc3d5829700d22f041f383e907ba01a413c8d130012058c2fe83e7000e0fa414f81b102fa122c8f587250026303c00483e707ba0fa408281670e0a012400680030e0d0a7e1f383dd07d22d146538007273a073c382838707fe0bb2034c00902c6115c5e1800902c6115c39682790bbe2d1c0be848b27c201a4151829f13d604140728167191d0a5e3d58437087a0fa421883271a2610c421e843b086e1eac19383e917820f9c00383dd07d2173414b85b90c0a0be418f8405128625045518dc9150217a402392ff014e0f5a14bc3e707d2058c0be8ac90362037c72f82971d8517361ee83e9168a329c2e0847f03ae348c607432787ce0f741f485cd0bd62f0c1ee85d517050c7e382832707160c7a2f5c5eb23de058c2dc8605080a2b2a2f5d14f02c616e430282f9080a24fc49d8a931542372453f85e9008e4bfc9b28705014e11022f4d3410cd110169448e050256049c72f84051d5d17362e68b470bbf073c0ba819123da058a2e6c3dd0b9a2c4c2eac3ff0bad018e3858062866f2c4c52e8337160917360e78175032212640b1448b83360774245411b88021e6c08d85cb904600aa0b3c54b02cd13d6066835709ea432c1c183891bad172690480fb106d15f60cf856b82fa4e1488c4287850e456a293c17d19d903f6293856b01fa106c0058b5b281a15b6571855f875e16dc00583f70ad9149e2b5822701fa1dc420d87b10abe18441f680ed0a4d157e005847f15c60ebc2b5822701fa1dc420d87b10c362e9c2bc8bb70aba18143538b830abe378c93e455f930e157c0c987d68af31dc400584ed035a2e0c1f080228ad715e407e877108361ec42b5857d07c21716005841b01f22d6c5b9834523ea218482b90b701f603fc0c28bae8afb15ac0058b5b0adf4f045c1456b81fa11fc005841b01f22b8c2db83af0ad6002c23f8ae3075e16dc2b7457981fa002c5d3857315c611fc5ad83a507ee068485e90e727d22e0a2b9c41b01f2002c2db83af0ae615ae1f08b73068a1f1c2b587648ae70ebc2db800b0adf2e0c1f8856d8b2a0f442b5c1750abf1c9439690cb176d149e0868d2e8a2b002c5e140fd89f203f428a87a90b82088c933839f21b6141228ac00b16b603f420d940d09f20f8c20d800b0f520eb41f5800709d21bdc5c344e98016106c5c184e901f104c60918a7281fb113427c87a9026101e607e80788263002c5e181310a111446226800b17362f0c5db8baf1706185c2ac8473246a2f3a284c3af0a0b002c5e190e5170513fe0058a7521ca29a227dc00b08362d6c1d686db078113e60058bc089ef0254638412d8c0a16e41d5936f101607dc0ba90cb0e4a0e0c19e8e8f025a3a12243c6050b72121a23fc22308fd121e04a8c7a850f202c4088893050d050e403880b1022226c45e8893121a1d1c2b4845d0d9a1a7433a84870eaa050a27ac38707024acc8a544f189e21d4c396849902fa389c5a844f1972a472c5fa44efa36a2baa241cb270806120a25fc1a30d610b0623a82c117d62fbc5f68753097d13a61a2908489c7002c56f83f91aa9137e0058adf0dfa2b52264c00b159e1a2c5ab44c18346378225fc1a308b912d66949282895717fc67644998b521cb42fd856c892f002c1f683bd09220c143ef80a916bd124e1d7872d07ee0f42182c3af00162f141828b5c8923002c57287df15cd12360be82a289072c9c5928d55163d12065e48803183111fe2e086650702499a230c72d031111762fd92ea88b7002c53a8a7314961a2c56144578bf61cb42d49154889f0eac5904017802e4b9207cc0f914e111360058ae28893002c65e443f8bba49ea219ccd100162ef2216cb8917160af444a8b8c884f0ffc2018be4884b47ec10e425584aa2d6a210c81b0b12346a10ac223042910465388b9b00fa2b8a203ca7514d2101c53541af844e043420b81ae880f115c52543f38bba176c20b92490f4108560d3821487ab2ddc56b8dc9172d0f4e1ce900281530fdc05443c1970e2de425085d31b3d0eb61f98b7708022e5a1d0ca6b01fe2e321cec72d05790ac6392927c81e733d40798be107ea2fb2138c39d19ed09760c38c4c81e70fec2008c7080472dcc5d386f317810076379842708a600ea006c2dd01e60ac2001c01d0046000c006825d0cba09c21cecc8d08022ffa1becc8d166a37245ff41958de633d2024c00907ba0b741c3804902724a4c00e920b05cd01269a082dd032a0124181437581be039455d437384f62f921aec0df01ca4e1c53e840106310d361c48387211d029e01186e3003a018c05343398b820ce46988026863f0c7c3e143398b8219bc6988d3a866f037c2b94327864a0c7e27882f88627195c331870081e74d041f483dd0046198c07943078ea6193a011c02305b50bce0058c7903c20bca180c00b0c02180c65f42d18016333c67682d117dd0bce0058c79058b391c48987f726f232f2160c47517e90ae630b800b18f2)) (q (ReplayFast.packedGroup 6 0xc0a07ec5c10c0a064431781f8808f02ac30d855d0b7212bc02380a500ca1aa46ee8389070e432a063caa31b922a02030cbed1b9231c202bc7590ab217ec22e80570dd6374448040578eb215642fd872d08ba384c963890a8093079c2b340378c2e018200dc0571e71000e07e80c700360124001803702e1006e0638049000610c421e87ab0f5a006c1d58ae2803700240b1839f0b82499c9ce801b039e021c0ba83e707ba008c09f812d16b904fe0118705025a2e145ce8fe9178904b624c832b0eb22e1a063c28b018e0124001839f01fa04b4113813f164504b6063804901fa069409641678eb2180c01582810ab216a49e592ea825b04b40b341a5845a2c8a053c0a703f9059e23a8aea8027196c335873d0025031e14580490012058c2fe85590f560f7413c87ad087610f42188003073e031c28d813f16722d145a3895916261cb47de8e17020a07844808167105a2cca063c7ab07ba012400481630f5a10f4001839f034a031c0c2c7ad0f560612063c3e70bfa0f7400d81cf02ea0a640638c0f194e33cc6898ce507fa03940e38d3c818f17f407480c6834b00240b187ab0f5a4e740c2c129168905c61d58ad6814f07dc2fe85ca8093029c024847f000603f4034c3ab1645012607e80a717260a2c0538003073e03f40248637046606140348ab114f62aac3d483e307d607742fe8ab3153231340b8900502ea4202034c185014e012411980fd00d22fd43d483e307d615d45fb8bdf189a00ac3af81e101be17f40fe88071c6634b43ca4069830a029c02482330c6618dc31c80fd03ba01a466a8c790f520fac2ba8cd7189a00ac80281a480d30f8c1f08a090f62313406f81a900d200aa0d4c1a103ba18642ac85fd0b5207f4403905711360814954847101f6351466441a581be17f48a14185814e012431980fd0ee21ec4557823302661dc45f981dd042631e41f08c4d00420684403881120ae243410292a9047e03ec6638185030d0326930821320ae1cb4986802a8093029c001839f01fa01243c2877f0f0e1ea41f183eb1646313430d85c1034a073c0eb818d070e164c0d4841918fa414c06486468093000c1cf80fd0f620a5c5fa8ab1164a07742e086e7039e2b440eb802b02ea065c2fe81fb0092201c63d90570eda473c95483ef2556332214bc39f16461b9c0e7802b02ea40cc44c88931022241c8bb845c827f170493340a7827e11fc0538ae305170eac001427b836e3802053c003075604fc23f87ab168e04fc23f87ad168a0f9c1ee813f08fe1eb421d843d08622c4c4ac895d160a17a413d85b90c0a0be418f80a684f709ec0b140a7808e4bfc9b280a705cd04fe09f87ad00060a2c1d58b4485170f9c1ee813f0f56000c0cc83ab03172d1c19b8af0827f04fc21e8003073e1b9a09fc43d00060e7c0b183dd0f5a1eac09f81990252344c5a29063181d04a67de8129031506665e18b5b17063724571418b8e5a44e45a38af124a22c4a09fc7ad0f56073c0ba813f1a26303c94d8ca6827f1eac7de9033025345a422e411b978a2d746e48b84801b2c542008af2800703f4001800d172500de23f940d16a10036006800301fa00dc66a83e318f100de08d803707060e04865802b001a000c07e83bd19aa04b43c287870f520fac5918cd7189a05f415c82f2823700dc1c18381219600ac00180fd02361ea41f183eb189a2abc66b8c7901be04a42be8b22825311fc94d8bf28237003400180fd19a900de006800301fa33543c387a907c6335c63c8129025a2c8c08d8bf327de32c4723819f07fe00dc48a86b327e621541ab8b688253000c07e800d19aa0fac62687a919ae0f8c63c87870efe1e145018a070c362abc06f813f0c7218dc145802b13ee06642ba818b03263a3c6f6823324e604a4724428b83c21d7c30b8a05140215642d485fd0642201c4058e33200a228c45e90eb0f262fcc368874b0e9a1a6c23f87290e5e22ac59188c702fa0a1c97986b909ba32f209fcc4d155e037c09f8b231c0a397c03e80f50e7e32c2133c3bd05e633d20b8c1d5032e454455992bd0641051e3c68320827f186c2e081a5039e075c0c683870b2606a482984410193417c06481468213493c405404983c211fc0e78bf502ea1abc930400d800603f4024800d07060e048658109005604fc096c47f281a2fca006c00301fa00345c9410981fa000c5c9400d8092000c3b887b101fa180c096802b0b7218145038a03001a18e4116822716462fcc2db81dd0a1605d4865872502e231e41f08c4d09ce32f435e8cb1021213d461441718ee20ef498685a107da415c06785c8801b18142ae86030c3611d400693bb05f22e045f985b71962151465e86a7198e31e430a84c308e6067c3ac81e11af62292093c1270f8504b6024800301fa04b4116813fa29e2c8a096d14f0019012600180fd00922e4a081c2bd0bf60e741334049809218cc31b863900061dc43d880fd0c362abc145802b0996040c591823302e231e43b683e10332313406f813f0259040e501847f22b206445f987250e761ccc109810318f10a2e557872d23de2c8c23f8bf304264c0463c88f107c21fdc0108c4c827f0bec188830f0f4901a68ac81910e761ccc0814049800603f40248b9307060e04865802b0e5a47bc0348b2308fe0edc5f9836107c204ae1098c7880d30e0c1c090cb0056) (q (ReplayFast.packedGroup 6 0x33540019015034612e45c983e1189a2c8c07c875301be153c3fe81a5a4aa32c20d1c499172605f4591411982322b5a0cec7530016137c250868b07ea2dfa0cac00b1786002c3ef8bc082d3002c5e2816915c906162fd84aa82ff391c660417188e6051e0d987cc8287068c471413d8de62ff209bca5d1666014c59c412b896a218a094c30515c9044e1d784ec81032b9c5af8019a3aa2e1a00bc2b122b1000e0408113002e002c00c8ae3000601cc1f08b730252048c5384129875e1a846e04113802e002c00c8ae3075e044c5e087a90a09044e00b800b1706005c005801915c60ebc2768251176d020600b800b00322b8c2db83af000601cc5ad819b037e43ac43293d48033005c005811316b6436400c8017001602045e087a917862e0c5e7891910d60fd44c3898b02262d6c00185c10f0e088c31e909b01f20fac9ee8b728227005c005808117821ea400c940d07c602960058bc309d20fac5b940818102026c00c87710f62005c0058b5b281a4f045c183e116e617141d281a107ee439c5d340818ee2005c0058019176e16a439687b101021cdc3b18b82810300643b887b1002e002c5db8b5b281a4f045c183e10b8a0e942bc40338c0a16e419e936f0e4a202c90c90ca802f006400b800300e633545c987850f0e1ea466b83e307d631e462681e10ebe02945918dc917e6020401589f702ea0b1400c8b93002e33543d480a5000601cc3c2878719ae0fac62683e318f207843af8b231b922fcc040802b13ee0e040ba85b90efe1a5435e8033008e2abc6588cc7067e037c2968136810315642fe817d010232f49bc8807101638cc41688930f26331c148870b023a406c0bb408182fa17f430b808110f61ff4165887f050e1d14291854721fe32c2052c019002e33543d48cd717260f8c63c81e107d631343af87870f0a281c50180030b8215d466685fd02262fcc11181a70c7a426c1ff8e47155e08f448980df0149044e0f08ddb02264b0448940178032005c5c9411996ee2e5c1ce930481df11744858907112e22f481981750251005e00c8119025603bc00b8cbd0ee21ec43b68b230b6e180c30d83e100d23134382818701ca453c96e802b0e4a16e430290cb0f920e04748401783de00643b887b1082a2c8c5038a030006181c30891ef005616e482686bd002e48ec21240ef803204ac5918c7903c24f84015800300322c8c301807300d203bc43f412b80321dc43d881190e6e31e404d8759199a11746b7890702ea22f4094c275073e4c0208cc0191726006409e8bf3003204640948b228233077400c8113028633343028133023232f407084e70b42472208cc6050b82000c826855d03ba00645038a030c0604ac3b683e1189a47a40d0880720ae4aa408c412b803204aa0a1c019022607743b8872d028632f4070931f0b42204463c890d07c2097411f41438b521cb40ee80190226211c0bf85590c32280430184d1028e31e41f08c4d23d206840a141478e5a084a094c00300e6077489b802b0b6e180c0cd8128827b006409e413f95320384638413d8ee21ec2094d2f501df05d433f90ca817b16ac8c8817d027900ce29e922f0c36131c0ce84fd013203bc05e858f006502ae6388bed028e3302052c7f710b607fc1e18175059209d41bf83b7055d027667691d316dd026e0d382230c0a023a049d29b16a1018e5f7800b16ad011654c800b14d101065f5800b16a500663d687ab086e10ec21e843107ba00645e08bc31f7a010457180450012058c1d58456808b006421e87ad07ce2dcc538804501ea1c14011903d174d011600c8431087a10ec21b87ad0f562f0c1ee8bc11f7a010457185b70c2e000c39f8b9b008e058c2ac85fb08ae1cb424c845d060e06cc480890b1136225c99e404187ba2e0c4c583e716e6261c5e0866f16b6376c20081e71226216c69483c308ba0b240b18605063e45641c483d880330f9c1ee87ad0f5610dc21d843d0862000c00c800902c601046898ca91f7a11749f08907168e22f404d9301075230f2020c00902c61eac13c87ad008a01046538a4100c62d148a98093181d018e5208cf30136024404e85c122ca30ec362846919ca303c22986b708023f9a020c00902c609e407e812900260102022c00902c61eac3d6939d072a04a40c28c0f22a6329a00cc3e70f5a1eac21e801901ea1c140228c6b19ea344c5658195222d01163d683e700321c1407a83dd087610f4218800300c6329c5208a43000e0dd40528c0f0bd2011402540a588023982031c01907ce0f743d58437087610f4001861b01fa018c0b185b90c0a0be41a6806509521a42032d04d0aba02ac0528ddd00ca1272031cfbd0aca126422e812902fa21f4480890b16662974719888500a6488c0318b3881fb03f40b1872d0932016c0ba813e80330f9c1ee87ad0f5610dc21d843d00061cfc00c8c6b1a262b2c65480df02e2011c5a393e102c505c630381330b41006621e873f0c0e0f743d687ab086e10ec21880030032058c023833922b21c94213805b034a329a00cc43d0e7e0f9c1ee87ad0f5610dc21d8431000615940b88ca71592001c06f81a5002e2d140e0817d0032392a0d2cac90b820ce46988c0f11da33f20b8c3dd086e1cb424c805b02ea05f409f83ff162504fe2e081eb08060dca096cb0727c2312a049c10501260c52020c1050082) (ReplayFast.packedGroup 6 0x155c1269409202a03e45ad8b9b175e16cc07f81ba814b02945ad405787f603e45e08b73068a44ca007c13b0006003c1e585a30b16162499082270462152c8108607202a015c1f18147001600ac5758b191612156430c91cd0342498498c8b1c828f003c00186070a9640849908231044e0f2c2c585a30276015c1f180ed95ae4f8c567405780ae002c5758b25028e21dc1f68b0901da059a0a3c00b0905015e5678ad715be2b9439685fb1c422b9c43b83ed15aa03b402b413b8276000c00783cb0b164c8411382310a9640841f18147001600ac2fe817d032a36941f7803f17be0784902419582fa17f400583e300064c84118822700fe31f44884147801e04ec1f18003264208c41e585a30b16089c2a59021202a065425c8b7716a22e242ac819b028e36941f78de5103a068c28e8b8c834718648804147a642089c1188b510336186480a8b8916ee0f2c2d183ad172e37943af8817103a227c48c84730f32051c5c64195875e2ecc0ca419996a213245af41478e16108209dc003001e4c8411382310a9640840a3813b097200ac6de80628277003c00193210462051c1f680ed0a9604ec1e585a3044e181c0cc91ef16a2015c5bb41998276157c005800f00060656990818b844e2d6a0a3c1470006003c0df83ca828f04ec001800f2642089c118854b028d05b625c91ef023105261d784fa828f000c8108147097200ac3ef8bba828f1cb40a38165092613c45cb4147a3de2d443ef8b5e8277000c0079321046201a2089d1d51709030e5d8800b199101a627c8cd4806f2fd40058b5c8023000c43b400f800601a401b8d1b0b164afc01b80690006346c2c490190c0e14f432083e90452161481084c7084240541ee83e70186003c00881f50e2a18743b790a70626123a061c13b2269011e95e8020806f011c01b8a5c808f00dc0898069008e030c0018201085e009c257800312b2179a061c3e907ba0f9c5a28003040208a40c5404780d2011c624811302c600dc001901507d20f741f380c10e5a2c1406f85a1162503065978b3b15e6083458a4047822601a40b1803700060fa41ee83e70182000c80a85fd01861cb457881dd008d030e5a48b15165e2cec0038af3001a078429680df0412450a060c607045218fc2c68b450816058c3968229042e076c023cb47160a037c105403780d200dc0a38047004e000c100842f095e24ec2f3404780d2051c01b80470006080421784af004e28942f34047808e01a40a380370226009c3018003040210bc624901507ba0f9c25780c303ba066c0b692a91906030462840c3932e179a023c06907d233f40348147006e3124089800304020fa421c8435202a0f741f380470186001c0ba80df09e6432c3e283891bae0d0c61d414780d20fa40348113006e051c0b18c49000640548f785590b6e2b0455b8a810c2a11cc0ee819b0b0646420a3c3e9028e058c8f78cfc828f058c0be8c490c0e051c20491ef07ce030e00380df03ee201c82b80c2828f058c624817d08360f741f383df01be07dc403880b20ae224c89c80c3994e178c60740bd83ba066c05e403780d20fa4089803700d2030c001820104520f740a38cff192a200c60141479a02325c6e48c048187058c1ee8cfd02fa17f407493e1193100de0348607000600dc06182010b7208a41ee81471506047c55241478b7209ac53f40c380d200dc0b1817d07ba030c24c8ac8806f01a40a4847300fa05b40a381630006080421c8435045216dc80a8c1107ba011c5f28d2b006d051e296807d08e6000c0a3880b111246442e881e10a1e03ec0ca83dd02da2f920cac229071905260019015029208041148ce519ce2fe440183dd19050526001901502c60f740a4919103c2320a0a4c80b112644e4672414782fa16dc8d890eb1126463c0dc87450505044e571806907d201a40ca811314e22ebc624816d16b5044e03481951782000c08983dd0331044e114820102c62ebc30a84730e5a17ec2ac85b71786126422b81470d6101a63038003022601a429e8d1b0c8205242c486c280d3068c0058b2301f2000c80a8113034606a40058cc7036612e4034800b00fa0f8c63c81e100160fac4fb8c4d02ea037c0dc909f014d06ce0be85fd0a5a01f42db800b07c60fac63c8c4d03c20c84165887f10161d149e941a9801632c20d1cb9315c6000c0d1901514e20ebc5cd8255175d068e5718a710006068c08985b903521d8439a8027130e0f6a0d4c3af202a40845cd85b50b7215743b8850907ca287400384eb068a0f3c392876483472b8c53881a3032902d61d1819f07e202d20d1c07d175e2edc30a84730ab202fc3fd8d1c832b000c0d44113800606540d181131646000c08981b3172633540e091ef097221246638c7900d21854239930d1b9e02fa0e0c003202a32c20d9c1950c0e000c0d982330c7e06fe2c58876836706540018113202a1f4c3ea80fb06520bec5c984cb09722c8c8f78ab11992117c6594113832a000c08981a38e361082089c1a309f2002c571800b0c0e2e0c0898211176d06a680a8b9a8347065400584f90ca629c40058ae309f2002c5ad8003001640543e987d501f61c2c19482fb0346132c5db41a3875e002c98088ef110e2ebc9968b9a832b065466b81a3032a33543038b93035212e459185b9012a31e20d4d1ef1645068e0ca8cd7032a))))) (q (q (q (ReplayFast.packedGroup 6 0x4640858b871776050c5cf410b89c61a2c5db40fd801a015c3b881230147116c535409582162e2a02bc00d012a015c1f48bc0812b000c8cb81cb042a0d2c23f4057801a00c42038003281e2cac28d8511172500c600683e30261003602b803100060034100842f086a08a428b8121001e0f741f380f5012a028c079c0e1014b132c0018e8d1d320e4474a40a3824203d40518e9501e616846478be1031230fa051c12101be0bf469b8b011b92316204ac00f024200c4001800d04020f9c07a8605069a0f7402b842f07d210e421a82290b72001c06f809504e2001c007812101ea000c74a8e791d1603cc16f8285014a0314741409588aa1bd4049c68d2589015e0188003001a08041f482290a2e048400783dd07ce03d402b8093012a028a079d0210e4a1d143e190cb05263a7a04ac12101c634dc5698b7510062d32049c11b15c9015e56d8bab17522d544018b7a801b003c0908003001a00c41f380f5076a0f74049816300ae1cb41178d1701e6038404a803b090a070a079c12101ea08bc05584a518b102ae1da822f01f9024e0078031001a000ca0285ef02c6015c1ee809302420f9c07a872d045e345c04a80f3097e00ea049c72d17562dec98186b080af00c40068093045e000c090800f07ce015a049c03101260032052c12101ea001c0718ea28127345c0078003175204841f380f5000e038c68b80a2801b00c41f48093014a038401580310242003c1ee83e701ea0034055872d012a04b2055c3e7169204ac003400d801e0484052803107ce03d404980e1005601b420d80ab001e048401883e701ea0f740018007025639b40018229085e003474c412b801e04841f380f5000605f47298e6d07160e1c1c084391d4639e474a8e8b0e8a0b7c1428e9f1d061a1496240a58062058c052809301e700c4090800f07ce2f1407a8b750e5a0252052c03102c6024c01885f908360484007800307ce03d405280ab8ea61cb43bb890b112e0dbc04a83df00750256007800301c60252052c12102cd028e38280231d41024e01883e90066003c676809319ee47bc59b40938066003c67680310126080c00783dd06fa1cb48f792511619024e007803300da33b4018800f07ba024c5768be127c22ffa049c00f07ce0f74001822901261cb4074805b02fa0ffc58640938242015e07a84a5000d00ce0078ba68063015c66b8033006215d401980030062015c00783e307d631342e083bf0a46465c049806d01560294051806d05562f7c344891718fa46e2052c54117e600b40ee839318e5024e0498b76806300cc00180a50402408429186050aca015c2e0800f069a2124265819122b20c94317872508d6088c00181b100620fb420c8c7d05ba38ec7728f9b1fa23f64147802f04a64334a0a4031800606c4090800f077a0f8462680f501e605bc73c8e531be23a54746803102d60a3ca0a87f10fea201441283690c920e12079cb8b172a21b43b98c2a814b003c0198057014a04ac07980e1034605a413b8c7882d3000c0078215044611fc9b58e6c81e731c465f8ced0ebe0c6407780f282572e2c5bb8b95057a17e43af839d0d6203bc480900516a1029602b803307c20294007812107c231340b7800301ea39b411182d10256028c626800f00062fd42898094825732fc2308bec814b003c090800301ea31345c58b9501c60e7404ac6f31d463a8417f83cc80af145401980950aea00cc04a80030402088c302800f025601a42ff80571a5a209c8ac4057801604841f0805716b502560058bc3006602541f181210006465c00580a48257002c5d34095801600cc007809502561f7c5dc412b8bf204ac01941478046051a095c00b0b8201a439680e908ae38840ba839f03d62d6a04ac00b0b822ea467681850e5a03a422b8e2102ea0e7c0f58b54806705a40198b2280c3018467a403380660fac0b48cd7001e048407a8169189a04ac0198003012a038c0b68195a04227dc39c884903261f0c7518e95208a4b8a0b6c003001e048407a8c4d01c612e463c816d032a2e2422c81f2832b01f42298df1241a3a6a0b6cc790ebe17e4001800f024203d462680e31a96182492e8b9303e60784403882d198d02560078169025600cc3048095097216e427b409582d2003c5c5812b233e31c2019c16919ae06540958169000606cc0dc816d0b72181404a8b7718de038403e8032837331ec5ca8cb30692121c25c41b3834631e40b690210a822e4c2948cc6834731ec5ca81e108b24c7a0cac12b02d2003c5c58cf5197e47bc25c85b90c0a13da0b4c12b02d2002c573829b15a905a6284812b82562c8c007812107c203d40958c4d02d21dc400181950de6051a0cac00f024203d46268003171647bc0b784b91092077a0b4c12b0242003c00183e307c22e5465f8c4d01ea038438281871d41059e01180f5000e051e382874e8257003c0a3844d07c2002c5e1800b174e1d4c00583af16e604ac6e04147877a0f8c0b4413b8e6a197a085c00b17522b6c5d5868b19d903fe239861903424144930400f8276051c00586070006003c2e0863b0a46346c1269409202a03e46588cc701fe042a0a3c13b0016000c00786070aae09345f9413b8c0e000c00785c10c76148c68d8557049a502480a813b14d62d445c48b8d0742042e23985b30c320684085413b8c0e000c00785c11a36) (ReplayFast.packedGroup 6 0xf9c38280f5085e10e421a822f0022000c30d8039002640842dc8605069a019404986c507ce003400192bf0e361d048b1859d0d1e02742234013804a00e400783e708721c1407a842f086a08bc20d801307be02761f383dd001a000c28692bf0e361dac2cd874122c6045c16d83d705ce0cd4347825f21a60eac4a44025804a005c2b78b928093104c9ae4011801a000c0088587007300cc5e0822f07ba005c10185ff15c62e0c53887590091004600680030b0e005c1018233178200cc001809d204221240c88325095240dc2cf801100722e4a008c011001902760128017178202740818b76813b005c5e0803300732e0c5d7857f14e1009600b8033001a003c1f0841301ea003c0018025007229aa012c00f00461c1400183f71fd9005e00b8b5b0006003420b83f3004a18fa043c39d085901e65728adf15ba090456c40178316005c3b883eb000e003c07a83e90066000c03c8b5114c608cc07183451d160d841db83a51d2901e61f48b93001a088c1f5800f01ea0fa4001809d01f2000c006803307c61dc41f5800701c601e4043409d8ec2182430d855d0b7202ec39a925f0e06477410786d8810f2b541f884171d3101e63b883eb000e0d141f18079170602d45cd40798ee20fac003803307c6182400185bf24ba0efc29183a3033e0d140718b83130a26245db8baf07e215642fc86150986107c430886310ca219c42880bf110243ac3f6839908ee139468e808706ca0d9c37886ef00f1018e2dc87390275005e019800f0006005c0318b5114c60f9c07a81471699018e0068c491725005e5e0809d0066106c0658b4f0466005c302927700c5005e5a7841b074a16b4276886300c634a400b40cb844615cc571409d801e0f8407a8003001a0f7401980cb013a21b45358ad7189a2d44071934503da0eac17d860506e20dec1ce8e92813b003c1f080f50196000c1ee8033013a2d3453186f301c60e940d68e951092018a04ec00f07c203d4001800d268a07b417d860506e20dec1d28e951fca1cb404e40cb87c2000c00683dd006629cc01b8c69172a4d1407183a505f60dc474a40c783ba04d2062ccfd005a303a024cb5b175e01245c140b983ba04ba052c759014902ae0d58ea0814b078445140a385062264408817d00160b2c0fb81e102de31341f0813e812b1c140118f72810f038c8a440618bfe1dec2704039989a1c140c3874e8063038c0a5401d81ca050200cc1e10061003600c801d07d61dc400383e307d20034007800300ea018407280870056408410081510071021e304940b2812032c072817d0cb206a2030c6092812002c58d8c7100c2089c13382010a4d01d61f480f88073003c00181948063114c02b401d801e000c00e803100720f9c1188d1319ea37d4808405782fa17841484039806201d400c4031803a00640018031046200240b1803908ae1cb41cf90f500b500e60078019003a00c400481630462000c3e783e700720ed40438cf31ec2339201cc0070012058c3e78cf301ca33944098b448063007400c800f000600c401c8057045a080401540578016003c001802b20420804302834d1092148c2a6822702ae05440ad82950892015c1f0809309022bda049cdd7024d015e62687050de60a146dd40398ea60c04005856509324bac0be890b112e00e411680ef264a0b0201cc00b16360dbc58c940f09dd00c600c800b19a9007600c800d001e00c41ee83e7003a2b345528a9700a22af200ec00f003200c41f380f507ba00340018039003a2b0c10088490a2e08a42178057014a039469b80b914ed015e0638a5e803b0064001800f001a00c41ee80390c020f9c07a856500ae1d4c24c84570e5a4bac0ba817d073e242c44b92cd252e1c1404985c1045e07ac00e803b06ba3a82049c70501ea293c0d58b311d41015e0068ac880732aec54d80391586080411480b914f900e654d80ab27c2295a018c00d01f10066006800f000600c400c83e907ba0f9c5e080390f9e08c4004805681031d64926836e80af106c15e805717562e1c5ba84c1173d015e20d82bd0e5a06143a986b108ae24041cf8e3321ea1e5201cca6d14c629d45338a690ac6378200cc039006200340078003003240841008605010215345c9800328121dc402b8149092102065368a6314ea29ac11985ff054a388200cc0390062003400c8081281a2d6a040ca6314ea29ac9d48ac2803300e43b880310332020402b819d00322b9a040cad7172e13c415e405787c21dc424b403980620034001803900ae1824a0480f880af0b6453940398062000c01c83e300ae0f545a840578102182426c80ed075e43945a783fb078100e60948b948063003400780030072408410085b90c0a026c1a68849044e08a45368a6b14960ebc27f8f9707c60f8401883c914ce3a5437982e51fc6024c7da4039801a003c0018057030a025420d83dd07ce0af401c83b50396085423f8275028a05d40748a74807308a4006800f000600e43e7851b0e5a028c0628b87173e41e48b492cc818b1cb4358890b112e0dbc5cd40a38e5a16a42ac8bab15b62e645d0861701d2115c0b886b0807316a4007800314da29d407a8a67060e115c37986b3073e3db47368f73018a00e204ac057001a000c04a81cb098a085423f83ef028a0a9c53a409580ae1dc4006800f00060254051940f01fa)) (q (ReplayFast.packedGroup 6 0x349ba88b11166003e3fb91b121d64bf48f481f71906174c0ba8d84801b1af41ee8003194233846c7832080130eac74a8fc305de3f8a003c3e707ba000c13e8cf319de2ae462a835b1915000e00983e9002e004c1f383dd0022001c00780030462003400e800902c601b43e78c49006600645a28c0f018e339200cc72d0de6007c0b28be500322fe200fc72d16260204596401d876a176200bc013000e00240b1855900061f3c0068c49001e16a400b804f17fa33cc66c8ceb0c321cb423981a1113623bc447922920660ee46164017802600440038009002d001e00983e90026001c001800d280a176c2868013000e08bc1f3800f000617043218551090a00ec00880f50e0a0034624801d01ca3a8437980c5159100760098007045e0f9c00780030b82190c2a8848500760f7400680110a2e058c6248bfd19e6322c396939e800f000c0068013003a080421783dd07ce003c00880f50c0a0094382834d087231240168a7f15422a4c003801e805b004c0018201085e10d40798010800f039469b80c9000d00960078013001a31245fe801d00260f9c00780f51572003c00983e70e0a18141a683dd0006080421784390022315464580df003f0ff437a401d802600440b1800d001e000c1ee83e7003e00740168025007100b6001800f002200340098c4901ea1c140168032804b01b401f817d01720fbc033401d803e003c008801307ce03d438283dd02c600346248003003a00945798a4d00622ba201cc01100260f740b1800d1892009660793e117c9007600f800f00260f9c38283dd0022058c0068c49004a00e400e80328073003c2a8801103ba03d40098163000646444058893072e0a42012c01103ba007c007801307ce03d4382800b090a009401c83df12d220344418137168900e6382803b01ca06ac734402d81ca02aa012c5bf090a00440ee800f00260f9c07a8163001a000c01f848b02fa02f48c883ef073e01cc403880b11260a44228802d0f421e8c2c8859b0e8212dc25d80250c62110c01d82b3062218d2012c01307ce0f74008800b0006186c983938308720f7c17380e5070e0092016c01103ba186400981630ab2003c03680030ea2228c26984d51d41007e0098011002f058c0078b3323de33ca009c0030022007c015820120422124302800f069a002c009822d2816056c0ab80930d8a2c8c6588c2927e6015a009c0030022007c0158201109218142dc90210026080c006800f0466064424a9159064a18bc399846b03aa065c00b81dd0016280c07c802d263e1544403871120ae1a64869401f8022004c0ee800b001e000c00f80390ee218241f183eb2812001c0b780a70f3e201a01cc01f0026503400b80130022003c034872d0072077400580f902ee4c7c815929680730044009800d000600b600580f9005a161c663401f8022004c0ee8203001e000c01c87710c120fac26c8007003e002c9708b1a80730044009800b00d21cb40b28b22802700440058013005600e45f940578762152201cc0030402003400785ed001a003c302800303da0804113809b0022002c00b803901f22c8c63c805701c2497497e909f0349015e007800d0c0a000c0f68201044e40842918011001603e463c8cc701c24f4497e838b101a0c9444182ba807318140058c7b164a2ac40f0931f10162034875888324aa0234659817524ba0c9415d80c2802f003c224801080270044005801717e6000c009401f80162c8c0bb8056802f00440058bf3001a000c3be801f0ee20fac003800d002e004400780030ec218240059089082e167c2c891dd00de076c591810912d1007e008800b007231341f080170022002c00f8b2280730034007800305ba0fb407a87050fa61f549a2831d0b4e0bea00bc0110016003c58d80a30e5a32fc1f5800702de005a019c0070e5a159400583df00760dbc449890723a22f440638afe803f1594008800b001e028c132872d03c2007c558402585c2393200ec0e5004a1cb40198a59165214cc00e403380ee00b452a40258182297a011d26118e5007e0cf83ab0db9005e0cf83ab0ad5004e0d7800c802300340078003002e0044009860907d201ac983864108ea4e4a009c0030022004c992820100660034007801f07ba0f9c0b1802317820094290805c804b1cb45cd8baf1706114c26185250eb2018200fc011002611d400b4013801e00941f38003012a004600883e91726000c00680110c12004ca05800f002e0f8c116876100c60fac00f854517062edc5cd8baf1656156407f401f8c121d84101861b077e16142c4858b221e3694198831b1a8e00e400f8ff303ea133c215403982c201cc5718dab1705004e00883e9172600441f58771000e005c1f18013068a29c2009d1af1705004600b8011046208b400983ed001e000c1a98039204216e4302834d1092055c2a6809300ca2b5c08f8b7680cb1b141968da11fc100e600b80390ada2b5c1e98b7680732e540898ae4802700441168231001e000c1f087050046004c8108605069a21240ad81570a9a024c0324013801e0f84001800d0022005c01980230e0a0ef411682310cf2104c7ff870b0072004c03c8dc5010d004e33c8027082621dc3b6822d0462502c2a685dd1eca0d5400983bb00cb2e4c1968fe280732e540548ae48027166c2c5809f0d7612f2008c00f004a) (q (ReplayFast.packedGroup 6 0x6c01d8be50e1e076c550801f8c0619149ba401b8002007c00d819103c2180c47086450071007e0018001003a07341da801f02c60c5c0d38c0a803f10340018001003a07341da8d6f02ea363427683a91816069c12b846f2682074c86a80270b8610ec00f86d7186d0076101800107ba000c00e822b006600ec47088b111661fdc45e90f702ea4454266804d2306320a01dc3dd00063282019d0390eb200040ee80030a6233bc019939e803b0774301800107ba007447088b10fee47a487b8175154200e647088b1078e46fc47b81630e4a44bc55c401d87ba000c00e8ca0806704cc396860b02c50076001804715890006000801d00630f9c5b940258e4a1cb40928162803b00045e0800115c6000400e8024805b16ec13f402587ba2e0a00ec759004a000400485f526ea44a400988b30e4a1cb437991b121d6058c5d3898713162d6c35e860b005a0074186402d973629c42088537036900960008ae300022f0400083dd170600042c0800980062ef2000c00900020f9c582401d83263d52000c00100120f9c634801d07ce0f74001802507ce0f748f78163006226cc4d78bd1044a00b2018c3e723de058c24d88b10fee180c3ac91bb25fa004c0ba80cf006200e45ec4031881a0f9c21e8225132626446a885e7000e2f4a012c9b9188a26ec5eb93e1044a0c5499a803102c50076004819b03ba0f9c634860307ba00442d8849b240e22bc45888b310a21fdc45e90eb21ee07f40bd80b10b0226c44d6805e80230f9c0018c64801300240088b44803746fc0b14019a592058a008c00900020f9c1ee8019087a009400885af12b225745898af1061a07843ac846f266a4cec01c8b390b1a177497f80eb02c62ccc2ac81808033002400083e7006600642ec83b3062a2bc200cc00307ba00040048033168210341ac801d0bb2009c1bf801b0032058c58981dd07fa41da019c00900020894578802580120f74589800920720042009c82b26e900460018b408013000400880130bee0f9c1ee8009087a126c45887f7004a00cc0fe80cf181e00e61ac840d01b20c0c3eb403383b6078499d8be6804b004c004849b116643ac45887f7087a0d642d885f7004900261ac840d07ba007401380090bb20e041bf801b00324c8c0b1401987ce1c142ec83810032001c973401b874e012c124824f0caa179a004c40d003a009c00985b10bee0f74112801b17ce267c60281e10bce071424d800917fd006e21a83dd194e103400d402d862a00c499a401b87560ff42eb40118002006c008401d8222499200dc01d23de058c1f383dd06b2006c21e802d17ca03643eb8315266a0054018c58d108100b69ba88b321d622c43fb85b10c0600960ee819b240e07f407d80cf263a057200dc359081a00741ee801b01062f9200dd375116643ac45e88b1078e34a43fb88af10a247bc0b185b10c060f740ee819b240e43dc0fe817502f6035400d8779047e1d4439287a10b1642fc4ea89d300bd006e06783e70dd60bbc1788f9d0712006a00ed375116234a43fb88af10b2180c1f381e111ee1d6497e91bb0e4a1de4174817505de0f141af8363071e0d6400dc35f003a10f4944827b056e006a00ecfc31f9606dc15b8e2e80230f740018ca100a20f740018ca10022000200cc40d0bb200941c080068023000c008801d019e03ac97e880720ae28e451b830d0031007600e8437087610f40f0913702c61af42db87590c06000c28e802d19c233ec30a8473033e0eac7978d7b05de226c2a9402d8756397a00ec1e1226e058c00e8e6d06b2176479d837f05d63c02012c51d004e179a00fc247048a470c89380af134d00760018a371472182c217801d102a1fdc8dd85e702ea118a00ec003044a00669308c0a8023000c677400187ce0f740018001002231a400c8b0315fe293c2d782a08033000c63285b115260a8462340118022000430083dd000600645a18a5f162a16bc29a91ff03e5006600b800300a22c4200bd375078e22c2008c01700222b2200bc00107ba004400985350c96329a009c0031a1900461f3800109a21c1407280f50de639a421a83ab1d210036297846c801322c43fb81fb01e205d40b180078c16118a000c3e707ba000c003800118d22c145498c4718ca4dd48f788f7116222cc0b187f7236243ac35e860b237631440ba85e48003002400383dd000600045a08a5d162623842fb833a8003000c1f383dd001a2b245508ac511c24f842db860311ee07843ac88b11166058c3fb8d2923621af430581fd23761de455a80cf0dd60004177850120be0d7c22885032512148c0db849e801b000c1ee800d194e3434325852f0a6e33f429d8ce4801b0034007c60301be0f74246937502c622c445986bd0c16003a006c60300060f7465093e10642058c40586bd21d649546704009800e0f9c1ee841b000600241ef8c690d7a182c5828a93188e3144632937511ee14dc03e88b3236243ac0da40098012000c1ee8ac9168a329c68680df03c217dc96981fc8013000c1ee860300120034375860307ba000c0088aa1158a126c3ac882a80231bac30183dd00224dd445887f71a524fe48f440118c06000c6508759037a0c82004c60307ba000c004800d968229741ad8b128013001c0018439086a10f41ee8009019e003455093b915890036067860307ba12340b186bd0c16) (ReplayFast.packedGroup 6 0x2942ad81830fe21fd48388825108a0b3c12c834f1b660bdc6ce403b800a000462683e1004640e463c403180020074001800980122fca011c01d024200140008c4d07c2000c5f88c77172200243ac86030362084c93083fd0e5a205428f87f710b634a407392fd237607643bc80d7006a0bd200ec005000231341f08003003a4dd44579057006200ec5ef8a9916ee06840ee93f7040e4aa407d83ef00461c6c3dc916280774dd44588d290fee22bc82b85f520f249845a8802103c64bf2018c0050002313400e9375116643ac45887f7115e415c2fa83e100622c245ef8a9916ee482468e81dd22ad00c69ba88b321d622c469487f70eb2117425c903916a229ec57592fd24aa078c35e8040803b000c0008005189a0f845f88c7717222ab40ee801d04264984392872d102a332c3fb81910b7a4c7c85f8cba803b00040028c4d00062e4430183e118ee1d640ee8aad13f627f4590844f04260ff4930851f0e4e205440b87f71a5222f442a931f0ef234848e086cf0d3e02da002c03f00620074002861f008600ea01fc031003a001416e8001000600fc16683ec807f002c001800916b900c6018801d0016001401f8047083a29cc5d883450a5e0e948b0862c808f00fc002801d0087002c98a8b5c807f001400e803b8016000c5df4031807600c201cc673283500c600e80050016000c5728bbf05ae2d7200ec00500023352002c2dd000200c402182ad0009006e1a2883c800b000c00d803f0072010c002803100020b741f683a5008e258c4b281f10eda3604209801d0b3e2d5437981ad16ae0644047831724fe17741b893a50111011e5318e3926e900e6018800105ba0fb4021803f0036000c5a8847514d6360401c859f1716011c15e860b011d011e9ba88b3117a12b49808175073e3632021c03f0062006c16e800100064dd445c886b0086087c1f6836d008e0124015c1ef088a009c0154049874a3704214834114c9011e018804300020b741f68003043e0db401f9375116622f42d7801b14d600e45c582030c561db40f784151eca07c4015927316c6063c1ce9186808700fc018801b05ba000400183ed046e36049ba88b910d62e4c9d0810703220c2c1d2842906824c545a5403f80620b740008043055a00fa021c03100360b740008003007e087c1f68b9114de07c41d28dc110c6219444088bd26022ed40f7876d1306069c2228577175a063c0298ba4807f00c400d800100062e445ac83a507ee47940d084230b8e174c8738863174a34a422e877704e62ed2018c2dd0002000c1f682cd006100ee00082dd07da000c11d87b9047100c600080310036000c11a800516b500c6018800105ba006c00183ed00120b345a84039a6ea22c444085f50de6038c29a8db9002500c6018801b05ba000400183ed15ae29ac6c0858b26ea4da495288b111662e2415e88811a5222f487586bd04862e2c22886f30a6a4322018c0010006006c5c8402b8eda07bc20a8f65034e07c46c087e324e50086392814d0a5500760f8800100063604066858b0b3e02240e8838103ad006e00082dd07da006c00187b9003a35848ae81a724721f4c3ea93450b160c7419782fb06e20de41bb81d501321a5c1738eb1051a072200ec00100162fcc00180010f720b741f684130092009c6c08021001a16bc00d800b24f222c445987f7078e22f487b8175061632f450192c30bce4c0400e802a80430034000807f26ea22c43fb802101f100760c880068037003400082dd07da000c3dc801b059a000c004807e80370ef40058003047608e45f988e1116643ac45e88b10fee22bc42890570c06002c0ee802121ee07f4498892d14a605ec06a819b00be4822006c001000610ca004c203091100061f38001001231a4006803080231c94396801c801b00341f383dd000600441f383dd188e1d6430188f7237e004c09981630bba182c38784b280230ed44dc8c4513762f5c008840f0e1e08840d382572682086c2ee80430dae04cc2e18c170752464c2cc400d87ce003411580390b5e006c4709115099a22cc60b9193236d00e611583e7076a0f740018c4507fa004488a84cd182e1b148c983a91fc210c47ea401182ea06446b78162801b07741f383b507ba004400d88e1001a22bc82b9039151a06848e792a907de3104286871b087a36343d3400d8bb61d440999128801300245e0800907ba329c01c8001001a002430f8c0e80731ab401c400d80020f7400480390076303c38785dd034e0884047816303b611bc5648cfd01be003201dc6ad03ba17dc55180df0ed100e600180091a19006e0ba819121ee30540b1400980360f740048b82806705d40c888d102c500263ac801b000200242fa912900261c9439686f302c605345d340098036002200ec14d02c5006e00e8001076a0f74001801b027208ac0198039007e103c0d3821b0a320c5c0878163004e1b7c082803b029d00fe1ee801d00662f9201ccbe313be276c9b840338002006c1158139076a1d640198039081e069c10d8317021e058c01388d1020a00ee0ba824b269900e601985af0eb2000400d822b003a180c1ee80030072058c0c885bd1afa445439886c7230219dc47887251a5242fc09e8778807316bc11583dd00061cb446892eb02ea241c26688bd230e1cc2019c0010036187c00e80031815006e00e800107ba)))) (q (q (ReplayFast.packedGroup 6 0xf8c31388af116638cc45e800f2372273403891831831003e506807113e9000600780031a1a00440018001001e343a008c00f000610cc009800f00060f741f38c0b194231945de840100362d046ed805b1226004469480188037000c1ee8ca11006302a00ccde119dd004e001800f0866000c00783dd19420f9c6328bbd0c0607840098ac523d2201c719800307ba391c6504013801e000c5de83e70026089400183dd194207841f38c65146e28e43a98431087614c40828cef01d60c0a007c019001e01a200cc00f0002344c00c83dd001e2f04653857b181d006600c81a70442003c1f38c6907ba2f045218a41194e102c9cc93270bd20474564818d012e479c96a4019801e2f045a283dd194e000482d8d12802f1134591400f801e005c00c83f90512002c5c18ae307c22dcc005841b0bea16bc42b801b16b6045407c4019801e002c0008bc2802f000400785150bea12c2009c02d0629003e0078013002e00041ee80190b5e2f9469c8b8280330f746544017801e000466b85af172634e45f94013801e00042fa88f320723042007c001003e005c1ee8fbd001e2c4c0d383b504420c5c00c400f87ba0f9c6238b8313ce00047de89e30bea1e2420580131b52322c007802526a22a8200bc01f000200ac66b8b2318f22e4c2d7875307c2313400b801d197a1cb40aa8132805706c400f8001000617d466b8c7917261e241d5914f0ea60f8439292ed0972313400981750fca061c2c690be803f00ac00085f50062007c4798b47187a069c1da822107520c5c2768162803f0f9c2fa88f307661d645a38c6b178600cc0f087e1003e2b2a018c5f5000223cc66b402b800200ac01883e7062a16c49d688af116638cc8758e47187a0214565403199ae416c5c9402b8b620ef400080030f5e00ac16e83ed0bea00b49d688af116238cc3fb8e4715960c845e1402b800216c401593ad115e38cc7238c6a805b0d5c1d9840b020100ae1f385b10056409466b402b87fe335a014cff900b1008e2d293be803b17d441a401580b20784078400d874a3902002d10707021462000c0010006003400e800519a6002c5df4005801a00740008037262a16bc006801d00020014634803707c22e5442e8c7a801b003400a800b000200140118c6907c22e1400584170052107405680c314e614bc15a862c805316bc0058ae5075e0fc40cf8e410b2a0f44211886110ca214445e90eb07320a7468e871f06ca19cc017909c804700542d7800b00024dd445788b31172221c45e886b004600a4015802d08fa2dfa015c417015a00540058001000a000c3de83e10056299c898938c805b107420b80ad00162df402281910b7a069c2d7800b24020e94392842922b242fc1a385dd16f62d8410e84c321c203ec8d68b7880474dd445c886b002a002c00080050006008c018801526ea22e44358023116643ac45e88af10a2002c1f0802d22de2b52018c2cd16d500b600a85af00160f8456a83a31a423ff4855819f1a3a10a43598073005e188c19f8b6104b60b0c134839b222205ac8504029a6ea22e443580238b5a0056006800100d2005420e8027082e02b40d385f50b5e184c0008005189a0f849d688af116222cc44387f7110240c469488bd0046272c4e78b77008a31cc0148c7504ca15642b4903325d608fc33d803d02ea05e42e985cf0eaa1d5c98f81fd01a2461c3a3847b1832234c870836b094631ba014c001139a2ddc00180290e761ee42f34029832216f415490bf08a2468463840238b5e4eb44588d29110222bc4438859082e0054056841d034e17d40008005189a000c3ac907925d6004c39287270e561bac0168971057a29ac4b68b8d0b7a06448ac82a90a5e42fc2ed85dd08a22e2c2a1821d24ae1bb426b80fb00524db406e80d30a1e008c23b847903d2476a016c5f51a5241e439287590fee105c05681a70002000c0f091bb25fa054c0ba80cf0b7a0aa426d88310a860874014802380460914124830880530c740504023883a009c0d38417178e05cc93a826108ce0c2416a9124802b00040028c4d0bea16bc9d68023115e22c445988590fee34a445e90eb19721d6483c92eb00261c9425c86eb000200146268417021a000c0598b930eb20d4c19981e123764bf40ba80cf178e15840168309071e0b4c1cf83bb0e9a1acc00a8073011634744a64015802a00a2016c33304c60bdc07b402984b60b0c184826d06460b4c0f28028802b0054130805506120e3c23382d5077619b413782c280474dd445988bd07c2000c11d80231612273454c8b7723de3ff43eb936909721c940c9802d18dd008e9ba88b11a5217d43ac907908ba1c9425c802312de2b5c53587d726d2064c0168b88804717d43ac80130dd64dd44588d2920f21c9445990eb117a1fdc45788590b5e07840fd81fd02ea033c01887d70046294c15080db1635008e6908d1d0d66008a018c24b048a09241c7830906a20eea011c07308de009c3eb8261005a015403d846706a20b0c5e3830904de158428340218432086c2c68830803b008c00e800b000a2d341f08b4f0a720082011c005003a4c54010c00b0042000c5b883e115c100860018b58803b00c40d880230bea184c0028001189a00741a9812107c24dd445788b10fee00ec5a88bdf11ee46fc97e91bb0eb21cac010803500262fb437680d709ae) (ReplayFast.packedGroup 4 0xc8496a87f7228a22c435e8028800f00041f483e318f2002400080070aea0fa41f58c4d197a333460a81f280130004003857509a201647fc88af20ae00141f4926117e5001e000800500060fa4004400580020f8c009800503c2001c00085750bee0fa41f58c4d02a63fe445887f7064201d4000400580020fa40038575000a008c0f085f707d6313431488b10fee07cc0fe861f019e00041f48575000a008c31488af1c6605fc10f800300020fa43db8575000a008c31488af1c66183c0088f670a7e009c0078e471969004610f85230c4a043c263815f012244d2003c00107d20f8c63c80110bee00041f483eb189a000c0f080070476005c24d88b10fee0c840f981fd03f624bc4998ab31552005406781750e2611bc3eb860f0e7241ac3e5855526ce11949178054800f078400886210bee00041f483eb189a0f8c001810d002e126c45887f703e607f40fd8015019e05d42ae87390c1a15c4171858b0b1a112c0038a0319ae32f43b08417116a11942cb8c2911fe4e0c1ab88a8800f000430687390ae216342c5906b0aba043431083e907d631341f18003196a27bc6568761082e422400380210b2e05643e593830ece10fc2b0815b0b4d004600083e30022004e1f48c78802300041f4905b002d003e05683ef00020fa42ba80050046)) (q (ReplayFast.packedGroup 2 0x3fe457185b1033e16541d18d1d1a42480401780390731001e0048007000900261f88004800f108c1d1844c800b00041f48b9300020fa41f18c7903c217dc003800107d20fac626800902de07f43fb88b101ea001400182371cda3fe424d87830f0e054c8ac80168013134400385f700020fa41f58c4d01f2) (q (ReplayFast.packedGroup 1 0x4002800b07c62e0c00080070aea00140058009001a2eda003c005001600041f18b83000a002c00087710012001c430886510d2214445e90eb215e) (ReplayFast.packedGroup 0 0xc00083e90866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32661 : (runProg 6 (evenMask 217) (s32661,get4 s32661 0) p32661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s32661 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4573 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1588,Z5291,Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R Z6767 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z161,Z3672,Z161,Z161⟩,⟨Z996,Z4782,Z996,Z996⟩,⟨(R u107 Z1828 107),Z5720,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6967,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3873,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u94 Z1135 94),Z4958,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1992,Z5852,Z1992,Z1992⟩,⟨(R Z2782 u120 120),(R (R Z7306 u16 16) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4168 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5143 u78 78),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u43 Z2223 43),(R Z6264 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u94 Z3193 94),Z7413,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R (R Z4636 u56 56) u120 120),Z809,Z809⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5369 u56 56) u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6800,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z187,Z3722,Z187,Z187⟩,⟨Z1018,(R (R Z4855 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1866,(R (R Z5743 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z7033 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,⟨(R u87 Z1186 87),Z5016,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨(R u49 Z2911 49),(R Z7326 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4247,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1418 27),(R Z5165 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2241 107),Z6312,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3260,Z7507,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4714 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1671,Z5457,Z1671,Z1671⟩,⟨Z2485,Z6870,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1037,Z4887,Z1037,Z1037⟩,⟨Z1890,Z5767,Z1890,Z1890⟩,⟨(R Z2677 u120 120),(R Z7177 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z384,Z4042,Z384,Z384⟩,⟨Z1212,(R (R Z5047 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2080,Z6072,Z2080,Z2080⟩,⟨(R u107 Z3042 107),(R Z7348 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4355 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1489 u30 30),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2275 107),Z6480,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,Z7648,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z926 90),Z4750,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1772,Z5497,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z6924 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z3825,Z262,Z262⟩,⟨Z1098,(R Z4916 u78 78),Z1098,Z1098⟩,⟨Z1964,(R (R Z5807 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z7237 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,⟨(R Z1253 u120 120),(R Z5077 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7382 u16 16) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4537 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 (R u90 Z1550 90) 94),Z5260,(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,⟨(R u109 Z2320 109),(R Z6688 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R Z7762 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z748 u16 16),Z4582,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,Z5302,Z1602,Z1602⟩,⟨(R u109 Z2358 109),(R Z6774 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z172,Z3683,Z172,Z172⟩,⟨Z1000,Z4797,Z1000,Z1000⟩,⟨Z1841,Z5727,Z1841,Z1841⟩,⟨(R u113 Z2551 113),Z6978,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨Z1144,Z5002,Z1144,Z1144⟩,⟨Z1996,(R (R Z5859 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2786 u120 120),(R Z7310 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z489,(R (R (R Z4175 u56 56) u78 78) u120 120),Z489,Z489⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5148 u78 78),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2228 107),(R Z6278 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u94 Z3202 94),Z7426,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4676,Z813,Z813⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5378 u56 56) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6819,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3737,Z191,Z191⟩,⟨Z1022,Z4860,Z1022,Z1022⟩,⟨Z1876,(R (R Z5749 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7054 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z4007,Z360,Z360⟩,⟨(R u87 Z1190 87),Z5022,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨(R u60 Z2949 60),(R Z7330 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4295,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5170 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6352,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3293,(R Z7563 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5462,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z6891,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1042,(R (R Z4899 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5772,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z7184 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z388,(R Z4052 u78 78),Z388,Z388⟩,⟨(R Z1222 u23 23),Z5056,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2088,Z6096,Z2088,Z2088⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7355 u16 16),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z608,Z4368,Z608,Z608⟩,⟨(R u94 Z1496 94),Z5198,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2306 45),(R Z6532 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,Z7674,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R Z4757 u78 78),Z936,Z936⟩,⟨Z1779,(R (R Z5504 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6928 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨Z1105,Z4922,Z1105,Z1105⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨Z2731,(R Z7293 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z406,(R Z4145 u78 78),Z406,Z406⟩,⟨(R Z1279 u26 26),(R Z5087 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2176,(R Z6234 u16 16),Z2176,Z2176⟩,⟨(R u109 Z3143 109),(R Z7388 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z637 45),Z4545,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u94 (R u90 Z1558 90) 94),Z5267,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z756,Z4592,Z756,Z756⟩,⟨(R u87 Z1612 87),(R (R Z5309 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2381 u78 78),Z6779,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨Z1850,Z5732,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6997,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3881,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1178 87),Z5007,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z5868,Z2020,Z2020⟩,⟨Z2827,(R Z7316 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z501 90),Z4194,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 Z1361 27),(R Z5152 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2233 107),(R Z6288 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z7445,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,(R (R Z4680 u56 56) u120 120),Z823,Z823⟩,⟨(R u94 Z1655 94),Z5403,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨Z2476,Z6833,Z2476,Z2476⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1027,Z4866,Z1027,Z1027⟩,⟨Z1880,(R (R Z5757 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z7060 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4011,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1194 87),Z5030,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2060,Z6036,Z2060,Z2060⟩,⟨(R Z2971 u26 26),(R Z7335 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,Z4327,Z565,Z565⟩,⟨(R u60 Z1433 60),(R Z5176 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2249 43),(R Z6400 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7577 u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z896,Z4740,Z896,Z896⟩,⟨Z1731,(R (R Z5477 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6913,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z249,Z3811,Z249,Z249⟩,⟨(R Z1068 u23 23),(R Z4905 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,(R (R Z5779 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2693 49),Z7189,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z394,Z4092,Z394,Z394⟩,⟨(R u87 Z1228 87),(R Z5063 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2098 u120 120),Z6112,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3105,(R Z7360 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z613,Z4520,Z613,Z613⟩,⟨(R u94 Z1500 94),Z5211,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2310 45),(R Z6568 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z7711 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨(R Z986 u91 91),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1784,Z5709,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6934,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3859,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R Z4933 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1981,Z5830,Z1981,Z1981⟩,⟨Z2753,(R Z7297 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z449 65),(R Z4151 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5097 u78 78),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2202,(R Z6242 u16 16),Z2202,Z2202⟩,⟨Z3158,(R Z7393 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u27 Z1573 27),Z5272,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2330 45),(R Z6730 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3412,(R Z7839 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z4616,Z774,Z774⟩,⟨(R Z1621 u91 91),Z5363,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z183,Z3715,Z183,Z183⟩,⟨Z1008,Z4849,Z1008,Z1008⟩,⟨Z1859,Z5737,Z1859,Z1859⟩,⟨Z2575,(R Z7015 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1182 87),Z5012,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,(R Z5968 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2831 87),(R Z7320 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4239 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5157 u78 78),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3237 u59 59),Z7464,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z828,(R (R Z4696 u56 56) u120 120),Z828,Z828⟩,⟨(R u94 Z1665 94),Z5410,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨Z2481,Z6857,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1032,(R (R Z4879 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1886,Z5762,Z1886,Z1886⟩,⟨(R Z2651 u56 56),(R Z7173 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z380,(R (R Z4033 u56 56) u120 120),Z380,Z380⟩,⟨(R u87 Z1198 87),(R (R Z5038 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2072 u56 56),Z6052,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u90 Z2991 90),(R Z7341 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z586 u16 16),Z4350,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R Z5181 u78 78),Z1456,Z1456⟩,⟨(R u107 Z2269 107),Z6440,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7644,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z908 u26 26),Z4744,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1756,Z5487,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z6919 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z257,Z3818,Z257,Z257⟩,⟨(R u87 Z1083 87),(R Z4912 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1955,(R (R Z5792 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7217,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z398,(R (R Z4106 u56 56) u120 120),Z398,Z398⟩,⟨(R u87 Z1235 87),(R Z5068 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3115 45),(R Z7375 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z617,Z4533,Z617,Z617⟩,⟨Z1507,(R (R Z5218 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z6624,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7747 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3641,Z152,Z152⟩,⟨Z992,Z4773,Z992,Z992⟩,⟨(R u43 Z1802 43),(R (R Z5713 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R Z6945 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3863,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1129 94),Z4943,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1988,(R (R Z5839 u56 56) u120 120),Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R Z7302 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,(R Z4160 u78 78),Z466,Z466⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5139 u78 78),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2206,(R Z6252 u16 16),Z2206,Z2206⟩,⟨(R (R Z3182 u30 30) u64 64),Z7401,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4568,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 Z1579 27),(R (R Z5281 u56 56) u120 120),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z724,(R (R Z4574 u56 56) u120 120),Z724,Z724⟩,⟨(R u27 Z1591 27),(R (R Z5294 u56 56) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2339 45),(R Z6768 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z162,Z3675,Z162,Z162⟩,⟨Z997,Z4783,Z997,Z997⟩,⟨Z1833,(R (R Z5721 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6970 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3874,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 Z1136 94),Z4961,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1993,(R (R Z5853 u56 56) u120 120),Z1993,Z1993⟩,⟨(R Z2783 u120 120),(R Z7307 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4172 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6265 u16 16),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u94 Z3197 94),Z7415,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4648,Z810,Z810⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5372,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩⟩,⟨⟨Z188,Z3724,Z188,Z188⟩,⟨Z1019,Z4857,Z1019,Z1019⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R u49 Z2591 49),(R Z7036 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3992,Z354,Z354⟩,⟨(R u87 Z1187 87),(R (R Z5017 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z5992,Z2049,Z2049⟩,⟨Z2942,(R Z7327 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4282,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1419 27),(R Z5166 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2242,Z6320,Z2242,Z2242⟩,⟨Z3261,(R Z7511 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1676,Z5458,Z1676,Z1676⟩,⟨Z2486,Z6871,Z2486,Z2486⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1038,(R (R Z4890 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u45 Z1892 45),Z5768,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R Z7178 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,⟨Z1213,Z5049,Z1213,Z1213⟩,⟨Z2082,Z6076,Z2082,Z2082⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7351 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4356 u56 56) u120 120),Z593,Z593⟩,⟨(R Z1490 u30 30),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2277 107),Z6484,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,(R Z7651 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z927 90),(R Z4751 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1774,Z5498,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6925 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1099,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1099,Z1099⟩,⟨Z1965,Z5809,Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z7253,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z403,(R Z4122 u78 78),Z403,Z403⟩,⟨Z1254,(R Z5078 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7384 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4538 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u94 (R u90 Z1552 90) 94),Z5263,(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u109 Z2321 109),Z6696,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,(R Z7765 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),Z4584,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5303 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2360 109),(R Z6775 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z173,Z3684,Z173,Z173⟩,⟨Z1001,Z4798,Z1001,Z1001⟩,⟨Z1843,(R (R Z5728 u56 56) u120 120),Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z6981 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3878,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),Z5003,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2006,Z5862,Z2006,Z2006⟩,⟨Z2787,(R Z7313 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5149 u78 78),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2229 107),(R Z6280 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u94 Z3203 94),Z7429,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨Z820,(R (R Z4677 u56 56) u120 120),Z820,Z820⟩,⟨(R u94 Z1652 94),Z5381,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6823,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z3741,Z192,Z192⟩,⟨Z1024,Z4862,Z1024,Z1024⟩,⟨Z1877,Z5752,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7055 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,Z4008,Z365,Z365⟩,⟨(R u87 Z1191 87),Z5023,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2054,(R Z6025 u64 64),Z2054,Z2054⟩,⟨(R u60 Z2957 60),(R (R Z7331 u16 16) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4298 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5171 u78 78),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u43 Z2246 43),Z6356,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3300,Z7568,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5463,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6901 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1063 u23 23),(R (R Z4900 u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1925 109),Z5774,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z7185 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z390,Z4080,Z390,Z390⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5057 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2090,(R Z6097 u64 64),Z2090,Z2090⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7356 u16 16),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z610,Z4513,Z610,Z610⟩,⟨(R u94 Z1497 94),(R (R Z5204 u56 56) u120 120),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2307 45),Z6540,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3326,(R Z7681 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u23 23),(R Z4758 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,(R (R Z5505 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6930 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z3849,Z286,Z286⟩,⟨Z1107,Z4927,Z1107,Z1107⟩,⟨Z1970,(R (R Z5819 u56 56) u120 120),Z1970,Z1970⟩,⟨Z2734,(R Z7294 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R Z4148 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1286 90),(R Z5091 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2177,(R Z6236 u16 16),Z2177,Z2177⟩,⟨(R u109 Z3145 109),(R Z7390 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4550,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 (R u90 Z1563 90) 94),Z5268,(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u109 Z2327 109),Z6719,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3393,(R Z7807 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,Z4596,Z761,Z761⟩,⟨(R u87 Z1613 87),Z5312,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6781,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨Z1005,(R (R Z4809 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1853,Z5733,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6999,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1179 87),(R (R Z5008 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,(R (R Z5871 u56 56) u120 120),Z2021,Z2021⟩,⟨(R u87 Z2828 87),(R Z7317 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u90 Z505 90),Z4196,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u27 Z1362 27),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2234 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7448,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),Z4688,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1662 94),(R (R Z5404 u56 56) u120 120),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨Z2477,Z6842,Z2477,Z2477⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1028,Z4867,Z1028,Z1028⟩,⟨Z1882,Z5759,Z1882,Z1882⟩,⟨Z2628,(R Z7064 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),Z4012,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1195 87),(R (R Z5032 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2062,(R Z6037 u16 16),Z2062,Z2062⟩,⟨(R u90 Z2982 90),(R Z7336 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z568,Z4328,Z568,Z568⟩,⟨(R u90 Z1450 90),(R Z5177 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6401,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3313 u124 124),Z7593,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z904 u26 26),Z4741,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1742,Z5482,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6916 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z251,Z3813,Z251,Z251⟩,⟨(R u87 Z1071 87),(R Z4906 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1949,Z5781,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z7190,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z395,Z4100,Z395,Z395⟩,⟨(R u87 Z1230 87),(R Z5064 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2099 u120 120),Z6116,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u45 Z3108 45),(R (R Z7361 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z614,Z4521,Z614,Z614⟩,⟨(R u94 Z1501 94),Z5214,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2311 45),Z6608,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z989,(R Z4766 u78 78),Z989,Z989⟩,⟨(R u43 Z1789 43),Z5710,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6936,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3860,Z296,Z296⟩,⟨(R u94 Z1123 94),Z4935,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1982,(R (R Z5833 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2754,(R Z7299 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z455,(R Z4152 u78 78),Z455,Z455⟩,⟨(R u90 Z1335 90),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,(R Z6244 u16 16),Z2203,Z2203⟩,⟨(R Z3179 u64 64),(R (R Z7394 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R (R Z5273 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z6732 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,Z4620,Z775,Z775⟩,⟨Z1625,Z5365,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨Z1009,Z4851,Z1009,Z1009⟩,⟨Z1861,Z5738,Z1861,Z1861⟩,⟨(R u49 Z2576 49),(R Z7021 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3970,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1183 87),Z5013,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,Z5972,Z2044,Z2044⟩,⟨(R u87 Z2833 87),(R Z7321 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4240 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2238 107),Z6300,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3238,(R Z7467 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),Z4704,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u94 Z1666 94),(R (R Z5413 u56 56) u120 120),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2482,(R Z6862 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1033,Z4881,Z1033,Z1033⟩,⟨Z1887,Z5763,Z1887,Z1887⟩,⟨Z2670,(R Z7174 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z381,(R (R Z4034 u56 56) u120 120),Z381,Z381⟩,⟨(R u87 Z1199 87),Z5040,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2076,Z6056,Z2076,Z2076⟩,⟨(R u90 Z2992 90),(R (R Z7342 u16 16) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4352,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5182 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2270 107),(R Z6448 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,Z7645,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z920 90),Z4746,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1768,(R (R Z5490 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z6920 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3820,Z258,Z258⟩,⟨Z1093,(R Z4913 u78 78),Z1093,Z1093⟩,⟨Z1956,(R (R Z5798 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7223,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z399,(R (R Z4107 u56 56) u120 120),Z399,Z399⟩,⟨Z1238,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6152,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3117 45),(R Z7378 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1518,Z5220,Z1518,Z1518⟩,⟨(R u109 Z2316 109),(R Z6628 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3653,Z158,Z158⟩,⟨Z993,Z4774,Z993,Z993⟩,⟨(R u43 Z1804 43),Z5715,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2528 49),Z6959,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u94 Z1130 94),Z4947,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1989,(R (R Z5843 u56 56) u120 120),Z1989,Z1989⟩,⟨Z2777,(R Z7303 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z470,(R Z4165 u78 78),Z470,Z470⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5140 u78 78),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2214 43),(R Z6253 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3183 u30 30),Z7406,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4569,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1582,Z5283,Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R Z6764 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R (R Z4575 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1600 87),Z5296,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2356 109),(R Z6769 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z163,Z3677,Z163,Z163⟩,⟨Z998,Z4789,Z998,Z998⟩,⟨Z1837,Z5723,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6972,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨(R u94 Z1138 94),(R (R Z4962 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R Z2784 u120 120),(R Z7308 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1349 90),(R Z5146 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2226 107),(R Z6273 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u94 Z3199 94),Z7419,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4658 u56 56) u120 120),Z811,Z811⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5373,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6805 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z189,Z3733,Z189,Z189⟩,⟨Z1020,Z4858,Z1020,Z1020⟩,⟨Z1869,Z5746,Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z7037 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z4005,Z356,Z356⟩,⟨(R u87 Z1188 87),Z5019,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨Z2946,(R Z7328 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4293,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5167 u78 78),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2243 43),Z6340,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3262,Z7526,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4718 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,Z5459,Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1040,(R (R Z4894 u56 56) u120 120),Z1040,Z1040⟩,⟨(R u45 Z1904 45),Z5769,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7182 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,⟨Z1215,(R (R Z5052 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2084,Z6084,Z2084,Z2084⟩,⟨(R u60 Z3067 60),(R (R Z7352 u16 16) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z597,Z4364,Z597,Z597⟩,⟨(R Z1491 u30 30),(R Z5192 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2300 45),(R Z6492 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3323,Z7663,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z929 90),(R Z4752 u78 78),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1775,(R (R Z5499 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6926 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3842,Z267,Z267⟩,⟨Z1101,(R Z4919 u78 78),Z1101,Z1101⟩,⟨Z1967,(R (R Z5812 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z7271 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z404,(R Z4124 u78 78),Z404,Z404⟩,⟨(R u27 Z1266 27),(R Z5083 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2155,Z6204,Z2155,Z2155⟩,⟨(R u109 Z3139 109),(R Z7386 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4539 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u94 Z1554 94),(R (R Z5264 u56 56) u120 120),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2324 109),(R Z6700 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7768 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,Z4586,Z750,Z750⟩,⟨(R u87 Z1607 87),Z5306,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2361 109),(R Z6777 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z175,Z3691,Z175,Z175⟩,⟨Z1002,Z4802,Z1002,Z1002⟩,⟨Z1847,Z5730,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6991 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3879,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1176 87),Z5004,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R (R Z5864 u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7314 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4184 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1353 90),(R Z5150 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R Z6284 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u94 Z3204 94),Z7430,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R (R Z4678 u56 56) u120 120),Z821,Z821⟩,⟨(R u94 Z1653 94),(R (R Z5393 u56 56) u120 120),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6824,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨Z1025,Z4863,Z1025,Z1025⟩,⟨Z1878,Z5753,Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R Z7056 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z4009,Z372,Z372⟩,⟨(R u87 Z1192 87),(R (R Z5025 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,(R Z6028 u64 64),Z2056,Z2056⟩,⟨(R u60 Z2958 60),(R Z7332 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4325,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1431 60),(R Z5173 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2247 43),Z6364,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3306,Z7570,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4734,Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5469 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z6904,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨(R Z1064 u23 23),Z4903,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5775 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R Z7186 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z391,Z4084,Z391,Z391⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5058 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2093,(R Z6100 u64 64),Z2093,Z2093⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7357 u16 16),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z611,Z4514,Z611,Z611⟩,⟨(R u94 Z1498 94),Z5206,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2308 45),Z6556,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3327,(R Z7684 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),(R Z4760 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,Z5508,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨Z1976,(R (R Z5824 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2742,(R Z7295 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z434 65),(R Z4149 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1287 90),(R Z5094 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,(R Z6238 u16 16),Z2178,Z2178⟩,⟨(R u109 Z3147 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4551,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5269,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2328 109),Z6721,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3395,(R Z7814 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4600,Z772,Z772⟩,⟨Z1614,Z5317,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z181,Z3712,Z181,Z181⟩,⟨Z1006,Z4811,Z1006,Z1006⟩,⟨Z1856,(R (R Z5734 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7000 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R u87 Z1180 87),Z5010,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2026,Z5956,Z2026,Z2026⟩,⟨(R u87 Z2829 87),(R Z7318 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4237 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1365 27),(R Z5155 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2235 107),(R (R Z6291 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7449,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),Z4692,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u94 Z1663 94),Z5407,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨Z2479,Z6843,Z2479,Z2479⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1029,(R (R Z4872 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1884,Z5760,Z1884,Z1884⟩,⟨(R u60 Z2636 60),(R Z7066 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4020,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1196 87),Z5034,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2064,(R Z6040 u16 16),Z2064,Z2064⟩,⟨Z2989,(R Z7338 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z573,Z4340,Z573,Z573⟩,⟨(R u90 Z1451 90),(R Z5178 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2251 43),Z6404,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3314 u120 120),(R Z7596 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨(R Z905 u26 26),Z4742,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1754,(R (R Z5484 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6917 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3816,Z255,Z255⟩,⟨(R u87 Z1072 87),(R Z4910 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1950,(R (R Z5784 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u49 Z2700 49),Z7198,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z396,Z4104,Z396,Z396⟩,⟨(R u87 Z1232 87),(R Z5065 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2100 u120 120),Z6120,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3111 45),(R Z7372 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z615,Z4523,Z615,Z615⟩,⟨Z1503,Z5216,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z6616,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,Z7743,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,⟨Z990,(R Z4767 u78 78),Z990,Z990⟩,⟨(R u43 Z1792 43),Z5711,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3861,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1125,Z4936,Z1125,Z1125⟩,⟨Z1984,(R (R Z5834 u56 56) u120 120),Z1984,Z1984⟩,⟨(R Z2755 u56 56),(R Z7300 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,(R Z4154 u78 78),Z459,Z459⟩,⟨(R u90 Z1337 90),(R Z5101 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2204,(R Z6246 u16 16),Z2204,Z2204⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4565,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1576,Z5275,Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z6742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4624,Z776,Z776⟩,⟨Z1630,Z5367,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6794,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3718,Z185,Z185⟩,⟨Z1016,Z4852,Z1016,Z1016⟩,⟨Z1862,(R (R Z5739 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3974,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1184 87),Z5014,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z5976,Z2046,Z2046⟩,⟨(R Z2834 u120 120),(R Z7322 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4245,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5163 u78 78),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2239 107),Z6301,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3244,(R Z7485 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u94 Z1667 94),(R (R Z5414 u56 56) u120 120),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨Z2483,Z6863,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1034,Z4882,Z1034,Z1034⟩,⟨Z1888,(R (R Z5764 u56 56) u120 120),Z1888,Z1888⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7175 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z382,(R (R Z4035 u56 56) u120 120),Z382,Z382⟩,⟨(R u87 Z1200 87),Z5041,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2077,Z6064,Z2077,Z2077⟩,⟨(R Z2993 u124 124),(R Z7343 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4353 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z6456,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,Z7646,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z923 90),(R (R Z4747 u56 56) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1769,Z5493,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6921 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z260,Z3821,Z260,Z260⟩,⟨Z1095,(R Z4914 u78 78),Z1095,Z1095⟩,⟨Z1959,Z5801,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7228,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z400,(R (R Z4108 u56 56) u120 120),Z400,Z400⟩,⟨Z1239,(R Z5071 u78 78),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6156,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3119 45),(R Z7379 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4535,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 (R u90 Z1546 90) 94),Z5221,(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u109 Z2317 109),Z6648,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z7755,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨Z994,Z4776,Z994,Z994⟩,⟨(R u107 Z1815 107),Z5716,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6961,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z304,Z3866,Z304,Z304⟩,⟨Z1131,(R (R Z4948 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1990,(R (R Z5848 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2780,(R Z7304 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z472,(R Z4166 u78 78),Z472,Z472⟩,⟨(R u90 Z1342 90),(R Z5141 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2216 43),(R Z6256 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7410 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4571,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u27 Z1584 27),(R (R Z5288 u56 56) u120 120),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2336 45),(R Z6765 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R (R Z4576 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,(R (R Z5299 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2357 109),(R Z6773 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3680,Z164,Z164⟩,⟨Z999,(R (R Z4795 u56 56) u120 120),Z999,Z999⟩,⟨Z1840,Z5725,Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6974,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3876,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 Z1139 94),Z4965,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1995,(R (R Z5858 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2785,(R Z7309 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5147 u78 78),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2227 107),(R Z6276 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u94 Z3200 94),Z7424,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,(R (R Z4660 u56 56) u120 120),Z812,Z812⟩,⟨(R (R Z1650 u16 16) u64 64),Z5377,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6812,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z190,Z3735,Z190,Z190⟩,⟨Z1021,Z4859,Z1021,Z1021⟩,⟨Z1875,(R (R Z5748 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7053 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z4006,Z359,Z359⟩,⟨(R u87 Z1189 87),Z5020,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,Z6006,Z2051,Z2051⟩,⟨(R u60 Z2947 60),(R Z7329 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4294,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1421 27),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2244 43),(R Z6348 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3263,(R Z7556 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5460 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6873 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1041,Z4897,Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R (R Z5770 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7183 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,⟨Z1218,(R (R Z5053 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2086,Z6092,Z2086,Z2086⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7354 u16 16),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z605,Z4366,Z605,Z605⟩,⟨(R u94 Z1494 94),Z5197,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2301 45),Z6504,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3324,(R Z7672 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R Z4753 u78 78),Z932,Z932⟩,⟨Z1777,Z5502,Z1777,Z1777⟩,⟨(R u113 Z2517 113),(R Z6927 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1102,(R Z4920 u78 78),Z1102,Z1102⟩,⟨Z1968,(R (R Z5813 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z7278,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z405,(R Z4126 u78 78),Z405,Z405⟩,⟨(R u27 Z1267 27),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2175,(R Z6232 u64 64),Z2175,Z2175⟩,⟨(R u109 Z3141 109),(R (R Z7387 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4540 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 (R u90 Z1556 90) 94),Z5266,(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u109 Z2325 109),(R Z6712 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z753,Z4588,Z753,Z753⟩,⟨Z1608,(R (R Z5308 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2363 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z176,Z3707,Z176,Z176⟩,⟨Z1003,Z4804,Z1003,Z1003⟩,⟨Z1849,Z5731,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6995,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨(R u87 Z1177 87),Z5006,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R (R Z5865 u56 56) u120 120),Z2018,Z2018⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7315 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z500,(R Z4188 u78 78),Z500,Z500⟩,⟨(R u90 Z1357 90),(R Z5151 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2232 107),(R Z6286 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3205,(R Z7433 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,(R (R Z4679 u56 56) u120 120),Z822,Z822⟩,⟨(R u94 Z1654 94),(R (R Z5399 u56 56) u120 120),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨Z2474,(R Z6828 u64 64),Z2474,Z2474⟩⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1026,(R (R Z4864 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1879,Z5755,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z7058 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4010,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1193 87),Z5027,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2058,Z6032,Z2058,Z2058⟩,⟨(R u60 Z2960 60),(R Z7333 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z559 u91 91),Z4326,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1432 60),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6372,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7574,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,Z4736,Z895,Z895⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5475,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),Z6905,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R Z1065 u23 23),(R Z4904 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1939,Z5777,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z393,Z4088,Z393,Z393⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5062 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2097,(R Z6108 u16 16),Z2097,Z2097⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7358 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z612,Z4515,Z612,Z612⟩,⟨(R u94 Z1499 94),Z5207,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2309 45),(R Z6565 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3328,(R Z7687 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),(R Z4763 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1782,Z5708,Z1782,Z1782⟩,⟨Z2522,Z6933,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3858,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1111,Z4932,Z1111,Z1111⟩,⟨Z1979,(R (R Z5828 u56 56) u120 120),Z1979,Z1979⟩,⟨Z2744,(R Z7296 u16 16),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z437 65),(R Z4150 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1306 u91 91),(R Z5096 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2201,(R Z6240 u16 16),Z2201,Z2201⟩,⟨Z3153,(R Z7392 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z660 109),Z4554,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨Z2329,Z6725,Z2329,Z2329⟩,⟨Z3399,Z7821,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,(R (R Z4608 u56 56) u120 120),Z773,Z773⟩,⟨(R u87 Z1618 87),(R (R Z5323 u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6787,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨Z1007,Z4812,Z1007,Z1007⟩,⟨Z1858,Z5736,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7012,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3885,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1181 87),Z5011,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨Z2830,(R (R Z7319 u16 16) u64 64),Z2830,Z2830⟩⟩,⟨⟨Z512,(R (R Z4238 u56 56) u120 120),Z512,Z512⟩,⟨(R u27 Z1371 27),(R Z5156 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2236 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7452 u64 64),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),(R (R Z4694 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 Z1664 94),(R (R Z5408 u56 56) u120 120),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2480,(R Z6847 u64 64),Z2480,Z2480⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1031,Z4874,Z1031,Z1031⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,⟨(R u60 Z2648 60),(R (R Z7067 u16 16) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4032,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1197 87),Z5035,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2067,Z6044,Z2067,Z2067⟩,⟨(R u90 Z2990 90),(R Z7339 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z579,Z4348,Z579,Z579⟩,⟨(R u90 Z1453 90),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6420,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7608,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨(R Z907 u26 26),Z4743,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1755,Z5486,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6918 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3817,Z256,Z256⟩,⟨(R u87 Z1082 87),(R Z4911 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1953,(R (R Z5785 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z7215,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z397,(R (R Z4105 u56 56) u120 120),Z397,Z397⟩,⟨(R u87 Z1233 87),(R Z5067 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2101 u120 120),Z6124,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3113 45),(R Z7373 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z616,Z4532,Z616,Z616⟩,⟨Z1506,Z5217,Z1506,Z1506⟩,⟨(R u109 Z2313 109),Z6620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,Z7744,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z150,Z3639,Z150,Z150⟩,⟨Z991,Z4769,Z991,Z991⟩,⟨(R u43 Z1801 43),Z5712,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),Z6942,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3862,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1126 94),Z4942,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1987,Z5837,Z1987,Z1987⟩,⟨(R Z2756 u56 56),(R Z7301 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z460,(R Z4156 u78 78),Z460,Z460⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5138 u78 78),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2205,(R Z6248 u16 16),Z2205,Z2205⟩,⟨(R (R Z3181 u30 30) u64 64),Z7399,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4567,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u27 Z1578 27),Z5276,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2333 45),(R Z6748 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4632,Z808,Z808⟩,⟨(R (R Z1646 u16 16) u30 30),Z5368,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6796,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z186,Z3719,Z186,Z186⟩,⟨Z1017,Z4854,Z1017,Z1017⟩,⟨Z1863,Z5741,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z7030 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z3976,Z348,Z348⟩,⟨(R u87 Z1185 87),Z5015,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7325 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4246,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1413,(R Z5164 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z6304,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3258,Z7502,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1669,Z5456,Z1669,Z1669⟩,⟨Z2484,Z6869,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1036,(R (R Z4885 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1889,Z5766,Z1889,Z1889⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7176 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z383,(R (R Z4036 u56 56) u120 120),Z383,Z383⟩,⟨Z1201,(R (R Z5043 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2079,Z6070,Z2079,Z2079⟩,⟨(R u107 Z3037 107),(R Z7347 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4354 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1477,(R Z5185 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6464,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,Z7647,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z924 90),Z4749,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1770,(R (R Z5495 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z6922 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1096,(R Z4915 u78 78),Z1096,Z1096⟩,⟨Z1962,(R (R Z5803 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7234,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,⟨Z1244,(R Z5072 u78 78),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),(R Z7381 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4536,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u94 Z1549 94),Z5258,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2319 109),(R Z6649 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3380,(R Z7758 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3656,Z160,Z160⟩,⟨Z995,(R (R Z4780 u56 56) u120 120),Z995,Z995⟩,⟨(R u107 Z1819 107),Z5717,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6963,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1133,Z4955,Z1133,Z1133⟩,⟨Z1991,(R (R Z5849 u56 56) u120 120),Z1991,Z1991⟩,⟨(R Z2781 u120 120),(R Z7305 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z477,(R Z4167 u78 78),Z477,Z477⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5142 u78 78),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2218 43),(R Z6261 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u94 Z3188 94),Z7411,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4572,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u27 Z1585 27),Z5290,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2337 45),(R Z6766 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32661 ok32661)
